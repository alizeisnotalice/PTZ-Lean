import R411.ScalarCZTailBudget
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3400000

def czExceptional (S : Finset CZInterval) : Set ℝ := ⋃ i∈S,Icc (czCenter i-2*czHalf i) (czCenter i+2*czHalf i)

lemma czExceptional_mass {f : ℝ→ℂ} (hf : Integrable f) {α : ℝ} (hα : 0<α) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    (hheavy : ∀ i∈S,α*czLength i<czMass f i) :
    volume (czExceptional S)≤ENNReal.ofReal (2*(∫ x,‖f x‖)/α) := by
  have H := measure_biUnion_finset_le (μ:=volume) S (fun i=>Icc (czCenter i-2*czHalf i) (czCenter i+2*czHalf i))
  have H' : ∑ i∈S,α*czLength i≤∫ x,‖f x‖ := (Finset.sum_le_sum (fun i hi'=>(hheavy i hi').le)).trans (czMass_sum_bound hf S hd)
  have HE (i : CZInterval) : czCenter i+2*czHalf i-(czCenter i-2*czHalf i)=2*czLength i := by unfold czCenter czHalf czLength; ring
  refine H.trans ?_
  simp_rw [Real.volume_Icc,HE]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi'=>by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hα).mpr
  rw [← Finset.mul_sum] at H'
  linarith [mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ)≤2)]

lemma czOutside_dist {S : Finset CZInterval} {x : ℝ} (hx : x∉czExceptional S) {i : CZInterval} (hi : i∈S) :
    2*czHalf i<abs (x-czCenter i) := by
  by_contra! H
  have Hp := abs_le.mp H
  exact hx (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,by exact ⟨by linarith [Hp.1],by linarith [Hp.2]⟩⟩⟩)

lemma czBad_point_domination {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f)
    {α : ℝ} (hα : 0<α) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czHalf i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    (hheavy : ∀ i∈S,czMass f i≤2*α*czLength i)
    {x r : ℝ} (hr : 0<r) (hx : x∉czExceptional S) :
    ‖scalarTail r f x‖ₑ≤‖scalarTail r (czGood f S) x‖ₑ+ENNReal.ofReal (32*α)+czBadBudget f S x := by
  let b (i : CZInterval) := czBad f i
  let g := czGood f S
  let near (i : CZInterval) : Prop := abs (r-abs (x-czCenter i))≤czHalf i
  have hsplit : f=g+(fun y=>∑ i∈S,b i y) := by funext y; simp [g,czGood,b]
  have hL : Integrable (fun y=>∑ i∈S,b i y) := integrable_finset_sum _ (fun i _=>czBad_integrable hf i)
  have hm : Measurable (fun y=>∑ i∈S,b i y) := Finset.measurable_sum _ (fun i _=>czBad_measurable hfm i)
  have Hsplit : scalarTail r f x=scalarTail r g x+∑ i∈S,scalarTail r (b i) x := by
    rw [hsplit,scalarTail_add (czGood_integrable hf S) hL (czGood_measurable hfm S) hm hr]
    unfold scalarTail
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _=>scalarTail_integrable r hr x (czBad_integrable hf i) (czBad_measurable hfm i))]
  have hp (i : CZInterval) (hi' : i∈S) : 0<czLength i := by unfold czLength; have H := hi i hi'; unfold czHalf at H; linarith
  have Hpiece (i : CZInterval) (hi' : i∈S) :
      ‖scalarTail r (b i) x‖ₑ≤
        (if near i then ENNReal.ofReal (8*α) else 0)+
        ENNReal.ofReal (∫ y,‖b i y‖)*czTailWeight i x := by
    have hx' := czOutside_dist hx hi'
    by_cases hn : near i
    · rw [if_pos hn]
      refine (show _≤ENNReal.ofReal (8*α) from ?_).trans le_self_add
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      have H := scalarBadTail_near (b i) (czBad_integrable hf i) (czBad_measurable hfm i)
        (czCenter i) (czHalf i) (hi i hi') (fun y hy=>czBad_support f i hy) hr hx'
      have Hb : (∫ y,‖b i y‖)≤8*α*czHalf i := by
        refine (czBad_mass_bound hf i (hp i hi')).trans ?_
        have HH := hheavy i hi'
        unfold czLength czHalf at *
        linarith
      refine H.trans ((mul_le_mul_of_nonneg_left Hb (inv_nonneg.mpr (hi i hi').le)).trans_eq ?_)
      field_simp [(hi i hi').ne']
    · rw [if_neg hn,zero_add]
      have H := scalarBadTail_far (b i) (czBad_integrable hf i) (czBad_measurable hfm i)
        (czCenter i) (czHalf i) (hi i hi') (fun y hy=>czBad_support f i hy) (czBad_mean_zero hf i (hp i hi')) hr hx'
        (lt_of_not_ge hn)
      rw [← ofReal_norm,czTailWeight,indicator_of_mem (show x∈{x : ℝ|2*czHalf i<abs (x-czCenter i)} from hx'),← ENNReal.ofReal_mul (integral_nonneg (fun y=>norm_nonneg (b i y)))]
      exact ENNReal.ofReal_le_ofReal (H.trans_eq (mul_comm _ _))
  have Hcnt : (S.filter near).card≤4 := czNearMultiplicity S (fun i hi'=>by have H := hp i hi'; unfold czLength at H; linarith) hd x r
  rw [Hsplit]
  refine (enorm_add_le _ _).trans ?_
  have Hnorm : ‖∑ i∈S,scalarTail r (b i) x‖ₑ≤∑ i∈S,‖scalarTail r (b i) x‖ₑ := by
    simp_rw [← ofReal_norm,← ENNReal.ofReal_sum_of_nonneg (fun i _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  have HH := Hnorm.trans (Finset.sum_le_sum Hpiece)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at HH
  have Hcnt' : ((S.filter near).card:ℝ≥0∞)≤4 := by exact_mod_cast Hcnt
  have H8 : ((S.filter near).card:ℝ≥0∞)*ENNReal.ofReal (8*α)≤ENNReal.ofReal (32*α) := by
    refine (mul_le_mul_right' Hcnt' _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
    congr 1; ring
  exact (add_le_add_left (HH.trans (add_le_add_right H8 _)) _).trans_eq (by rw [← add_assoc]; rfl)

lemma czGood_L2 {f : ℝ→ℂ} (hf : Integrable f) (hfm : Measurable f)
    (S : Finset CZInterval) {α : ℝ} (hα : 0<α) (hb : ∀ x,‖czGood f S x‖≤2*α)
    (hi : ∀ i∈S,0<czLength i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    MemLp (czGood f S) 2 volume ∧ (∫⁻ x,‖czGood f S x‖ₑ^2)≤ENNReal.ofReal (6*α*(∫ x,‖f x‖)) := by
  let g := czGood f S
  have hg := czGood_integrable hf S
  have hgM := czGood_measurable hfm S
  have H : (∫⁻ x,‖g x‖ₑ^2)≤ENNReal.ofReal (6*α*(∫ x,‖f x‖)) := by
    calc
      _ ≤ ∫⁻ x,ENNReal.ofReal (2*α)*‖g x‖ₑ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [pow_two,← ofReal_norm (g x)]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hb x)) _
      _ = ENNReal.ofReal (2*α)*ENNReal.ofReal (∫ x,‖g x‖) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ofReal_integral_norm_eq_lintegral_enorm hg]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity : 0≤2*α)]
        apply ENNReal.ofReal_le_ofReal
        have HH := mul_le_mul_of_nonneg_left (czGood_mass_bound hf S hi hd) (show 0≤2*α by positivity)
        nlinarith
  refine ⟨⟨hgM.aestronglyMeasurable,?_⟩,H⟩
  have HB : (eLpNorm g 2 volume)^2<⊤ := by
    rw [← ENNReal.rpow_natCast,eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    rw [← ENNReal.rpow_mul]
    norm_num [ENNReal.rpow_ofNat]
    exact H.trans_lt ENNReal.ofReal_lt_top
  exact ((ENNReal.pow_lt_top_iff.mp HB).resolve_right (by norm_num))

lemma scalarHilbertStar_aemeasurable {f : ℝ→ℂ} (hf : Measurable f) (hfi : Integrable f) :
    AEMeasurable (scalarHilbertStar f) volume := by
  let F := f ∘ scalarLineEquiv.symm
  have hF : Measurable F := hf.comp scalarLineEquiv.symm.continuous.measurable
  have hFL : Integrable F volume := (scalarLineEquiv.symm.measurePreserving.integrable_comp hfi.aestronglyMeasurable).mpr hfi
  have hv : scalarLineEquiv 1≠0 := by simp
  have H := actualHilbertMaxTrunc_aemeasurable_all_p (scalarLineEquiv 1) hv hF (by norm_num : 1≤(1:ℝ)) (by norm_num)
    (by unfold actualInputLp actualOutputLp; norm_num; simpa [ofReal_norm] using (hasFiniteIntegral_iff_enorm.mp hFL.hasFiniteIntegral))
  have H' := (scalarLineEquiv_measure.aemeasurable_comp_iff scalarLineEquiv.toMeasurableEquiv.measurableEmbedding).mpr H
  have HE : actualHilbertMaxTrunc (scalarLineEquiv 1) F ∘ scalarLineEquiv = scalarHilbertStar f := funext (scalarHilbertStar_pullback f)
  rwa [HE] at H'

lemma scalarLevel_markov {g : ℝ→ℝ≥0∞} (hg : AEMeasurable g volume) {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(∫⁻ x,g x)/ENNReal.ofReal t := by
  exact (measure_mono (fun x hx=>show ENNReal.ofReal t≤g x from hx.le)).trans
    (meas_ge_le_lintegral_div hg (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top)

lemma scalarLevel_markov_square {g : ℝ→ℝ≥0∞} (hg : AEMeasurable g volume) {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(∫⁻ x,g x^2)/ENNReal.ofReal (t^2) := by
  refine (measure_mono (show {x|ENNReal.ofReal t<g x}⊆{x|ENNReal.ofReal (t^2)≤g x^2} from ?_)).trans
    (meas_ge_le_lintegral_div (hg.pow_const 2) (by positivity) ENNReal.ofReal_ne_top)
  intro x hx
  rw [ENNReal.ofReal_pow ht.le]
  change ENNReal.ofReal t<g x at hx
  exact pow_le_pow_left' hx.le 2

theorem scalarHilbertStar_weak_compact {f : ℝ→ℂ} (hf : Continuous f) (hcs : HasCompactSupport f)
    (lam : ℝ) (hlam : 0<lam) :
    ENNReal.ofReal lam*volume {x|ENNReal.ofReal lam<scalarHilbertStar f x}≤
      ENNReal.ofReal 10000*ENNReal.ofReal (∫ x,‖f x‖) := by
  let α := lam/1000
  have hα : 0<α := by dsimp [α]; positivity
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcs
  obtain ⟨S,hi,hd,hm,hg⟩ := czCompactDecomposition hf hcs hα
  let g := czGood f S
  let W := czBadBudget f S
  let M := ∫ x,‖f x‖
  have hM : 0≤M := integral_nonneg (fun x=>norm_nonneg (f x))
  have hgi := czGood_integrable hfi S
  have hgM := czGood_measurable hf.measurable S
  have hgi2 := czGood_L2 hfi hf.measurable S hα hg (fun i hi'=>by unfold czLength; have H:=hi i hi'; unfold czHalf at H; linarith) hd
  have HE := czExceptional_mass hfi hα S hi hd (fun i hi'=>(hm i hi').1)
  have HW := scalarLevel_markov (czBadBudget_measurable f S).aemeasurable (show 0<lam/4 by positivity)
  have HG := scalarLevel_markov_square (scalarHilbertStar_aemeasurable hgM hgi) (show 0<lam/2 by positivity)
  have hW := czBadBudget_int hfi S hi hd
  have hG := (scalarHilbertStar_square_bound hgM hgi2.1).trans (mul_le_mul_left' hgi2.2 _)
  have Hsub : {x|ENNReal.ofReal lam<scalarHilbertStar f x}⊆
      czExceptional S∪({x|ENNReal.ofReal (lam/2)<scalarHilbertStar g x}∪{x|ENNReal.ofReal (lam/4)<W x}) := by
    intro x hx
    by_contra H
    have hE : x∉czExceptional S := fun H'=>H (Or.inl H')
    have hG' : scalarHilbertStar g x≤ENNReal.ofReal (lam/2) := le_of_not_gt (fun H'=>H (Or.inr (Or.inl H')))
    have hW' : W x≤ENNReal.ofReal (lam/4) := le_of_not_gt (fun H'=>H (Or.inr (Or.inr H')))
    have HH : scalarHilbertStar f x≤ENNReal.ofReal lam := by
      rw [scalarTail_star_eq]
      apply iSup_le
      intro r
      have H' := czBad_point_domination hfi hf.measurable hα S hi hd (fun i hi'=>(hm i hi').2) r.property hE
      have H'' : ‖scalarTail r.val g x‖ₑ≤scalarHilbertStar g x := by rw [scalarTail_star_eq]; exact le_iSup (fun r : {r : ℝ//0<r}=>‖scalarTail r.val g x‖ₑ) r
      refine H'.trans ((add_le_add (add_le_add_right (H''.trans hG') _) hW').trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [α]
      linarith
    exact not_lt_of_ge HH hx
  have hWb : volume {x|ENNReal.ofReal (lam/4)<W x}≤ENNReal.ofReal (16*M/lam) := by
    refine HW.trans ((ENNReal.div_le_div_right hW _).trans_eq ?_)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp [hlam.ne']
    ring
  have hGb : volume {x|ENNReal.ofReal (lam/2)<scalarHilbertStar g x}≤ENNReal.ofReal (4000*M/lam) := by
    refine HG.trans ((ENNReal.div_le_div_right hG _).trans ?_)
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤163840),← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [α,M]
    apply (div_le_div_iff₀ (by positivity) hlam).mpr
    have H := mul_nonneg hM (sq_nonneg lam)
    nlinarith
  have hEb : volume (czExceptional S)≤ENNReal.ofReal (2000*M/lam) := HE.trans_eq (by dsimp [α,M]; congr 1; field_simp [hlam.ne']; ring)
  have Hvol := (measure_mono Hsub).trans ((measure_union_le _ _).trans (add_le_add hEb ((measure_union_le _ _).trans (add_le_add hGb hWb))))
  refine (mul_le_mul_left' Hvol _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hlam.le,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤10000)]
  apply ENNReal.ofReal_le_ofReal
  field_simp [hlam.ne']
  nlinarith

end
end R411
