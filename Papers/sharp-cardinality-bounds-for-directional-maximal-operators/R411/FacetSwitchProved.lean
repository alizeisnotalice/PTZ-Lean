import R411.FacetPhysicalBridge
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3400000

lemma actualPositiveLineBound_raw {n : ℕ} {M L : ℝ}
    (h : ActualPositiveLineBound n M L) {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (v : Q→DVec n) (hv : ∀ a,v a≠0) (f : DInput n) (hf : Measurable f)
    (hfin : actualInputLp 2 f<⊤) :
    actualOutputLp 2 (actualLabelPositive v f)≤ENNReal.ofReal L*actualInputLp 2 f := by
  have hL : MemLp f 2 volume := ⟨hf.aestronglyMeasurable,by rwa [← actualInputLp_two_eLpNorm]⟩
  let u := hL.toLp f
  have he : actualLabelPositive v f=ᵐ[volume] actualLabelLineMax v u := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (v a) (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp)] with x hx
    unfold actualLabelPositive actualLabelLineMax
    simp_rw [hx]
  rw [actualInputLp_two_ofLp hL]
  exact (actualOutputLp_two_mono_ae he.le).trans (h hc v hv u)

def facetHyperplane {d : ℕ} (a : DVec (d+1)) (ha : a≠0) : ActualGrassmannian d (d+1) :=
  ⟨(ℝ ∙ a)ᗮ,by
    have H := (ℝ ∙ a).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton ha,finrank_euclideanSpace_fin] at H
    omega⟩

lemma facetHyperplane_bound {d : ℕ} {M L : ℝ} (hL : 0≤L) (h : ActualPositiveLineBound d M L)
    {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (normal : DVec (d+1)) (hn : normal≠0) (v : Q→DVec (d+1))
    (hv : ∀ a,v a≠0) (horth : ∀ a,inner ℝ normal (v a)=0)
    (u : ActualL2 (d+1)) :
    actualOutputLp 2 (actualLabelPositive v u)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖ := by
  let W := facetHyperplane normal hn
  let A := actualPlaneFrame W
  have H (a : Q) : v a ∈ LinearMap.range A.toLinearMap := by
    rw [actualPlaneFrame_range]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth a)
  choose w hw using H
  have hw0 (a : Q) : w a≠0 := by
    intro h0
    exact hv a (by rw [← hw a,h0]; simp)
  have hB := actualLabelPositive_frame_bound A w (by norm_num : 0<(2:ℝ)) hL
    (actualPositiveLineBound_raw h hc w hw0) u (Lp.stronglyMeasurable u).measurable
    (by rw [actualInputLp_two_eLpNorm]; exact (Lp.memLp u).eLpNorm_lt_top)
  rw [actualInputLp_two_eLpNorm] at hB
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
  simpa only [show (fun a=>A (w a))=v from funext hw] using hB

lemma facetUnion_bound {d F : ℕ} {M L : ℝ} (hL : 0≤L) (h : ActualPositiveLineBound d M L)
    {Q : Type} [Fintype Q] (hc : (Fintype.card Q:ℝ)≤M)
    (normal : Fin F→DVec (d+1)) (hn : ∀ i,normal i≠0)
    (group : Q→Fin F) (v : Q→DVec (d+1))
    (hv : ∀ a,v a≠0) (horth : ∀ a,inner ℝ (normal (group a)) (v a)=0)
    (u : ActualL2 (d+1)) :
    actualOutputLp 2 (actualLabelPositive v u)≤ENNReal.ofReal ((F:ℝ)*L)*ENNReal.ofReal ‖u‖ := by
  let G (i : Fin F) := actualLabelPositive (fun a : {a : Q//group a=i}=>v a.val) u
  have hGm (i : Fin F) : Measurable (G i) := actualLabelPositive_measurable _ (Lp.stronglyMeasurable u).measurable
  have hGb (i : Fin F) : actualOutputLp 2 (G i)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖ := by
    have Hc : (Fintype.card {a : Q//group a=i}:ℝ)≤M := (by exact_mod_cast Fintype.card_subtype_le (fun a : Q=>group a=i) : _≤(Fintype.card Q:ℝ)).trans hc
    exact facetHyperplane_bound hL h Hc (normal i) (hn i) (fun a=>v a.val) (fun a=>hv a.val)
      (fun a=>by simpa [a.property] using horth a.val) u
  have hSum (S : Finset (Fin F)) : actualOutputLp 2 (fun x=>∑ i∈S,G i x)≤
      ∑ i∈S,actualOutputLp 2 (G i) := by
    induction S using Finset.induction_on with
    | empty => simp [actualOutputLp]
    | insert i S hi IH =>
      simp_rw [Finset.sum_insert hi]
      exact (actualOutputLp_two_add (hGm i).aemeasurable
        ((Finset.measurable_sum S (fun j _=>hGm j)).aemeasurable)).trans (add_le_add_left IH _)
  have H : actualOutputLp 2 (actualLabelPositive v u)≤actualOutputLp 2 (fun x=>∑ i : Fin F,G i x) := by
    apply actualOutputLp_two_mono
    intro x
    apply iSup_le
    intro a
    exact (le_iSup (fun b : {b : Q//group b=group a}=>actualLineMax (v b.val) u x) ⟨a,rfl⟩).trans
      (Finset.single_le_sum (f:=fun i=>G i x) (fun _ _=>zero_le _) (Finset.mem_univ (group a)))
  refine H.trans ((hSum Finset.univ).trans ((Finset.sum_le_sum (fun i _=>hGb i)).trans_eq ?_))
  simp [Finset.sum_const,← ENNReal.ofReal_mul (Nat.cast_nonneg F),nsmul_eq_mul,ENNReal.ofReal_natCast,mul_assoc]
  rw [← mul_assoc,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg F)]

theorem actualFacetSwitch_schwartz (d F : ℕ) (P : ActualPositiveBandlimitedKernel) :
    ∃ K : ℝ,0<K ∧ ∀ {Q : Type} [Fintype Q] (M L : ℝ),1≤M→0≤L→(Fintype.card Q:ℝ)≤M→
    ActualPositiveLineBound d M L→
    ∀ (y z : Q→DVec d) (δ : Q→ℝ) (normal : Fin F→DVec (d+1)),
    (∀ a,δ a=min 1 ‖y a-z a‖)→(∀ j,normal j≠0)→
    (∀ a,∃ j : Fin F,inner ℝ (normal j) (actualChartDirection (z a))=0)→
    ∀ f : 𝓢(DVec (d+1),ℂ),
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f)))≤
      ENNReal.ofReal (K*L)*ENNReal.ofReal ‖schwartzEmbed _ f‖ := by
  obtain ⟨A,hA,hJoint⟩ := facetPhysical_joint_domination (n:=d+1) P (2/coneEps d) (div_nonneg (by norm_num) (coneEps_pos d).le)
  obtain ⟨B,hB,hSingle⟩ := actualSmoothKernel_poissonEnvelope P
  let K := (1+(F:ℝ))*max A (16*B)*(1+facetBallConstant (d+1))
  have hK : 0<K := by dsimp [K]; exact mul_pos (mul_pos (by positivity) (hA.trans_le (le_max_left _ _))) (by unfold facetBallConstant; positivity)
  refine ⟨K,hK,?_⟩
  intro Q instQ M L hM hL hc hLower y z δ normal hδ hn hfac f
  choose group hg using hfac
  let w (a : Q) := facetDirection (y a) (z a)
  have hw : ∀ a,w a≠0 := fun a=>facetDirection_nonzero _ _
  have horth (a : Q) : inner ℝ (normal (group a)) (w a)=0 := by
    unfold w facetDirection
    rw [real_inner_smul_right,hg a,mul_zero]
  let G := facetMajorant f
  let hG := facetMajorant_memLp (by omega : 0<d+1) f
  let g := hG.toLp G
  have H (p : Q×PositiveRational) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f) x‖ₑ≤
        ENNReal.ofReal (max A (16*B))*actualLineMax (w p.1) G x := by
    let a := p.1
    let r := (p.2.val:ℝ)
    have hr : 0<r := by dsimp [r]; exact_mod_cast p.2.property
    change ∀ᵐ x ∂volume,‖actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y a) r (δ a)) (schwartzEmbed _ f) x‖ₑ≤_
    have hδ0 : 0≤δ a := by rw [hδ]; positivity
    by_cases hh : 0<δ a
    · let s := r*(coneEps d*δ a*‖actualChartDirection (y a)‖)
      have hs : 0<s := mul_pos hr (mul_pos (mul_pos (coneEps_pos d) hh) (norm_pos_iff.mpr (actualChartDirection_nonzero _)))
      have Hdis : ‖actualChartDirection (y a)-w a‖≤(2/coneEps d)*s/r := by
        refine (facetDirection_displacement _ _).trans_eq ?_
        rw [← hδ]
        unfold s
        field_simp [(coneEps_pos d).ne',hr.ne'] <;> ring
      filter_upwards [facetLowMultiplier_physical P (y a) hr hh f] with x hx
      rw [hx]
      exact (hJoint s r hs hr _ _ Hdis f x).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
    · have hz : δ a=0 := le_antisymm (le_of_not_gt hh) hδ0
      have hyz : y a=z a := by
        have hh' : min 1 ‖y a-z a‖=0 := (hδ a).symm.trans hz
        have hn0 : ‖y a-z a‖=0 := by by_contra h; exact (ne_of_gt (lt_min zero_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)))) hh'
        exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
      have hwv : w a=actualChartDirection (y a) := by
        unfold w facetDirection
        rw [← hyz,div_self (norm_ne_zero_iff.mpr (actualChartDirection_nonzero _)),one_smul]
      have HE : actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y a) r (δ a)) (schwartzEmbed _ f)=
          actualFourierMultiplier (actualSmoothSymbol P (w a) r) (schwartzEmbed _ f) := by
        apply actualFourierMultiplier_congr
        intro ξ
        rw [hwv]
        change _*facetCutoff (r*(coneEps d*δ a*‖actualChartDirection (y a)‖*‖ξ‖))=_
        rw [hz,mul_zero,zero_mul,zero_mul,mul_zero,facetCutoff_one 0 (by norm_num),mul_one]
      rw [HE]
      filter_upwards [actualSmoothMultiplier_eq_physical P (w a) r hr (schwartzEmbed _ f),
        actualLineConv_congr_ae (w a) (actualSmoothKernel P r) (Lp.stronglyMeasurable (schwartzEmbed _ f)).measurable
          f.continuous.measurable (f.coeFn_toLp 2 volume)] with x hx hrep
      rw [hx,hrep]
      have H1 : ‖actualLineConv (w a) (actualSmoothKernel P r) f x‖ₑ≤
          ENNReal.ofReal B*(∫⁻ t : ℝ,ENNReal.ofReal (poissonEnvelope r t)*‖G (x-t•w a)‖ₑ) := by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro t
        simp only [enorm_mul,mul_assoc]
        rw [← mul_assoc]
        have HB : ‖actualSmoothKernel P r t‖ₑ≤ENNReal.ofReal B*ENNReal.ofReal (poissonEnvelope r t) := by
          rw [← ofReal_norm,← ENNReal.ofReal_mul hB.le]
          exact ENNReal.ofReal_le_ofReal (hSingle r hr t)
        have HG : ‖f (x-t•w a)‖ₑ≤‖G (x-t•w a)‖ₑ := by rw [facetMajorant_enorm]; exact le_self_add
        exact mul_le_mul' HB HG
      refine H1.trans ((mul_le_mul_left' (poissonEnvelope_line_bound (w a) r hr (facetMajorant_measurable f) x) _).trans ?_)
      rw [← mul_assoc,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul hB.le,mul_comm B 16]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _

  have Hpt : (fun x=>actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) (schwartzEmbed _ f)) x)
        ≤ᵐ[volume] fun x=>ENNReal.ofReal (max A (16*B))*actualLabelPositive w g x := by
    filter_upwards [ae_all_iff.mpr H,ae_all_iff.mpr (fun a : Q=>actualLineMax_congr_ae (w a)
      (Lp.stronglyMeasurable g).measurable (facetMajorant_measurable f) hG.coeFn_toLp)] with x hx he
    apply iSup_le
    intro p
    exact (hx p).trans (by rw [← he p.1]; exact mul_le_mul_left' (le_iSup (fun a : Q=>actualLineMax (w a) g x) p.1) _)
  refine (actualOutputLp_two_mono_ae Hpt).trans ?_
  rw [actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' (facetUnion_bound hL hLower hc normal hn group w hw horth g) _).trans ?_
  have Hg : ENNReal.ofReal ‖g‖≤ENNReal.ofReal (1+facetBallConstant (d+1))*ENNReal.ofReal ‖schwartzEmbed _ f‖ := by
    rw [show g=hG.toLp G from rfl,Lp.norm_toLp,ENNReal.ofReal_toReal hG.eLpNorm_lt_top.ne]
    exact facetMajorant_L2_bound (by omega) f
  refine (mul_le_mul_left' (mul_le_mul_left' Hg _) _).trans ?_
  have hMax : 0≤ max A (16*B) := (hA.trans_le (le_max_left _ _)).le
  have hF : 0≤(F:ℝ)*L := mul_nonneg (Nat.cast_nonneg F) hL
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hMax,← ENNReal.ofReal_mul (mul_nonneg hMax hF)]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  unfold K
  have HH : (F:ℝ)≤1+(F:ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right HH (show 0≤ max A (16*B)*L*(1+facetBallConstant (d+1)) by unfold facetBallConstant; positivity)]

end
end R411
