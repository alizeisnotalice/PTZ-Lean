import R411.ScalarCZSelection
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

def czAverage (f : ℝ→ℂ) (i : CZInterval) : ℂ :=
  ((czLength i:ℝ):ℂ)⁻¹*(∫ x in czInterval i,f x)

def czBad (f : ℝ→ℂ) (i : CZInterval) : ℝ→ℂ :=
  (czInterval i).indicator (fun x=>f x-czAverage f i)

def czGood (f : ℝ→ℂ) (S : Finset CZInterval) : ℝ→ℂ :=
  fun x=>f x-∑ i∈S,czBad f i x

def czCenter (i : CZInterval) : ℝ := (i.1+i.2)/2
def czHalf (i : CZInterval) : ℝ := (i.2-i.1)/2

lemma czInterval_measurable (i : CZInterval) : MeasurableSet (czInterval i) := measurableSet_Ico

lemma czVolumeReal (i : CZInterval) (hi : 0<czLength i) : (volume (czInterval i)).toReal=czLength i := by
  rw [czInterval,Real.volume_Ico]
  exact ENNReal.toReal_ofReal hi.le

lemma czAverage_norm {f : ℝ→ℂ} (i : CZInterval) (hi : 0<czLength i) :
    ‖czAverage f i‖≤czMass f i/czLength i := by
  unfold czAverage czMass
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hi.le)

lemma czBad_measurable {f : ℝ→ℂ} (hf : Measurable f) (i : CZInterval) : Measurable (czBad f i) :=
  (hf.sub measurable_const).indicator (czInterval_measurable i)

lemma czBad_integrable {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) : Integrable (czBad f i) := by
  unfold czBad
  rw [integrable_indicator_iff (czInterval_measurable i)]
  exact hf.integrableOn.sub (integrableOn_const measure_Ico_lt_top.ne)

lemma czBad_mean_zero {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) (hi : 0<czLength i) :
    (∫ x,czBad f i x)=0 := by
  have hI : (volume : Measure ℝ) (czInterval i)≠⊤ := measure_Ico_lt_top.ne
  rw [czBad,integral_indicator (czInterval_measurable i),integral_sub hf.integrableOn (integrableOn_const hI),
    setIntegral_const,Measure.real,czVolumeReal i hi,Complex.real_smul,czAverage,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hi.ne'),one_mul,sub_self]

lemma czBad_support (f : ℝ→ℂ) (i : CZInterval) {x : ℝ} (hx : czHalf i<abs (x-czCenter i)) :
    czBad f i x=0 := by
  unfold czBad
  apply indicator_of_notMem
  intro h
  have h' : i.1≤x ∧ x < i.2 := h
  unfold czHalf czCenter at hx
  rcases lt_or_ge (x-(i.1+i.2)/2) 0 with hn|hp
  · rw [abs_of_neg hn] at hx; linarith [h'.1]
  · rw [abs_of_nonneg hp] at hx; linarith [h'.2]

lemma czBad_mass_bound {f : ℝ→ℂ} (hf : Integrable f) (i : CZInterval) (hi : 0<czLength i) :
    (∫ x,‖czBad f i x‖)≤2*czMass f i := by
  simp_rw [czBad,norm_indicator_eq_indicator_norm]
  rw [integral_indicator (czInterval_measurable i)]
  calc
    _ ≤ ∫ x in czInterval i,‖f x‖+‖czAverage f i‖ := by
      apply integral_mono_of_nonneg
      · filter_upwards; exact fun _=>norm_nonneg _
      · exact hf.norm.integrableOn.add (integrableOn_const measure_Ico_lt_top.ne)
      · filter_upwards; exact fun x=>norm_sub_le _ _
    _ ≤ _ := by
      have hI : (volume : Measure ℝ) (czInterval i)≠⊤ := measure_Ico_lt_top.ne
      rw [integral_add hf.norm.integrableOn (integrableOn_const hI),
        setIntegral_const,smul_eq_mul,Measure.real,czVolumeReal i hi]
      have HH := mul_le_mul_of_nonneg_left (czAverage_norm (f:=f) i hi) hi.le
      have HE : czLength i*(czMass f i/czLength i)=czMass f i := by field_simp [hi.ne']
      rw [HE] at HH
      unfold czMass at HH ⊢
      linarith

lemma czMass_sum_bound {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    ∑ i∈S,czMass f i≤∫ x,‖f x‖ := by
  rw [show (∑ i∈S,czMass f i)=∫ x in (⋃ i∈S,czInterval i),‖f x‖ from by
    unfold czMass
    rw [integral_finset_biUnion S (fun i _=>czInterval_measurable i)
      (fun i hi j hj hij=>hd i hi j hj hij) (fun i _=>hf.norm.integrableOn)]]
  exact setIntegral_le_integral hf.norm (by filter_upwards; exact fun _=>norm_nonneg _)

lemma czGood_integrable {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval) : Integrable (czGood f S) :=
  hf.sub (integrable_finset_sum S (fun i _=>czBad_integrable hf i))

lemma czGood_measurable {f : ℝ→ℂ} (hf : Measurable f) (S : Finset CZInterval) : Measurable (czGood f S) :=
  hf.sub (Finset.measurable_sum S (fun i _=>czBad_measurable hf i))

lemma czGood_in {f : ℝ→ℂ} {S : Finset CZInterval}
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j))
    {i : CZInterval} (hi : i∈S) {x : ℝ} (hx : x∈czInterval i) :
    czGood f S x=czAverage f i := by
  unfold czGood
  rw [Finset.sum_eq_single i]
  · rw [czBad,indicator_of_mem hx,sub_sub_cancel]
  · intro j hj hneq
    rw [czBad,indicator_of_notMem (fun h=>Set.disjoint_left.mp (hd j hj i hi hneq) h hx)]
  · exact fun hn=>False.elim (hn hi)

lemma czGood_out {f : ℝ→ℂ} {S : Finset CZInterval} {x : ℝ}
    (hx : ∀ i∈S,x∉czInterval i) : czGood f S x=f x := by
  unfold czGood
  rw [Finset.sum_eq_zero (fun i hi=>show czBad f i x=0 from indicator_of_notMem (hx i hi) _),sub_zero]

lemma czGood_mass_bound {f : ℝ→ℂ} (hf : Integrable f) (S : Finset CZInterval)
    (hi : ∀ i∈S,0<czLength i)
    (hd : ∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) :
    (∫ x,‖czGood f S x‖)≤3*(∫ x,‖f x‖) := by
  have H : Integrable (fun x=>‖f x‖+∑ i∈S,‖czBad f i x‖) :=
    hf.norm.add (integrable_finset_sum _ (fun i _=>(czBad_integrable hf i).norm))
  calc
    _ ≤ ∫ x,‖f x‖+∑ i∈S,‖czBad f i x‖ := by
      apply integral_mono (czGood_integrable hf S).norm H
      intro x
      unfold czGood
      dsimp only
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ = (∫ x,‖f x‖)+∑ i∈S,∫ x,‖czBad f i x‖ := by
      rw [integral_add hf.norm (integrable_finset_sum _ (fun i _=>(czBad_integrable hf i).norm)),
        integral_finset_sum _ (fun i _=>(czBad_integrable hf i).norm)]
    _ ≤ _ := by
      have H1 := Finset.sum_le_sum (fun i hi'=>czBad_mass_bound hf i (hi i hi'))
      rw [← Finset.mul_sum] at H1
      linarith [mul_le_mul_of_nonneg_left (czMass_sum_bound hf S hd) (by norm_num : (0:ℝ)≤2)]

lemma czLight_point_bound {f : ℝ→ℂ} (hf : Integrable f) {i : CZInterval} (hi : 0<czLength i)
    {α x : ℝ} (hMass : czMass f i≤α*czLength i)
    (hclose : ∀ y∈czInterval i,‖f x‖≤‖f y‖+α) : ‖f x‖≤2*α := by
  have H : (∫ y in czInterval i,‖f x‖-α)≤∫ y in czInterval i,‖f y‖ := by
    apply setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne) hf.norm.integrableOn (czInterval_measurable i)
    intro y hy
    linarith [hclose y hy]
  rw [setIntegral_const,smul_eq_mul,Measure.real,czVolumeReal i hi] at H
  change czLength i*(‖f x‖-α)≤czMass f i at H
  exact le_of_mul_le_mul_left (by nlinarith [H,hMass]) hi

/-- Uniform finite CZ decomposition for arbitrary continuous compactly
supported complex functions, no regularity of their level sets assumed. -/
theorem czCompactDecomposition {f : ℝ→ℂ} (hf : Continuous f) (hcs : HasCompactSupport f)
    {α : ℝ} (hα : 0<α) :
    ∃ S : Finset CZInterval,
      (∀ i∈S,0<czHalf i) ∧
      (∀ i∈S,∀ j∈S,i≠j→Disjoint (czInterval i) (czInterval j)) ∧
      (∀ i∈S,α*czLength i<czMass f i ∧ czMass f i≤2*α*czLength i) ∧
      (∀ x,‖czGood f S x‖≤2*α) := by
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hcs
  obtain ⟨R,hR⟩ := hcs.isCompact.isBounded.subset_closedBall (0:ℝ)
  have hmass : 0≤∫ x,‖f x‖ := integral_nonneg (fun x=>norm_nonneg (f x))
  let T := 1+|R|+(∫ x,‖f x‖)/α
  have hT : 0<T := by dsimp [T]; positivity
  have Hsupp (x : ℝ) (hx : x∉Ico (-T) T) : f x=0 := by
    apply Function.notMem_support.mp
    intro hh
    have H := hR (subset_tsupport _ hh)
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at H
    have HH : |x|<T := by
      dsimp [T]
      linarith [le_abs_self R,div_nonneg hmass hα.le]
    exact hx ⟨(abs_lt.mp HH).1.le,(abs_lt.mp HH).2⟩
  have hM : czMass f (-T,T)≤2*α*(T-(-T)) := by
    calc
      _ ≤ ∫ x,‖f x‖ := setIntegral_le_integral hfi.norm (by filter_upwards; exact fun _=>norm_nonneg _)
      _ ≤ _ := by
        have H : 0≤∫ x,‖f x‖ := integral_nonneg (fun _=>norm_nonneg _)
        have HH : α*T≥∫ x,‖f x‖ := by
          dsimp [T]
          field_simp [hα.ne']
          nlinarith [abs_nonneg R]
        nlinarith
  let U := Icc (-3*T) (3*T)
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hf.norm.continuousOn : ContinuousOn (fun x=>‖f x‖) U)
  obtain ⟨ε,hε,hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC α hα
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((2*T)/ε) (show 1<(2:ℝ) by norm_num)
  have hsmall : (2*T)/(2:ℝ)^J<ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have H := (div_lt_iff₀ hε).mp hJ
    simpa [mul_comm] using H
  obtain ⟨D⟩ := czSelection_exists hfi hα J (-T) T (by linarith) hM
  refine ⟨D.S,fun i hi=>by unfold czHalf; linarith [(D.inside i hi).2.1],D.disjoint,D.heavy,?_⟩
  intro x
  by_cases hx : ∃ i∈D.S,x∈czInterval i
  · obtain ⟨i,hi,hxi⟩ := hx
    rw [czGood_in D.disjoint hi hxi]
    have hp : 0<czLength i := sub_pos.mpr (D.inside i hi).2.1
    exact (czAverage_norm i hp).trans ((div_le_iff₀ hp).mpr (D.heavy i hi).2)
  · have hx' (i : CZInterval) (hi : i∈D.S) : x∉czInterval i := fun h=>hx ⟨i,hi,h⟩
    rw [czGood_out hx']
    by_cases hroot : x∈Ico (-T) T
    · obtain ⟨i,hi,hpos,hsmall',hm⟩ := D.light x hroot hx'
      apply czLight_point_bound hfi hpos hm
      intro y hy
      have hxU : x∈U := ⟨by linarith [hroot.1],by linarith [hroot.2]⟩
      have Hdist : dist x y≤czLength i := by
        rw [Real.dist_eq,abs_le]
        unfold czLength
        exact ⟨by linarith [hi.1,hy.2],by linarith [hi.2,hy.1]⟩
      have hlen : czLength i≤2*T := by
        refine hsmall'.trans ?_
        rw [show T-(-T)=2*T by ring]
        exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have hyU : y∈U := by
        have HH := Hdist.trans hlen
        rw [Real.dist_eq,abs_le] at HH
        exact ⟨by linarith [hroot.1,HH.2],by linarith [hroot.2,HH.1]⟩
      have hd : dist x y<ε := Hdist.trans_lt (hsmall'.trans_lt (by simpa [show T-(-T)=2*T by ring] using hsmall))
      have H := hmod x hxU y hyU hd
      rw [Real.dist_eq] at H
      linarith [(abs_lt.mp H).2]
    · rw [Hsupp x hroot,norm_zero]
      positivity
end
end R411
