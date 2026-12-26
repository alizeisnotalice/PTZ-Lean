import R193.ActualBanachAffineGeometry

/-! Actual normalized compact convex restrictions of arbitrary log-concave
probabilities, and transfer to unrestricted source/receiver events. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 3000000

def normalizedRestriction {n : ℕ} (μ : Measure (RealCoords n)) (K : Set (RealCoords n)) :=
  (μ K)⁻¹ • μ.restrict K

theorem normalizedRestriction_probability {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {K : Set (RealCoords n)} (hpos : 0<μ K) :
    IsProbabilityMeasure (normalizedRestriction μ K) := by
  constructor
  rw [normalizedRestriction,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]

theorem normalizedRestriction_real {n : ℕ} (μ : Measure (RealCoords n))
    {K A : Set (RealCoords n)} (hA : MeasurableSet A) :
    (normalizedRestriction μ K).real A=μ.real (A∩K)/μ.real K := by
  rw [normalizedRestriction,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,Measure.restrict_apply hA,div_eq_inv_mul,measureReal_def,measureReal_def]

theorem normalizedRestriction_logConcave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {K : Set (RealCoords n)} (hK : IsCompact K) (hc : Convex ℝ K) (hpos : 0<μ K) :
    LogConcaveMeasure (normalizedRestriction μ K) := by
  intro A B hA hB s hs hs1
  have hmix : (1-s)•(A∩K)+s•(B∩K)⊆((1-s)•A+s•B)∩K := by
    intro x hx
    obtain ⟨Y,hY,Z,hZ,rfl⟩ := mem_add.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hY
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hZ
    exact ⟨add_mem_add (smul_mem_smul_set hy.1) (smul_mem_smul_set hz.1),
      hc hy.2 hz.2 (sub_nonneg.mpr hs1.le) hs.le (by ring)⟩
  have h := (hμ (A∩K) (B∩K) (hA.inter_right hK.isClosed) (hB.inter_right hK.isClosed)
    s hs hs1).trans (measureReal_mono hmix)
  have hKpos : 0<μ.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  rw [normalizedRestriction_real μ hA.measurableSet,normalizedRestriction_real μ hB.measurableSet,
    normalizedRestriction_real μ ((hA.smul (1-s)).add (hB.smul s)).measurableSet,
    Real.div_rpow measureReal_nonneg hKpos.le,Real.div_rpow measureReal_nonneg hKpos.le]
  rw [div_mul_div_comm,←Real.rpow_add hKpos,show 1-s+s=1 by ring,Real.rpow_one]
  exact div_le_div_of_nonneg_right h hKpos.le

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

def restrictionSubtype (μ : Measure (RealCoords n)) : Measure K :=
  (μ K)⁻¹ • μ.comap Subtype.val

theorem restrictionSubtype_probability {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hpos : 0<μ K) : IsProbabilityMeasure (restrictionSubtype μ : Measure K) := by
  constructor
  rw [restrictionSubtype,Measure.smul_apply,smul_eq_mul,comap_subtype_coe_apply hK.measurableSet,
    image_univ,Subtype.range_coe,ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]

def restrictionState {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hpos : 0<μ K) : State K :=
  letI := restrictionSubtype_probability hK hpos
  ofProbability (restrictionSubtype μ : Measure K)

theorem restrictionState_ambientLaw {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (hK : IsCompact K) (hpos : 0<μ K) :
    ambientLaw (restrictionState hK hpos)=normalizedRestriction μ K := by
  letI := restrictionSubtype_probability hK hpos
  unfold ambientLaw restrictionState
  rw [law_ofProbability,restrictionSubtype,Measure.map_smul,map_comap_subtype_coe hK.measurableSet]
  rfl

end CompactProbability

open CompactProbability

theorem actual_Banach_affine_compact_events {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} (hP : vpDegreeLE P 1) {u d : ℝ} (hu : 0≤u) (hd : 1<d)
    {F E : Set (RealCoords n)} (hF : IsCompact F) (hE : IsCompact E)
    (hsmall : ∀ x∈F, vpSize P x≤u) (hlarge : ∀ x∈E, d*u<vpSize P x) :
    μ.real E≤(1-μ.real F)^((1+d)/2) := by
  by_cases h0 : μ.real F=0
  · rw [h0,sub_zero,Real.one_rpow]
    exact measureReal_le_one
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RealCoords n)).mp
    (hF.union hE).isBounded
  let K := Metric.closedBall (0 : RealCoords n) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKc : Convex ℝ K := convex_closedBall _ _
  have hFK : F⊆K := subset_union_left.trans hR
  have hEK : E⊆K := subset_union_right.trans hR
  have hpos : 0<μ K := by
    have hreal : 0<μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    exact (pos_iff_ne_zero.mpr (show μ F≠0 from fun h=>by simp [measureReal_def,h] at hreal)).trans_le (measure_mono hFK)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Λ := restrictionState hK hpos
  have hΛ : LogConcaveMeasure (ambientLaw Λ) := by
    rw [restrictionState_ambientLaw hK hpos]
    exact normalizedRestriction_logConcave hμ hK hKc hpos
  have H := actual_compact_Banach_affine_closed_mass Λ hΛ hK hKc hP hu hd
    hF.isClosed hE.isClosed hsmall hlarge
  rw [restrictionState_ambientLaw hK hpos] at H
  let ν := normalizedRestriction μ K
  letI := normalizedRestriction_probability hpos
  have hKpos : 0<μ.real K := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hK1 : μ.real K≤1 := measureReal_le_one
  have hmono : ∀ A⊆K, MeasurableSet A→μ.real A≤ν.real A := by
    intro A hAK hA
    unfold ν
    rw [normalizedRestriction_real μ hA,inter_eq_left.mpr hAK]
    exact (le_div_iff₀ hKpos).2 (mul_le_of_le_one_right measureReal_nonneg hK1)
  exact (hmono E hEK hE.measurableSet).trans (H.trans
    (Real.rpow_le_rpow (sub_nonneg.mpr measureReal_le_one) (by linarith [hmono F hFK hF.measurableSet]) (by linarith)))

/-- Inner regularity of actual finite Borel laws, with simultaneous
independent source/receiver compact approximants. -/
theorem compact_mass_approximation {n : ℕ} (μ : Measure (RealCoords n))
    [IsProbabilityMeasure μ] {A : Set (RealCoords n)} (hA : MeasurableSet A) :
    ∃ K : ℕ→Set (RealCoords n), (∀ N,K N⊆A) ∧ (∀ N,IsCompact (K N)) ∧
      Tendsto (fun N=>μ.real (K N)) atTop (𝓝 (μ.real A)) := by
  have H : ∀ N : ℕ, ∃ K⊆A, IsCompact K∧μ.real A-1/((N:ℝ)+1)<μ.real K := by
    intro N
    have hε : 0<(1:ℝ)/((N:ℝ)+1) := by positivity
    obtain ⟨K,hKA,hK,hlt⟩ := hA.exists_isCompact_lt_add (μ:=μ) (measure_ne_top μ A)
      (ε:=ENNReal.ofReal (1/((N:ℝ)+1))) (by positivity)
    have hR := (ENNReal.toReal_lt_toReal (measure_ne_top μ A)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K,ENNReal.ofReal_ne_top⟩)).2 hlt
    rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at hR
    change μ.real A<μ.real K+1/((N:ℝ)+1) at hR
    exact ⟨K,hKA,hK,by linarith⟩
  choose K hKA hK hKl using H
  refine ⟨K,hKA,hK,?_⟩
  have hlo : Tendsto (fun N : ℕ=>μ.real A-1/((N:ℝ)+1)) atTop (𝓝 (μ.real A)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=μ.real A)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun N=>(hKl N).le) (fun N=>measureReal_mono (hKA N))

set_option maxHeartbeats 3000000 in
/-- Entire log-concave Banach-valued affine tail comparison, all finite
dimensions, arbitrary (including noncompact and singular) true laws. -/
theorem actual_Banach_affine_tail {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : VectorPolynomial n V} (hP : vpDegreeLE P 1) {u d : ℝ} (hu : 0≤u) (hd : 1<d) :
    μ.real {x | d*u<vpSize P x}≤(μ.real {x | u<vpSize P x})^((1+d)/2) := by
  let F := {x | vpSize P x≤u}
  let E := {x | d*u<vpSize P x}
  have hF : MeasurableSet F := measurableSet_le (vpSize_measurable P) measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const (vpSize_measurable P)
  obtain ⟨KF,hKF,hKFc,hKFl⟩ := compact_mass_approximation μ hF
  obtain ⟨KE,hKE,hKEc,hKEl⟩ := compact_mass_approximation μ hE
  have HH : ∀ N, μ.real (KE N)≤(1-μ.real (KF N))^((1+d)/2) := fun N=>
    actual_Banach_affine_compact_events hμ hP hu hd (hKFc N) (hKEc N)
      (fun x hx=>hKF N hx) (fun x hx=>hKE N hx)
  have hlim := ((Real.continuous_rpow_const (show 0≤(1+d)/2 by linarith)).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(1:ℝ))).sub hKFl))
  have h := le_of_tendsto_of_tendsto hKEl hlim (Eventually.of_forall HH)
  have hcompl := measureReal_add_measureReal_compl (μ:=μ) hF
  rw [measureReal_univ_eq_one,show Fᶜ={x | u<vpSize P x} by ext x; simp [F,not_le]] at hcompl
  have he : 1-μ.real F=μ.real {x | u<vpSize P x} := by linarith
  rwa [he] at h

theorem actual_Banach_affine_polynomial_bridge {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : VectorPolynomial n V) (hP : vpDegreeLE P 1)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, μ.real {x | vpSize P x≤u}=exponentialLaw.real (Iic t) →
      ∀ d≥1, μ {x | u*(chebT 1).eval d<vpSize P x} ≤
        exponentialLaw (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  have hlow : μ.real {x | u<vpSize P x}=exponentialLaw.real (Ioi t) := by
    have h := measureReal_add_measureReal_compl (μ:=μ) (s:={x | vpSize P x≤u})
      (measurableSet_le (vpSize_measurable P) measurable_const)
    have h' := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic t) measurableSet_Iic
    rw [measureReal_univ_eq_one,hmass,show {x | vpSize P x≤u}ᶜ={x | u<vpSize P x} by ext x; simp [not_le]] at h
    rw [measureReal_univ_eq_one,compl_Iic] at h'
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top exponentialLaw _)).1
  change μ.real {x | u*(chebT 1).eval d<vpSize P x} ≤ exponentialLaw.real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · rw [chebT_eval_one,mul_one,hlow,show (1+1)*t/2=t by ring]
  · rw [chebT_one,Polynomial.eval_X,mul_comm u d]
    have H := actual_Banach_affine_tail hμ hP hu.le hd
    change μ.real {x | d*u<vpSize P x}≤_
    refine H.trans_eq ?_
    change (μ.real {x | u<vpSize P x})^((1+d)/2)=_
    rw [hlow,exponentialLaw_survival,exponentialLaw_survival,expSurv_eq ht.le,expSurv_eq (by positivity),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring

/-- Entire R193 Banach-affine log-concave branch, in every actual finite
dimension, derived using the fully proved compact line localization. -/
theorem actual_logconcave_Banach_affine_upper {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : VectorPolynomial n V) (hP : vpDegreeLE P 1) {r u : ℝ}
    (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) μ)
    (hN : 0<momentNorm μ (vpSize P) r) :
    μ.real {x | vpSize P x≤u} ≤
      C_kr 1 r (expMoment ((1:ℝ)*r)) *
        (u/momentNorm μ (vpSize P) r)^(1/(1:ℝ)) := by
  have hZ0 : ∀ x, 0≤vpSize P x := fun _=>norm_nonneg _
  simpa [C_kr_one] using actual_affine_exponential μ (vpSize_measurable P) hZ0 hr hu hPi hN
    (actual_Banach_affine_polynomial_bridge hμ P hP hu)


end
end R193.Actual
