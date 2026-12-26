import R193.ActualLocalizationClosure

/-! Genuine normalized affine perturbations of actual compact
log-concave probability laws; all weighting and moments are explicit. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section

namespace CompactProbability
variable {n : ℕ} {K : Set (RealCoords n)} [CompactSpace K]

def shiftWeight (g : RealCoords n→ℝ) (x : K) : ℝ≥0∞ := ENNReal.ofReal (1+g x.val)
def shiftedLaw (Λ : State K) (g : RealCoords n→ℝ) : Measure K :=
  (law Λ).withDensity (shiftWeight g)

theorem continuous_subtype_integrable (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g) :
    Integrable (fun x : K=>g x.val) (law Λ) :=
  (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem shiftWeight_measurable {g : RealCoords n→ℝ} (hg : Continuous g) :
    Measurable (shiftWeight (K:=K) g) :=
  (continuous_const.add (hg.comp continuous_subtype_val)).measurable.ennreal_ofReal

theorem shiftedLaw_probability (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hpos : ∀ x∈K, 0≤1+g x)
    (hmean : ∫ x : K, g x.val ∂law Λ=0) : IsProbabilityMeasure (shiftedLaw Λ g) := by
  constructor
  rw [shiftedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change ∫⁻ x : K, ENNReal.ofReal (1+g x.val) ∂law Λ=1
  have hi : Integrable (fun x : K=>1+g x.val) (law Λ) := (integrable_const (1:ℝ)).add (continuous_subtype_integrable Λ hg)
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x=>hpos x.val x.2),integral_add (integrable_const _) (continuous_subtype_integrable Λ hg),
    hmean,integral_const,MeasureTheory.measureReal_univ_eq_one,smul_eq_mul]
  norm_num

theorem shiftedLaw_integral {g : RealCoords n→ℝ} (Λ : State K) (hg : Continuous g)
    (hpos : ∀ x∈K, 0≤1+g x) (v : K→ℝ) :
    ∫ x, v x ∂shiftedLaw Λ g=∫ x, (1+g x.val)*v x ∂law Λ := by
  unfold shiftedLaw
  rw [integral_withDensity_eq_integral_toReal_smul (shiftWeight_measurable hg)
    (ae_of_all _ fun x=>ENNReal.ofReal_lt_top) v]
  apply integral_congr_ae
  filter_upwards with x
  rw [shiftWeight,ENNReal.toReal_ofReal (hpos x.val x.2),smul_eq_mul]

theorem shiftedLaw_real_apply (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hpos : ∀ x∈K, 0≤1+g x) {A : Set K} (hA : MeasurableSet A) :
    (shiftedLaw Λ g).real A=(law Λ).real A+∫ x in A, g x.val ∂law Λ := by
  rw [shiftedLaw,measureReal_def,withDensity_apply _ hA]
  change (∫⁻ x in A, ENNReal.ofReal (1+g x.val) ∂law Λ).toReal=_
  have hi : IntegrableOn (fun x : K=>g x.val) A (law Λ) :=
    (continuous_subtype_integrable Λ hg).integrableOn
  have hI : IntegrableOn (fun x : K=>1+g x.val) A (law Λ) := (integrable_const (1:ℝ)).add hi
  rw [←ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun x=>hpos x.val x.2)]
  have hInon : 0≤∫ x in A, 1+g (x:K).val ∂law Λ := integral_nonneg (fun x=>hpos x.val x.2)
  rw [ENNReal.toReal_ofReal hInon,
    integral_add (integrable_const _) hi,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]

/-- The shifted actual law and ambient weighted law coincide, with the
support indicator correctly incorporated. -/
theorem shiftedLaw_map (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g) (hK : IsCompact K) :
    (shiftedLaw Λ g).map Subtype.val =
      (ambientLaw Λ).withDensity (K.indicator (fun x=>ENNReal.ofReal (1+g x))) := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA,shiftedLaw,withDensity_apply _ (measurable_subtype_coe hA),
    withDensity_apply _ hA,←lintegral_indicator hA,ambientLaw,
    lintegral_map ((continuous_const.add hg).measurable.ennreal_ofReal.indicator
      hK.measurableSet |>.indicator hA) measurable_subtype_coe,
    ←lintegral_indicator (measurable_subtype_coe hA)]
  apply lintegral_congr
  intro x
  by_cases hx : x.val∈A
  · rw [indicator_of_mem (show x∈Subtype.val ⁻¹' A from hx),indicator_of_mem hx,indicator_of_mem x.2]
    rfl
  · rw [indicator_of_notMem (show x∉Subtype.val ⁻¹' A from hx),indicator_of_notMem hx]

def shiftedState (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hp : ∀ x∈K, 0≤1+g x) (hm : ∫ x : K, g x.val ∂law Λ=0) : State K :=
  letI := shiftedLaw_probability Λ hg hp hm
  ofProbability (shiftedLaw Λ g)

theorem shiftedState_law (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hp : ∀ x∈K, 0≤1+g x) (hm : ∫ x : K, g x.val ∂law Λ=0) :
    law (shiftedState Λ hg hp hm)=shiftedLaw Λ g := by
  letI := shiftedLaw_probability Λ hg hp hm
  exact law_ofProbability _

theorem shiftedState_logConcave (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ))
    {g : RealCoords n→ℝ} (hg : Continuous g) (hAff : IsActualAffine g)
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (hp : ∀ x∈K, 0≤1+g x) (hm : ∫ x : K, g x.val ∂law Λ=0) :
    LogConcaveMeasure (ambientLaw (shiftedState Λ hg hp hm)) := by
  have hAff' : IsActualAffine (fun x=>1+g x) := by
    intro x y s
    change 1+g ((1-s)•x+s•y)=(1-s)*(1+g x)+s*(1+g y)
    rw [hAff x y s]
    ring
  have he : ambientLaw (shiftedState Λ hg hp hm) =
      (ambientLaw Λ).withDensity (K.indicator (fun x=>ENNReal.ofReal (1+g x))) := by
    unfold ambientLaw
    rw [shiftedState_law,shiftedLaw_map Λ hg hK]
    rfl
  letI : IsFiniteMeasure ((ambientLaw Λ).withDensity (K.indicator (fun x=>ENNReal.ofReal (1+g x)))) :=
    he ▸ (inferInstance : IsFiniteMeasure (ambientLaw (shiftedState Λ hg hp hm)))
  rw [he]
  exact actual_affine_weighted_logConcave hΛ hK hKc (continuous_const.add hg) hAff' hp

theorem shiftedState_ambient_mass (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hp : ∀ x∈K, 0≤1+g x) (hm : ∫ x : K, g x.val ∂law Λ=0)
    {A : Set (RealCoords n)} (hA : MeasurableSet A) :
    (ambientLaw (shiftedState Λ hg hp hm)).real A =
      (ambientLaw Λ).real A + ∫ x in (Subtype.val ⁻¹' A), g (x:K).val ∂law Λ := by
  rw [ambientLaw_real _ hA,ambientLaw_real _ hA,shiftedState_law]
  exact shiftedLaw_real_apply Λ hg hp (measurable_subtype_coe hA)

set_option maxHeartbeats 1500000 in
theorem shiftedState_mean (Λ : State K) {g : RealCoords n→ℝ} (hg : Continuous g)
    (hp : ∀ x∈K, 0≤1+g x) (hm : ∫ x : K, g x.val ∂law Λ=0)
    (i : Fin n) :
    stateMean (shiftedState Λ hg hp hm) i = stateMean Λ i +
      ∫ x : K, g x.val*x.val i ∂law Λ := by
  unfold stateMean
  rw [←law_integral (shiftedState Λ hg hp hm) (coordinateMap i), ←law_integral Λ (coordinateMap i),
    shiftedState_law,shiftedLaw_integral Λ hg hp]
  have hF : Integrable (fun x : K=>x.val i) (law Λ) := continuous_subtype_integrable Λ (continuous_apply i)
  have hG : Integrable (fun x : K=>g x.val*x.val i) (law Λ) :=
    continuous_subtype_integrable Λ (hg.mul (continuous_apply i))
  have he : (fun x : K=>(1+g x.val)*coordinateMap i x) =
      (fun x : K=>x.val i+g x.val*x.val i) := by
    funext x
    change (1+g x.val)*x.val i=x.val i+g x.val*x.val i
    ring
  rw [he,integral_add hF hG]
  rfl

set_option maxHeartbeats 2000000 in

/-- A true mass-maximizing and barycenter-energy-maximizing state cannot
admit a nonzero covariance from a normalized affine perturbation
preserving the receiver-mass constraint. -/
theorem extremizer_no_affine_covariance (Λ : State K) (hΛ : LogConcaveMeasure (ambientLaw Λ))
    (hK : IsCompact K) (hKc : Convex ℝ K)
    {F E : Set (RealCoords n)} (hF : MeasurableSet F) (hE : MeasurableSet E)
    {q : ℝ} (hq : q≤(ambientLaw Λ).real E)
    (hMax : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F≤(ambientLaw Λ).real F)
    (hMaxEnergy : ∀ Λ' : State K, LogConcaveMeasure (ambientLaw Λ') → q≤(ambientLaw Λ').real E →
        (ambientLaw Λ').real F=(ambientLaw Λ).real F → meanEnergy Λ'≤meanEnergy Λ)
    {g : RealCoords n→ℝ} (hg : Continuous g) (hAff : IsActualAffine g)
    (hbound : ∀ x∈K, |g x|≤1)
    (hm : ∫ x : K, g x.val ∂law Λ=0)
    (hEmean : ∫ x in (Subtype.val ⁻¹' E), g (x:K).val ∂law Λ=0) :
    ∀ i : Fin n, ∫ x : K, g x.val*x.val i ∂law Λ=0 := by
  have hp : ∀ x∈K, 0≤1+g x := fun x hx=>by linarith [abs_le.mp (hbound x hx) |>.1]
  have hn : ∀ x∈K, 0≤1+(-g) x := fun x hx=>by
    change 0≤1-g x
    linarith [abs_le.mp (hbound x hx) |>.2]
  have hgn : Continuous (-g) := hg.neg
  have hAffn : IsActualAffine (-g) := by
    intro x y s
    change -g ((1-s)•x+s•y)=(1-s)*(-g x)+s*(-g y)
    rw [hAff x y s]
    ring
  have hmn : ∫ x : K, (-g) x.val ∂law Λ=0 := by
    change (∫ x : K, -(g x.val) ∂law Λ)=0
    rw [integral_neg,hm,neg_zero]
  let Λp := shiftedState Λ hg hp hm
  let Λm := shiftedState Λ hgn hn hmn
  have hΛp : LogConcaveMeasure (ambientLaw Λp) :=
    shiftedState_logConcave Λ hΛ hg hAff hK hKc hp hm
  have hΛm : LogConcaveMeasure (ambientLaw Λm) :=
    shiftedState_logConcave Λ hΛ hgn hAffn hK hKc hn hmn
  have hEp : (ambientLaw Λp).real E=(ambientLaw Λ).real E := by
    rw [show (ambientLaw Λp).real E = _ from shiftedState_ambient_mass Λ hg hp hm hE,hEmean,add_zero]
  have hEm : (ambientLaw Λm).real E=(ambientLaw Λ).real E := by
    rw [show (ambientLaw Λm).real E = _ from shiftedState_ambient_mass Λ hgn hn hmn hE]
    change (ambientLaw Λ).real E + (∫ x in (Subtype.val ⁻¹' E), -(g (x:K).val) ∂law Λ)=_
    rw [integral_neg,hEmean,neg_zero,add_zero]
  have hqp : q≤(ambientLaw Λp).real E := by rwa [hEp]
  have hqm : q≤(ambientLaw Λm).real E := by rwa [hEm]
  have hpF := shiftedState_ambient_mass Λ hg hp hm hF
  have hmF := shiftedState_ambient_mass Λ hgn hn hmn hF
  change (ambientLaw Λp).real F=(ambientLaw Λ).real F+(∫ x in (Subtype.val ⁻¹' F), g (x:K).val ∂law Λ) at hpF
  change (ambientLaw Λm).real F=(ambientLaw Λ).real F+(∫ x in (Subtype.val ⁻¹' F), -(g (x:K).val) ∂law Λ) at hmF
  rw [integral_neg] at hmF
  have hFp := hMax Λp hΛp hqp
  have hFm := hMax Λm hΛm hqm
  have hFeqP : (ambientLaw Λp).real F=(ambientLaw Λ).real F := by linarith
  have hFeqM : (ambientLaw Λm).real F=(ambientLaw Λ).real F := by linarith
  have hEnergyP := hMaxEnergy Λp hΛp hqp hFeqP
  have hEnergyM := hMaxEnergy Λm hΛm hqm hFeqM
  let Δ : Fin n→ℝ := fun i=>∫ x : K, g x.val*x.val i ∂law Λ
  have hmeanP : ∀ i, stateMean Λp i=stateMean Λ i+Δ i := fun i=>shiftedState_mean Λ hg hp hm i
  have hmeanM : ∀ i, stateMean Λm i=stateMean Λ i-Δ i := by
    intro i
    have hh := shiftedState_mean Λ hgn hn hmn i
    change stateMean Λm i=stateMean Λ i+(∫ x : K, -(g x.val)*x.val i ∂law Λ) at hh
    simp_rw [neg_mul,integral_neg] at hh
    exact hh
  have henergy : meanEnergy Λp+meanEnergy Λm=2*meanEnergy Λ+2*∑ i, (Δ i)^2 := by
    unfold meanEnergy
    simp_rw [hmeanP,hmeanM]
    rw [←Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsum : ∑ i, (Δ i)^2 ≤0 := by linarith
  intro i
  have hi : (Δ i)^2≤0 := (Finset.single_le_sum (f:=fun j : Fin n=>(Δ j)^2)
    (fun j hj=>sq_nonneg _) (Finset.mem_univ i)).trans hsum
  nlinarith

end CompactProbability

end
end R193.Actual
