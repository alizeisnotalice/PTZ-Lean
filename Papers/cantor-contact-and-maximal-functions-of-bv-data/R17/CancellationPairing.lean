import R17.ScalarCancellation

namespace R17
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- Pair a bounded kernel with an actual signed integrable density on its
support. No measure mass or sign of the density is assumed. -/
theorem bounded_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) {S : Set Z} (hs : Function.support β⊆S)
    {M : ℝ} (hM : 0≤M)
    (hbound : ∀ x∈S, |T x|≤M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤M*(∫ x,|β x| ∂μ) := by
  have hu : ∀x, ‖T x*β x‖≤M*|β x| := by
    intro x
    by_cases hx : β x=0
    · simp [hx]
    · have hxS : x∈S := hs hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound x hxS) (abs_nonneg _)
  have hI : Integrable (fun x=>T x*β x) μ :=
    (hβ.abs.const_mul M).mono' (hT.aestronglyMeasurable.mul hβ.aestronglyMeasurable)
      (Eventually.of_forall (fun x=>hu x))
  refine ⟨hI,?_⟩
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono hI.norm (hβ.abs.const_mul M) hu

/-- Zero-mass cancellation paired against a real kernel having a small
oscillation on the actual support. This is the reusable estimate in §3/§5. -/
theorem zero_mass_density_pair {T β : Z→ℝ} (hT : Measurable T)
    (hβ : Integrable β μ) (hzero : ∫ x,β x ∂μ=0)
    {S : Set Z} (hs : Function.support β⊆S)
    (c M : ℝ) (hM : 0≤M) (hbound : ∀ x∈S, |T x-c|≤M) :
    Integrable (fun x=>T x*β x) μ ∧
      |∫ x,T x*β x ∂μ|≤M*(∫ x,|β x| ∂μ) := by
  have H := bounded_density_pair (hT.sub measurable_const) hβ hs hM hbound
  have he : (fun x=>T x*β x)=(fun x=>(T x-c)*β x+c*β x) := by
    funext x;ring
  have hI : Integrable (fun x=>T x*β x) μ := by
    rw [he];exact H.1.add (hβ.const_mul c)
  refine ⟨hI,?_⟩
  rw [he,integral_add H.1 (hβ.const_mul c),integral_const_mul,hzero,mul_zero,add_zero]
  exact H.2

/-- True Hölder cancellation on a support of known diameter, with anchor
inside the actual support. Converts the real size h into sqrt h. -/
theorem sqrt_holder_cancellation
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {T β : Y→ℝ} (hT : Measurable T) (hβ : Integrable β ν)
    (hzero : ∫ x,β x ∂ν=0) {S : Set Y} (hs : Function.support β⊆S)
    (z : S) {L D : ℝ} (hL : 0≤L) (hD : 0≤D)
    (hdiam : ∀ x∈S, dist x z≤D)
    (hholder : ∀ x y, |T x-T y|≤L*Real.sqrt (dist x y)) :
    |∫ x,T x*β x ∂ν|≤L*Real.sqrt D*(∫ x,|β x| ∂ν) := by
  have H:=zero_mass_density_pair hT hβ hzero hs (T z) (L*Real.sqrt D)
    (mul_nonneg hL (Real.sqrt_nonneg D)) (by
      intro x hx
      exact (hholder x z).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiam x hx)) hL))
  exact H.2

/-- A nonnegative kernel against a genuine one-sign nonnegative density
makes a nonnegative contribution. -/
theorem positive_density_pair {T σ : Z→ℝ}
    (hT : ∀ x,0≤T x) (hσ : ∀x,0≤σ x) : 0≤∫ x,T x*σ x ∂μ :=
  integral_nonneg (fun x=>mul_nonneg (hT x) (hσ x))

/-- Finite sum of true scalar error pairings plus a positive density.
This is the exact sign-decomposition algebra after the actual kernel
movement identity and Hölder estimates. -/
theorem finite_error_lower {I : Type*} [Fintype I]
    (T σ : Z→ℝ) (β : I→Z→ℝ) (hT : ∀x,0≤T x) (hσ : ∀x,0≤σ x)
    (hσI : Integrable (fun x=>T x*σ x) μ)
    (hβI : ∀i,Integrable (fun x=>T x*β i x) μ)
    (cost : I→ℝ) (hcost : ∀i, |∫ x,T x*β i x ∂μ|≤cost i) :
    -(∑ i,cost i) ≤ ∫ x,T x*(σ x+∑ i,β i x) ∂μ := by
  have hsum : Integrable (fun x=> ∑ i,T x*β i x) μ :=
    integrable_finset_sum _ (fun i _=>hβI i)
  simp_rw [mul_add, Finset.mul_sum]
  rw [integral_add hσI hsum,integral_finset_sum _ (fun i _=>hβI i)]
  have hp:=positive_density_pair (μ:=μ) hT hσ
  have he : (∑ i,-cost i)≤∑ i,∫ x,T x*β i x ∂μ := by
    apply Finset.sum_le_sum
    intro i hi
    exact (neg_le_neg (hcost i)).trans (neg_abs_le _)
  rw [Finset.sum_neg_distrib] at he
  linarith

end
end R17
