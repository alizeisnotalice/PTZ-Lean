import R136.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev BVSpace (d:ℕ):=EuclideanSpace ℝ (Fin d)

/-- A concrete polar representation of the distributional gradient in an open
set. The measure is an actual finite Borel measure, the vector field has unit
Euclidean norm almost everywhere for that measure, and the distributional
identity is tested against every compactly supported smooth scalar function
in every fixed direction. No calculus or structure theorem is a field. -/
structure PolarGradient {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ) where
  mass : Measure (BVSpace d)
  finite : mass univ<⊤
  supported : mass Dᶜ=0
  polar : BVSpace d→BVSpace d
  polar_measurable : Measurable polar
  polar_unit : ∀ᵐ x ∂mass,‖polar x‖=1
  ibp : ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤ : ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    ∀ v:BVSpace d,
      -(∫ x,u x*(fderiv ℝ φ x v) ∂volume)=∫ x,φ x*@inner ℝ _ _ (polar x) v ∂mass

def ActualBVOn {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ):Prop:=
  LocallyIntegrableOn u D volume ∧ Nonempty (PolarGradient D u)

def ActualBV {d:ℕ} (u:BVSpace d→ℝ):Prop:=
  Integrable u volume ∧ Nonempty (PolarGradient univ u)

lemma polarGradient_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u):Integrable G.polar G.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply (integrable_const (1:ℝ)).mono'
    G.polar_measurable.aestronglyMeasurable
  filter_upwards [G.polar_unit] with x hx
  rw [hx]

lemma polarGradient_mul_test_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ):
    Integrable (fun x=>φ x • G.polar x) G.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  apply (integrable_const B).mono' (hφ.measurable.aestronglyMeasurable.smul G.polar_measurable.aestronglyMeasurable)
  filter_upwards [G.polar_unit] with x hx
  simpa [norm_smul,hx] using hB x

def pullPolar {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ} (G:PolarGradient D u)
    (ν:Measure (BVSpace d)) (x:BVSpace d):BVSpace d:=
  (G.mass.rnDeriv ν x).toReal • G.polar x

lemma pullPolar_norm {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν):
    ∀ᵐ x ∂ν,‖pullPolar G ν x‖=(G.mass.rnDeriv ν x).toReal := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:=G.polar_unit
  rw [← Measure.withDensity_rnDeriv_eq G.mass ν ha,
    ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at H
  filter_upwards [H] with x hx
  unfold pullPolar
  rw [norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases h:G.mass.rnDeriv ν x=0
  · simp [h]
  · rw [hx h,mul_one]

lemma pullPolar_integrable {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν):
    Integrable (pullPolar G ν) ν := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact (integrable_rnDeriv_smul_iff ha).mpr (polarGradient_integrable G)

lemma pullPolar_test_identity {d:ℕ} {D:Set (BVSpace d)} {u:BVSpace d→ℝ}
    (G:PolarGradient D u) (ν:Measure (BVSpace d)) [IsFiniteMeasure ν] (ha:G.mass≪ν)
    (φ:BVSpace d→ℝ):
    (∫ x,φ x • pullPolar G ν x ∂ν)=(∫ x,φ x • G.polar x ∂G.mass) := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [show (fun x=>φ x • pullPolar G ν x)=(fun x=>(G.mass.rnDeriv ν x).toReal • (φ x • G.polar x)) by
    funext x;unfold pullPolar;rw [smul_smul,smul_smul,mul_comm],integral_rnDeriv_smul ha]

lemma polarGradient_test_eq {d:ℕ} {u:BVSpace d→ℝ}
    (G H:PolarGradient univ u) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤ : ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ):
    (∫ x,φ x • G.polar x ∂G.mass)=(∫ x,φ x • H.polar x ∂H.mass) := by
  apply ext_inner_left ℝ
  intro v
  rw [←integral_inner (polarGradient_mul_test_integrable G φ hφ.continuous hK) v,
    ←integral_inner (polarGradient_mul_test_integrable H φ hφ.continuous hK) v]
  change (∫ x,@inner ℝ _ _ v (φ x • G.polar x) ∂G.mass)=(∫ x,@inner ℝ _ _ v (φ x • H.polar x) ∂H.mass)
  have hh := (G.ibp φ hφ hK (subset_univ _) v).symm.trans (H.ibp φ hφ hK (subset_univ _) v)
  convert hh using 1 <;> apply integral_congr_ae <;> apply Eventually.of_forall <;> intro x
  · change @inner ℝ _ _ v (φ x • G.polar x)=φ x*@inner ℝ _ _ (G.polar x) v
    rw [real_inner_smul_right,real_inner_comm v]
  · change @inner ℝ _ _ v (φ x • H.polar x)=φ x*@inner ℝ _ _ (H.polar x) v
    rw [real_inner_smul_right,real_inner_comm v]

/-- The polar definition really determines a unique variation measure:
a common finite reference measure yields equal Radon-Nikodym vector densities
by the actual test-function uniqueness theorem. -/
theorem polarGradient_mass_unique {d:ℕ} {u:BVSpace d→ℝ}
    (G H:PolarGradient univ u):G.mass=H.mass := by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let ν:=G.mass+H.mass
  have hG:G.mass≪ν:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪ν:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  haveI:IsFiniteMeasure ν :=by unfold ν;infer_instance
  have ht:pullPolar G ν=ᵐ[ν]pullPolar H ν:=by
    apply ae_eq_of_integral_contDiff_smul_eq (pullPolar_integrable G ν hG).locallyIntegrable
      (pullPolar_integrable H ν hH).locallyIntegrable
    intro φ hφ hK
    rw [pullPolar_test_identity G ν hG φ,pullPolar_test_identity H ν hH φ]
    exact polarGradient_test_eq G H φ hφ hK
  have hrn:G.mass.rnDeriv ν=ᵐ[ν]H.mass.rnDeriv ν:=by
    filter_upwards [ht,pullPolar_norm G ν hG,pullPolar_norm H ν hH,
      Measure.rnDeriv_lt_top G.mass ν,Measure.rnDeriv_lt_top H.mass ν] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  rw [←Measure.withDensity_rnDeriv_eq G.mass ν hG,←Measure.withDensity_rnDeriv_eq H.mass ν hH,
    withDensity_congr_ae hrn]

end
end R136
