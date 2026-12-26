import AcuteSets.BrunnMinkowski
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.Convolution

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal BigOperators

def gaussianProduct (n : ℕ) : Measure (R193.Actual.RealCoords n) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance gaussianProduct_probability (n : ℕ) : IsProbabilityMeasure (gaussianProduct n) := by
  unfold gaussianProduct; infer_instance

def gaussianLinear {n : ℕ} (v : R193.Actual.RealCoords n) (x : R193.Actual.RealCoords n) : ℝ :=
  ∑ i, v i*x i

def gaussianVariance {n : ℕ} (v : R193.Actual.RealCoords n) : ℝ≥0 :=
  ∑ i, ⟨v i^2,sq_nonneg _⟩

theorem gaussianLinear_measurable {n : ℕ} (v : R193.Actual.RealCoords n) :
    Measurable (gaussianLinear v) := by
  unfold gaussianLinear
  exact Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).const_mul _)

theorem gaussianProduct_cons (n : ℕ) : MeasurePreserving
    (fun x : ℝ×R193.Actual.RealCoords n => (Fin.cons x.1 x.2 : Fin (n+1)→ℝ))
    ((gaussianReal 0 1).prod (gaussianProduct n)) (gaussianProduct (n+1)) := by
  simpa [R193.Actual.RealCoords,gaussianProduct,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv] using
    MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0)
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>gaussianReal 0 1) 0)

/-- The distribution of a sum of two functions on an actual product
probability is the convolution of the true image laws. -/
theorem product_sum_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α→ℝ} {g : β→ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measure.map (fun p : α×β => f p.1+g p.2) (μ.prod ν)=
      (Measure.map f μ).conv (Measure.map g ν) := by
  rw [Measure.conv,Measure.map_prod_map _ _ hf hg,Measure.map_map measurable_add (hf.prodMap hg)]
  rfl

/-- The genuine product of n independent scalar standard Gaussians has
Gaussian projections with exactly the squared coefficient variance.
This is proved by finite-dimensional induction through product laws
and the established scalar Gaussian convolution theorem. -/
theorem gaussianProduct_linear_map : ∀ (n : ℕ) (v : R193.Actual.RealCoords n),
    Measure.map (gaussianLinear v) (gaussianProduct n)=gaussianReal 0 (gaussianVariance v) := by
  intro n
  induction n with
  | zero =>
    intro v
    have he : gaussianLinear v=(fun _ : R193.Actual.RealCoords 0=>0) := by funext x; simp [gaussianLinear]
    rw [he,gaussianProduct,Measure.pi_of_empty _ 0,Measure.map_dirac measurable_const]
    simp [gaussianVariance,gaussianReal_zero_var]
  | succ n ih =>
    intro v
    have hpres := gaussianProduct_cons n
    rw [←hpres.map_eq,Measure.map_map (gaussianLinear_measurable v) hpres.measurable]
    have he : (gaussianLinear v ∘ (fun x : ℝ×R193.Actual.RealCoords n =>
        (Fin.cons x.1 x.2 : Fin (n+1)→ℝ))) =
        (fun p : ℝ×R193.Actual.RealCoords n => v 0*p.1+gaussianLinear (Fin.tail v) p.2) := by
      funext p; simp [Function.comp,gaussianLinear,Fin.sum_univ_succ,Fin.tail]
    rw [he,product_sum_map _ _ (measurable_id'.const_mul (v 0)) (gaussianLinear_measurable _),
      gaussianReal_map_const_mul,ih,gaussianReal_conv_gaussianReal]
    simp [gaussianVariance,Fin.sum_univ_succ,Fin.tail]

/-- Actual standard Gaussian law on Euclidean space. -/
def standardGaussian (n : ℕ) : Measure (Point n) :=
  Measure.map (coord n).symm (gaussianProduct n)

/-- Its projection along each unit vector is exactly the scalar standard
normal law, as required in both actual heat estimates. -/
theorem standardGaussian_unit_projection {n : ℕ} {v : Point n} (hv : ‖v‖=1) :
    Measure.map (fun x : Point n => ⟪v,x⟫_ℝ) (standardGaussian n)=gaussianReal 0 1 := by
  have hlin : Continuous (fun x : Point n => ⟪v,x⟫_ℝ) := continuous_const.inner continuous_id
  rw [standardGaussian,Measure.map_map hlin.measurable (coord n).symm.continuous.measurable]
  have he : (fun x : Point n => ⟪v,x⟫_ℝ) ∘ (coord n).symm = gaussianLinear (coord n v) := by
    funext x
    simp only [Function.comp,PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real,gaussianLinear]
    congr 1
    funext i
    change x i*v i=v i*x i
    ring
  rw [he,gaussianProduct_linear_map]
  have hh : gaussianVariance (coord n v)=1 := by
    apply NNReal.eq
    simp only [gaussianVariance,NNReal.coe_sum,NNReal.coe_mk,NNReal.coe_one]
    have h : ⟪v,v⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
    simp only [PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real] at h
    simpa [pow_two] using h
  rw [hh]

end AcuteSets
