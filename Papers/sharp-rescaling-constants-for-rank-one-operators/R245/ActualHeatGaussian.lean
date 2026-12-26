import R245.GaussianLower
import Mathlib
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

abbrev HeatSpace (d:ℕ) := Fin d → ℝ

def radiusSq {d:ℕ} (x:HeatSpace d) : ℝ := ∑ i,x i^2

lemma radiusSq_nonneg {d:ℕ} (x:HeatSpace d) : 0≤radiusSq x :=
  Finset.sum_nonneg fun i _=>sq_nonneg _

/-- Actual one-dimensional probability-normalized heat kernel, in
Lebesgue coordinates. -/
def heat1 (t x y:ℝ) : ℝ :=
  (Real.sqrt (4*Real.pi*t))⁻¹ * Real.exp (-(y-x)^2/(4*t))

lemma heat1_nonneg (t x y:ℝ) : 0≤heat1 t x y := by unfold heat1; positivity

lemma heat1_pdf (t x y:ℝ) (ht:0<t) :
    heat1 t x y=gaussianPDFReal x ⟨2*t,by positivity⟩ y := by
  rw [heat1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  congr 1 <;> ring_nf

lemma heat1_integrable (t x:ℝ) (ht:0<t) : Integrable (heat1 t x) := by
  have h : heat1 t x=gaussianPDFReal x ⟨2*t,by positivity⟩ := funext fun y=>heat1_pdf t x y ht
  rw [h]
  exact integrable_gaussianPDFReal _ _

lemma heat1_mass (t x:ℝ) (ht:0<t) : ∫ y,heat1 t x y=1 := by
  simp_rw [heat1_pdf t x _ ht]
  exact integral_gaussianPDFReal_eq_one _ (by
    intro hz; have hh := congrArg NNReal.toReal hz; change 2*t=0 at hh; linarith)

/-- Actual d-dimensional product heat kernel, equivalent to the Euclidean
Gaussian (4πt)^(-d/2) exp(-|x-y|²/(4t)). -/
def heatKernel (d:ℕ) (t:ℝ) (x y:HeatSpace d) : ℝ :=
  ∏ i,heat1 t (x i) (y i)

lemma heatKernel_nonneg {d:ℕ} (t:ℝ) (x y:HeatSpace d) : 0≤heatKernel d t x y :=
  Finset.prod_nonneg fun i _=>heat1_nonneg t _ _

lemma heatKernel_measurable {d:ℕ} :
    Measurable (fun z:ℝ×HeatSpace d×HeatSpace d=>heatKernel d z.1 z.2.1 z.2.2) := by
  unfold heatKernel heat1
  fun_prop

lemma heatKernel_integrable {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    Integrable (heatKernel d t x) :=
  by
    simpa [heatKernel,volume_pi] using (Integrable.fin_nat_prod (fun i:Fin d=>heat1_integrable t (x i) ht))

lemma heatKernel_mass {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    ∫ y,heatKernel d t x y=1 := by
  unfold heatKernel
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [heat1_mass t _ ht]
  simp

lemma heatKernel_exp {d:ℕ} (t:ℝ) (x y:HeatSpace d) (ht:0<t) :
    heatKernel d t x y=(4*Real.pi*t)^(-(d:ℝ)/2)*Real.exp (-radiusSq (y-x)/(4*t)) := by
  unfold heatKernel heat1 radiusSq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity),← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · congr 1
    rw [← Finset.sum_div,← Finset.sum_neg_distrib]
    rfl

/-- True heat convolution P_t f. Its t=0 branch is the identity. -/
def heatP {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℂ :=
  if t=0 then f x else ∫ y,(heatKernel d t x y:ℂ)*f y

/-- Kernel derivative in an actual coordinate, not an abstract gradient.
For positive t this is the usual derivative of the heat convolution. -/
def heatGrad {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℂ :=
  ∫ y,(((y i-x i)/(2*t))*heatKernel d t x y:ℝ)*f y

def heatGradSq {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  ∑ i,‖heatGrad t f i x‖^2

lemma heatGradSq_nonneg {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤heatGradSq t f x := Finset.sum_nonneg fun i _=>sq_nonneg _

def heatPos {d:ℕ} (t:ℝ) (f:HeatSpace d→ℝ≥0∞) (x:HeatSpace d) : ℝ≥0∞ :=
  if t=0 then f x else ∫⁻ y,ENNReal.ofReal (heatKernel d t x y)*f y

def actualQ {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ≥0∞ :=
  heatPos (lam*t) (fun y=>ENNReal.ofReal (heatGradSq t f y)) x

def actualSquare {d:ℕ} (lam:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ≥0∞ :=
  (∫⁻ t in Ioi (0:ℝ), actualQ lam t f x)^(1/2:ℝ)

def complexInputEnergy {d:ℕ} (p:ℝ) (f:HeatSpace d→ℂ) : ℝ≥0∞ :=
  ∫⁻ x,‖f x‖ₑ^p

def squareOutputEnergy {d:ℕ} (p lam:ℝ) (f:HeatSpace d→ℂ) : ℝ≥0∞ :=
  ∫⁻ x,(actualSquare lam f x)^p

def heatAdmissible (d:ℕ) (p lam:ℝ) (C:ℝ≥0∞) : Prop :=
  ∀ f:HeatSpace d→ℂ,MemLp f (ENNReal.ofReal p) volume→
    squareOutputEnergy p lam f ≤ C^p*complexInputEnergy p f

def actualOpNorm (d:ℕ) (p lam:ℝ) : ℝ≥0∞ := sInf {C|heatAdmissible d p lam C}

def gaussInput (d:ℕ) (x:HeatSpace d) : ℂ := Real.exp (-radiusSq x/2)

lemma gaussInput_measurable (d:ℕ) : Measurable (gaussInput d) := by
  unfold gaussInput radiusSq
  fun_prop

lemma gaussInput_norm (d:ℕ) (x:HeatSpace d) :
    ‖gaussInput d x‖=Real.exp (-radiusSq x/2) := by
  unfold gaussInput
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

/-- Scalar completion of the square: actual heat density times a Gaussian
is a mass factor times another actual Gaussian probability density. -/
lemma heat1_gauss_product (t b x y:ℝ) (ht:0<t) (hb:0≤b) :
    let v:=1+4*b*t
    heat1 t x y*Real.exp (-b*y^2)=
      ((Real.sqrt v)⁻¹*Real.exp (-b*x^2/v))*
      gaussianPDFReal (x/v) ⟨2*t/v,by dsimp [v]; positivity⟩ y := by
  intro v
  have hv : 0<v := by dsimp [v]; positivity
  have ha : 0<4*Real.pi*t := by positivity
  rw [heat1,gaussianPDFReal_def]
  simp only [NNReal.coe_mk]
  have hnorm : Real.sqrt v*Real.sqrt (2*Real.pi*(2*t/v))=Real.sqrt (4*Real.pi*t) := by
    rw [← Real.sqrt_mul hv.le]
    congr 1
    field_simp [ne_of_gt hv]; ring
  have hexp : -(y-x)^2/(4*t) + (-b*y^2) =
      -b*x^2/v + (-(y-x/v)^2/(2*(2*t/v))) := by
    dsimp [v]
    field_simp [ne_of_gt ht,ne_of_gt (by positivity : 0<1+4*b*t)]
    <;> ring
  rw [mul_assoc,← Real.exp_add]
  have he : (Real.sqrt v)⁻¹*Real.exp (-b*x^2/v)*
      ((Real.sqrt (2*Real.pi*(2*t/v)))⁻¹*Real.exp (-(y-x/v)^2/(2*(2*t/v)))) =
      ((Real.sqrt v*Real.sqrt (2*Real.pi*(2*t/v)))⁻¹)*
        Real.exp (-b*x^2/v + (-(y-x/v)^2/(2*(2*t/v)))) := by
    rw [Real.exp_add,mul_inv]; ring
  rw [he,hnorm,hexp]

lemma heat1_gauss_integral (t b x:ℝ) (ht:0<t) (hb:0≤b) :
    ∫ y,heat1 t x y*Real.exp (-b*y^2)=
      (Real.sqrt (1+4*b*t))⁻¹*Real.exp (-b*x^2/(1+4*b*t)) := by
  simp_rw [heat1_gauss_product t b x _ ht hb]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ (by
    intro hz
    have hh := congrArg NNReal.toReal hz
    change 2*t/(1+4*b*t)=0 at hh
    exact (ne_of_gt (by positivity : 0<2*t/(1+4*b*t))) hh)]
  ring

end
end R245
