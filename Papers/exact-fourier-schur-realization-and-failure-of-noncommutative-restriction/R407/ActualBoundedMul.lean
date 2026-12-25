import R407.ActualCoefficientRecovery
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000

section Generic
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
variable (b:X→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)

include hb hC in
lemma boundedMul_memLp (f:Lp ℂ 2 μ) : MemLp (fun x=>b x*f x) 2 μ := by
  apply (Lp.memLp f).of_le_mul ((hb.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def boundedMulL2 (f:Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMul_memLp b hb hC f).toLp _

lemma boundedMulL2_ae (f:Lp ℂ 2 μ) :
    (boundedMulL2 b hb hC f:X→ℂ)=ᵐ[μ] fun x=>b x*f x :=
  (boundedMul_memLp b hb hC f).coeFn_toLp

def boundedMulLin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun:=boundedMulL2 b hb hC
  map_add' f g := by
    apply Lp.ext
    filter_upwards [boundedMulL2_ae b hb hC (f+g),boundedMulL2_ae b hb hC f,
      boundedMulL2_ae b hb hC g,Lp.coeFn_add f g,
      Lp.coeFn_add (boundedMulL2 b hb hC f) (boundedMulL2 b hb hC g)] with x h1 h2 h3 h4 h5
    change boundedMulL2 b hb hC (f+g) x=(boundedMulL2 b hb hC f+boundedMulL2 b hb hC g) x
    rw [h1,h4,h5]
    change b x*(f x+g x)=boundedMulL2 b hb hC f x+boundedMulL2 b hb hC g x
    rw [h2,h3,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [boundedMulL2_ae b hb hC (c•f),boundedMulL2_ae b hb hC f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (boundedMulL2 b hb hC f)] with x h1 h2 h3 h4
    change boundedMulL2 b hb hC (c•f) x=(c•boundedMulL2 b hb hC f) x
    rw [h1,h3,h4]
    change b x*(c*f x)=c*boundedMulL2 b hb hC f x
    rw [h2]
    ring

lemma boundedMul_norm (f:Lp ℂ 2 μ) :
    ‖boundedMulLin b hb hC f‖≤C*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedMulL2_ae b hb hC f] with x hx
  change ‖boundedMulL2 b hb hC f x‖≤C*‖f x‖
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def boundedMulOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (boundedMulLin b hb hC).mkContinuous C (boundedMul_norm b hb hC)

lemma boundedMulOp_ae (f:Lp ℂ 2 μ) :
    (boundedMulOp b hb hC f:X→ℂ)=ᵐ[μ] fun x=>b x*f x :=
  boundedMulL2_ae b hb hC f

theorem boundedMulOp_norm (hunit:∀x,‖b x‖=1) (f:Lp ℂ 2 μ) :
    ‖boundedMulOp b hb hC f‖=‖f‖ := by
  have h : (∫⁻x,‖boundedMulOp b hb hC f x‖ₑ^2 ∂μ)=∫⁻x,‖f x‖ₑ^2 ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [boundedMulOp_ae b hb hC f] with x hx
    change ‖boundedMulOp b hb hC f x‖ₑ^2=_
    rw [hx,enorm_mul]
    have he : ‖b x‖ₑ=1 := by rw [←ofReal_norm,hunit]; simp
    rw [he,one_mul]
  rw [←actualLp2_energy,←actualLp2_energy] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  nlinarith [norm_nonneg (boundedMulOp b hb hC f),norm_nonneg f]

end Generic
end
end R407
