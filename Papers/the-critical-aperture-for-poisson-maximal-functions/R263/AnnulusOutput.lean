import R263.AnnulusTest
import R263.ShellAmplitude
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma scaled_shell_integrand (n:ℕ) {p r α ρ u A:ℝ} (hp:0<p) (hr:1<r) (hα:0<α)
    (hA:A<1) (hρ:ρ∈Icc (1-A) (1+A)) (hu:u∈Ioo (-1:ℝ) 1):
    ENNReal.ofReal ((((n:ℝ)+1)*shellT r α/Real.pi)*r^(((n:ℝ)+2)/p))*
      shellIntegrand n (shellT r α) (shellB r α) (annulusProfileE (n+2) p A) ρ u =
      ENNReal.ofReal (shellAmplitude n p r α ρ u) := by
  have hρ0:0<ρ:=by linarith [hρ.1]
  have hu2:u^2<1:=by nlinarith [mul_pos (show 0<1-u by linarith [hu.2]) (show 0<1+u by linarith [hu.1])]
  have hD:=shellD_positive (ρ:=ρ) hr hα hu2
  have ht:=shellT_pos hr hα
  have hU:0≤angularWeight n u:=Real.rpow_nonneg (by linarith) _
  unfold shellIntegrand annulusProfileE annulusProfile shellAmplitude
  rw [indicator_of_mem hρ]
  push_cast
  have hM:0≤((n:ℝ)+1)*shellT r α/Real.pi*r^(((n:ℝ)+2)/p):=by positivity
  have hK:0≤ρ^(n+1)*angularWeight n u / shellD (shellT r α) (shellB r α) ρ u^(((n:ℝ)+3)/2):=
    div_nonneg (mul_nonneg (pow_nonneg hρ0.le _) hU) (Real.rpow_nonneg hD.le _)
  rw [← mul_assoc,← ENNReal.ofReal_mul hM,← ENNReal.ofReal_mul (mul_nonneg hM hK)]
  congr 1
  ring

lemma shell_rect_integral_lower (n:ℕ) {p r α A w L:ℝ} (hp:0<p) (hr:1<r) (hα:0<α)
    (hA:A<1) (hw:0<w) (hwA:w≤A) (hL:0≤L)
    (hU:Icc (shellUStar r-w) (shellUStar r+w)⊆Ioo (-1:ℝ) 1)
    (hamp:∀ρ∈Icc (1-w) (1+w),∀u∈Icc (shellUStar r-w) (shellUStar r+w),
      L≤shellAmplitude n p r α ρ u) :
    ENNReal.ofReal (4*w^2*L)≤ENNReal.ofReal (r^(((n:ℝ)+2)/p))*
      poissonPos (shellT r α) (fun z:Space (n+2)=>annulusProfileE (n+2) p A (radius z))
        (axis (shellB r α)) := by
  let t:=shellT r α
  let b:=shellB r α
  let G:=annulusProfileE (n+2) p A
  let C:=((n:ℝ)+1)*t/Real.pi*r^(((n:ℝ)+2)/p)
  let I:=Icc (1-w) (1+w)
  let J:=Icc (shellUStar r-w) (shellUStar r+w)
  have ht:0<t:=shellT_pos hr hα
  have hG:Measurable G:=(annulusProfile_measurable _ _ _).ennreal_ofReal
  have hC:0≤C:=by dsimp[C]; positivity
  have hR0:0≤r^(((n:ℝ)+2)/p):=Real.rpow_nonneg (by linarith) _
  rw [actual_shell_integral n ht b hG,← mul_assoc,← ENNReal.ofReal_mul hR0]
  have hEq:r^(((n:ℝ)+2)/p)*(((n:ℝ)+1)*t/Real.pi)=C:=by dsimp[C];ring
  rw [hEq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hI:I⊆Ioi (0:ℝ):=fun ρ hρ=>by dsimp[I] at hρ; exact show 0<ρ by linarith [hρ.1]
  have hIA:I⊆Icc (1-A) (1+A):=fun ρ hρ=>⟨by linarith [hρ.1],by linarith [hρ.2]⟩
  have hJ:J⊆Ioo (-1:ℝ) 1:=hU
  have hvolI:volume I=ENNReal.ofReal (2*w):=by unfold I;rw [Real.volume_Icc];congr 1;ring
  have hvolJ:volume J=ENNReal.ofReal (2*w):=by unfold J;rw [Real.volume_Icc];congr 1;ring
  calc
    _ = ∫⁻ ρ in I,∫⁻ u in J,ENNReal.ofReal L := by
      rw [setLIntegral_const,setLIntegral_const,hvolJ,hvolI,
        ← ENNReal.ofReal_mul hL,← ENNReal.ofReal_mul (by positivity)]
      congr 1;ring
    _≤∫⁻ ρ in I,∫⁻ u in J,ENNReal.ofReal C*shellIntegrand n t b G ρ u := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)] with ρ hρ
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with u hu
      change ENNReal.ofReal L≤ENNReal.ofReal C*shellIntegrand n t b G ρ u
      rw [scaled_shell_integrand n hp hr hα hA (hIA hρ) (hJ hu)]
      exact ENNReal.ofReal_le_ofReal (hamp ρ hρ u hu)
    _≤_ := lintegral_mono' (Measure.restrict_mono hI le_rfl)
      (fun ρ=>lintegral_mono' (Measure.restrict_mono hJ le_rfl) le_rfl)

lemma axis_radius_sub {n:ℕ} (a b:ℝ):radius (axis (n:=n) a-axis b)=|a-b| := by
  have hTail:tailVec (axis (n:=n) b)=0:=by funext i; simp [tailVec,axis]
  have hzero:radius (0:Space n)=0:=by unfold radius R245.radiusSq; simp
  unfold radius
  rw [radiusSq_axis_sub,show (axis (n:=n) b) 0=b by simp [axis],hTail,hzero]
  simp [Real.sqrt_sq_eq_abs]

lemma axis_smul {n:ℕ} (c b:ℝ):c • axis (n:=n) b=axis (c*b) := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i <;> simp [axis,Pi.smul_apply,smul_eq_mul]

theorem annulus_cone_local_lower (n:ℕ) {p r α A w L:ℝ} (hp:0<p) (hr:1<r) (hα:0<α)
    (hA:A<1) (hw:0<w) (hwA:w≤A) (hL:0≤L)
    (hU:Icc (shellUStar r-w) (shellUStar r+w)⊆Ioo (-1:ℝ) 1)
    (hamp:∀ρ∈Icc (1-w) (1+w),∀u∈Icc (shellUStar r-w) (shellUStar r+w),
      L≤shellAmplitude n p r α ρ u)
    (x:Space (n+2)) (hx:radius x=r):
    ENNReal.ofReal (4*w^2*L*r^(-((n:ℝ)+2)/p)) ≤ coneMax α (annulusInput (n+2) p A) x := by
  let t:=shellT r α
  let b:=shellB r α
  let y:Space (n+2):=(b/r) • x
  have hr0:0<r:=by linarith
  have ht:0<t:=shellT_pos hr hα
  obtain ⟨B,hB⟩:=exists_radial_rotation x (by rw [hx];exact hr0)
  rw [hx] at hB
  have hY:basisRotation B y=axis b := by
    unfold y
    rw [basisRotation_smul,hB,axis_smul,div_mul_cancel₀ _ hr0.ne']
  have hxy:radius (y-x)≤α*t := by
    rw [← basisRotation_radius B (y-x),basisRotation_sub,hY,hB,axis_radius_sub]
    have hadm:r-b=α*t:=shell_admissible hr0.ne'
    rw [show b-r=-(r-b) by ring,abs_neg,hadm,abs_of_nonneg (mul_nonneg hα.le ht.le)]
  have hP:=shell_rect_integral_lower n hp hr hα hA hw hwA hL hU hamp
  have hG:Measurable (annulusProfileE (n+2) p A):=(annulusProfile_measurable _ _ _).ennreal_ofReal
  rw [← hY,basisRotation_poisson B t y hG,← annulus_poisson_positive hp hA ht y] at hP
  have hrpow:0<r^(((n:ℝ)+2)/p):=Real.rpow_pos_of_pos hr0 _
  calc
    _ = ENNReal.ofReal (4*w^2*L)/(ENNReal.ofReal (r^(((n:ℝ)+2)/p))) := by
      rw [← ENNReal.ofReal_div_of_pos hrpow,show -((n:ℝ)+2)/p= -(((n:ℝ)+2)/p) by ring,Real.rpow_neg hr0.le]; simp only [div_eq_mul_inv]
    _≤_ := (ENNReal.div_le_iff_le_mul (Or.inl (by simp [hrpow])) (Or.inl ENNReal.ofReal_ne_top)).mpr
      (by rw [mul_comm (‖poissonP t (annulusInput (n+2) p A) y‖ₑ)];exact hP)
    _≤_ := coneMax_lower α _ x y ht hxy
end
end R263
