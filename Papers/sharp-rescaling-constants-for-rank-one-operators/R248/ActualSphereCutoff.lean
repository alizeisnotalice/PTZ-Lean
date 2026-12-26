import R248.ActualSphereDifferential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereCutArg {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := (R^2+ε-‖x‖^2)/ε
def sphereCut {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ := Real.smoothTransition (sphereCutArg R ε x)
def sphereCutSlope {d:ℕ} (R ε:ℝ) (x:Space d) : ℝ :=
  (2/ε)*deriv Real.smoothTransition (sphereCutArg R ε x)

lemma sphereCut_contDiff {d:ℕ} (R ε:ℝ) {n:ℕ∞} :
    ContDiff ℝ n (sphereCut (d:=d) R ε) := by
  unfold sphereCut sphereCutArg
  have hn : ContDiff ℝ n (fun x:Space d=>‖x‖^2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff (n:=n)).comp ((contDiff_const.sub hn).div_const ε)

lemma sphereCut_range {d:ℕ} (R ε:ℝ) (x:Space d):
    0≤sphereCut R ε x ∧ sphereCut R ε x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma sphereCut_one {d:ℕ} {R ε:ℝ} (hR:0<R) (he:0<ε) (x:Space d) (hx:‖x‖≤R) :
    sphereCut R ε x=1 := by
  apply Real.smoothTransition.one_of_one_le
  unfold sphereCutArg
  rw [le_div_iff₀ he,one_mul]
  nlinarith [sq_le_sq₀ (norm_nonneg x) hR.le |>.mpr hx]
lemma sphereCut_zero {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε≤‖x‖^2):
    sphereCut R ε x=0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le)

lemma smoothTransition_deriv_zero_of_lt {t:ℝ} (ht:t<0) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>0 := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact Real.smoothTransition.zero_of_nonpos hx.le
  exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_zero_of_gt {t:ℝ} (ht:1<t) : deriv Real.smoothTransition t=0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _=>1 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h).deriv
lemma smoothTransition_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n:=1)).continuous_deriv le_rfl

lemma sphereCutSlope_cont {d:ℕ} (R ε:ℝ) : Continuous (sphereCutSlope (d:=d) R ε) := by
  unfold sphereCutSlope sphereCutArg
  exact continuous_const.mul (smoothTransition_deriv_cont.comp
    ((continuous_const.sub (continuous_norm.pow _)).div_const _))
lemma sphereCutSlope_zero_outer {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:R^2+ε<‖x‖^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_lt (div_neg_of_neg_of_pos (sub_neg.mpr hx) he),mul_zero]
lemma sphereCutSlope_zero_inner {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (hx:‖x‖^2<R^2):
    sphereCutSlope R ε x=0 := by
  unfold sphereCutSlope sphereCutArg
  rw [smoothTransition_deriv_zero_of_gt (by rw [lt_div_iff₀ he]; linarith),mul_zero]

lemma sphereCut_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCut (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCut_zero he x hs.le)

lemma sphereCutSlope_hasCompactSupport {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε):
    HasCompactSupport (sphereCutSlope (d:=d) R ε) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space d) (Real.sqrt (R^2+ε)))
  intro x hx
  simp only [mem_closedBall,dist_zero_right]
  by_contra! h
  have hs : R^2+ε<‖x‖^2 := by
    have hh := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr h
    rwa [Real.sq_sqrt (by positivity)] at hh
  exact hx (sphereCutSlope_zero_outer he x hs)

lemma spherePartial_line {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x) (i:Fin d):
    HasDerivAt (fun t:ℝ=>f (x+t • sphereAxis i)) (spherePartial f i x) 0 := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa [spherePartial] using h
lemma sphereAxis_inner {d:ℕ} (x:Space d) (i:Fin d): ⟪x,sphereAxis i⟫_ℝ=x i := by
  rw [PiLp.inner_apply]
  simp [sphereAxis_apply,RCLike.inner_apply,Finset.sum_ite_eq',mul_comm]

lemma sphereCut_partial {d:ℕ} {R ε:ℝ} (he:0<ε) (x:Space d) (i:Fin d):
    spherePartial (sphereCut R ε) i x= -sphereCutSlope R ε x * x i := by
  have hline := (hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const (sphereAxis i))
  simp only [id_eq,one_smul,zero_add] at hline
  have hs := hline.norm_sq
  have harg := ((hasDerivAt_const (0:ℝ) (R^2+ε)).sub hs).div_const ε
  simp only [zero_smul,add_zero,sphereAxis_inner,zero_sub] at harg
  have h := ((Real.smoothTransition.contDiff (n:=1)).differentiable le_rfl
    (sphereCutArg R ε x)).hasDerivAt.comp_of_eq 0 harg (by simp [sphereCutArg])
  have hf := (sphereCut_contDiff R ε (n:=1)).differentiable le_rfl x
  have hh:=spherePartial_line hf i
  unfold sphereCut sphereCutArg at hh
  have H := hh.unique (by simpa [sphereCutArg] using h)
  unfold sphereCut sphereCutArg
  rw [H]
  unfold sphereCutSlope sphereCutArg
  ring

#print axioms sphereCut_partial
end
end R248.Actual
