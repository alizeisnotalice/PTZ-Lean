import R248.ActualSphereMeasure
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
namespace R248.Actual
open MeasureTheory Set Metric Finset
open scoped RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereAxis {d:ℕ} (i:Fin d) : Space d := EuclideanSpace.single i 1
def spherePartial {d:ℕ} (f:Space d→ℝ) (i:Fin d) (x:Space d) :=
  fderiv ℝ f x (sphereAxis i)
def sphereGradient {d:ℕ} (f:Space d→ℝ) (x:Space d) : Space d :=
  (WithLp.equiv 2 (Fin d→ℝ)).symm (fun i=>spherePartial f i x)
def sphereLaplacian {d:ℕ} (f:Space d→ℝ) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (spherePartial f i) i x
def sphereDivergence {d:ℕ} (F:Space d→Space d) (x:Space d) : ℝ :=
  ∑ i:Fin d,spherePartial (fun y=>F y i) i x

lemma sphereAxis_apply {d:ℕ} (i j:Fin d): sphereAxis i j=if j=i then 1 else 0 := by
  simp [sphereAxis,EuclideanSpace.single_apply]
lemma sphereAxis_norm {d:ℕ} (i:Fin d): ‖sphereAxis i‖=1 := by simp [sphereAxis]
lemma sphereGradient_apply {d:ℕ} (f:Space d→ℝ) (x:Space d) (i:Fin d):
    sphereGradient f x i=spherePartial f i x := rfl
lemma sphere_fderiv_sum {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v=∑ i:Fin d,v i*spherePartial f i x := by
  have he: v=∑ i:Fin d,v i • sphereAxis i := by
    simpa [sphereAxis,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  conv_lhs => rw [he]
  rw [map_sum]
  simp [spherePartial,map_smul,smul_eq_mul]
lemma sphere_fderiv_inner {d:ℕ} (f:Space d→ℝ) (x v:Space d):
    fderiv ℝ f x v = ⟪sphereGradient f x, v⟫_ℝ := by
  rw [sphere_fderiv_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [sphereGradient_apply,real_inner_comm,RCLike.inner_apply]
  simp [mul_comm]

lemma spherePartial_mul {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y*g y) i x=spherePartial f i x*g x+f x*spherePartial g i x := by
  have h:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold spherePartial
  rw [h]
  simp [mul_comm,add_comm]
lemma spherePartial_add {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y+g y) i x=spherePartial f i x+spherePartial g i x := by
  unfold spherePartial
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_sub {d:ℕ} {f g:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (hg:DifferentiableAt ℝ g x) (i:Fin d):
    spherePartial (fun y=>f y-g y) i x=spherePartial f i x-spherePartial g i x := by
  unfold spherePartial
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl
lemma spherePartial_const_mul {d:ℕ} {f:Space d→ℝ} {x:Space d} (hf:DifferentiableAt ℝ f x)
    (c:ℝ) (i:Fin d):spherePartial (fun y=>c*f y) i x=c*spherePartial f i x := by
  unfold spherePartial
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma spherePartial_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f) (i:Fin d):
    ContDiff ℝ ⊤ (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma sphereLaplacian_contDiff {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f):
    ContDiff ℝ ⊤ (sphereLaplacian f) := by
  unfold sphereLaplacian
  exact ContDiff.sum (fun i hi=>(spherePartial_contDiff (spherePartial_contDiff hf i) i))

lemma sphere_coord_proj_differentiable {d:ℕ} (i:Fin d):
    Differentiable ℝ (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).differentiable
lemma sphere_coord_proj_contDiff {d:ℕ} (i:Fin d) {n:WithTop ℕ∞} :
    ContDiff ℝ n (fun x:Space d=>x i) :=
  (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff
lemma spherePartial_coord {d:ℕ} (i j:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>x j) i x=if j=i then 1 else 0 := by
  unfold spherePartial
  rw [show fderiv ℝ (fun x:Space d=>x j) x=EuclideanSpace.proj (𝕜:=ℝ) j from
    (EuclideanSpace.proj (𝕜:=ℝ) j).fderiv]
  exact sphereAxis_apply i j

/-- Genuine whole-space directional derivative integrates to zero for C¹
compactly supported scalar functions. Use the actual Lipschitz integration
by parts lemma with the constant-one test, not a boundary axiom. -/
theorem sphere_integral_partial_zero {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f)
    (hcomp:HasCompactSupport f) (i:Fin d):
    (∫ x,spherePartial f i x)=0 := by
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hcomp hf le_rfl
  have hconst : LipschitzWith 0 (fun _:Space d=>(1:ℝ)):=LipschitzWith.const _
  have H:=LipschitzWith.integral_lineDeriv_mul_eq (μ:=volume) hconst hC hcomp (-sphereAxis i)
  have hzero (x:Space d):lineDeriv ℝ (fun _:Space d=>(1:ℝ)) x (-sphereAxis i)=0 := by
    rw [(differentiableAt_const (c:=(1:ℝ))).lineDeriv_eq_fderiv]
    simp
  simp_rw [hzero,zero_mul,integral_zero,neg_neg,mul_one] at H
  suffices (∫ x,lineDeriv ℝ f x (sphereAxis i))=∫ x,spherePartial f i x by rw [←this];exact H.symm
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x=> (hf.differentiable le_rfl x).lineDeriv_eq_fderiv)

#print axioms sphere_integral_partial_zero
end
end R248.Actual
