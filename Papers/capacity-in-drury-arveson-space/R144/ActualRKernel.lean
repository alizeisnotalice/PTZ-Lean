import R144.ActualOperatorNorm
import Mathlib.Algebra.Equiv.TransferInstance
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Construct the actual complex reproducing-kernel space of the real-part
kernel. The coefficient space is tagged with ULift to keep its distinct
Gram seminorm from the Drury--Arveson seminorm. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def RK (x y:Ball H):ℂ:=(R x.val y.val:ℂ)

lemma RK_symm (x y:Ball H):conj (RK y x)=RK x y:=by simp [RK,R_symm]

lemma RK_average (x y:Ball H):RK x y=(K x.val y.val+conj (K x.val y.val))/2:=by
  apply Complex.ext <;> simp [RK,R,Complex.div_re,Complex.div_im] <;> ring

theorem R_quadratic_average {ι:Type*} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ):
    (∑ i,∑ j,conj (c i)*c j*RK (x i) (x j)).re =
      ((∑ i,∑ j,conj (c i)*c j*K (x i).val (x j).val).re+
       (∑ i,∑ j,conj (conj (c i))*conj (c j)*K (x i).val (x j).val).re)/2:=by
  simp_rw [RK_average,←mul_div_assoc,mul_add,←Finset.sum_div,Finset.sum_add_distrib]
  have he:(∑ i,∑ j,conj (c i)*c j*conj (K (x i).val (x j).val))=
      conj (∑ i,∑ j,conj (conj (c i))*conj (c j)*K (x i).val (x j).val):=by
    simp [map_sum,map_mul,starRingEnd_self_apply]
  have hr : ∀ z:ℂ,(z/2).re=z.re/2 := by intro z; norm_num [Complex.div_re,Complex.normSq_ofNat] <;> ring
  rw [he,hr,Complex.add_re,Complex.conj_re]

theorem R_quadratic_real_nonneg {ι:Type*} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ):
    0≤(∑ i,∑ j,conj (c i)*c j*RK (x i) (x j)).re:=by
  rw [R_quadratic_average]
  exact div_nonneg (add_nonneg (K_quadratic_real_nonneg x c)
    (K_quadratic_real_nonneg x (fun i=>conj (c i)))) (by norm_num)

structure RKernelSpan (H:Type*) [NormedAddCommGroup H] where
  down : KernelSpan H

def rSpanEquiv : RKernelSpan H ≃ KernelSpan H where
  toFun := RKernelSpan.down
  invFun := RKernelSpan.mk
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

instance rSpanAddCommGroup : AddCommGroup (RKernelSpan H):=rSpanEquiv.addCommGroup
instance rSpanModule : Module ℂ (RKernelSpan H):=Equiv.module ℂ rSpanEquiv

def rSpanLinear : RKernelSpan H ≃ₗ[ℂ] KernelSpan H:=Equiv.linearEquiv ℂ rSpanEquiv

def rKernelForm (f g:RKernelSpan H):ℂ:=
  f.down.sum (fun x a=>g.down.sum (fun y b=>conj a*b*RK x y))

lemma rKernelForm_symm (f g:RKernelSpan H):conj (rKernelForm g f)=rKernelForm f g:=by
  unfold rKernelForm Finsupp.sum
  simp only [map_sum,map_mul,starRingEnd_self_apply,RK_symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

lemma rKernelForm_nonneg (f:RKernelSpan H):0≤(rKernelForm f f).re:=by
  classical
  have h:=R_quadratic_real_nonneg (fun x:{x//x∈f.down.support}=>x.val) (fun x=>f.down x.val)
  unfold rKernelForm Finsupp.sum
  have hf:(∑ x∈f.down.support,∑ y∈f.down.support,conj (f.down x)*f.down y*RK x y)=
      ∑ x:{x//x∈f.down.support},∑ y:{y//y∈f.down.support},
        conj (f.down x.val)*f.down y.val*RK x.val y.val:=by
    rw [Finset.sum_subtype f.down.support (fun _=>Iff.rfl)]
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_subtype f.down.support (fun _=>Iff.rfl) _
  rw [hf]
  exact h

lemma rKernelForm_add_left (f g h:RKernelSpan H):
    rKernelForm (f+g) h=rKernelForm f h+rKernelForm g h:=by
  unfold rKernelForm
  change (f.down+g.down).sum _=_
  rw [Finsupp.sum_add_index']
  · intro x
    simp
  · intro x a b
    simp only [map_add,add_mul,Finsupp.sum_add]

lemma rKernelForm_smul_left (f g:RKernelSpan H) (c:ℂ):
    rKernelForm (c•f) g=conj c*rKernelForm f g:=by
  unfold rKernelForm
  change (c•f.down).sum _=_
  rw [Finsupp.sum_smul_index (fun _=>by simp)]
  simp only [map_mul,←mul_assoc]
  unfold Finsupp.sum
  simp_rw [Finset.mul_sum,mul_assoc]

instance rKernelSpan_core : PreInnerProductSpace.Core ℂ (RKernelSpan H) where
  inner:=rKernelForm
  conj_inner_symm:=rKernelForm_symm
  re_inner_nonneg:=rKernelForm_nonneg
  add_left:=rKernelForm_add_left
  smul_left:=rKernelForm_smul_left

instance (priority:=2000) rKernelSpan_seminorm : SeminormedAddCommGroup (RKernelSpan H):=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (RKernelSpan H) _ _ _ rKernelSpan_core

instance (priority:=2000) rKernelSpan_normedSpace : NormedSpace ℂ (RKernelSpan H):=
  @InnerProductSpace.Core.toSeminormedSpace ℂ (RKernelSpan H) _ _ _ rKernelSpan_core

instance rKernelSpan_innerProductSpace : InnerProductSpace ℂ (RKernelSpan H) where
  inner:=rKernelForm
  norm_sq_eq_re_inner f:=by
    change Real.sqrt (rKernelForm f f).re^2=(rKernelForm f f).re
    exact Real.sq_sqrt (rKernelForm_nonneg f)
  conj_inner_symm:=rKernelForm_symm
  add_left:=rKernelForm_add_left
  smul_left:=rKernelForm_smul_left

abbrev RealKernelHilbert (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  UniformSpace.Completion (RKernelSpan H)

def rKernelVector (x:Ball H):RealKernelHilbert H:=((RKernelSpan.mk (Finsupp.single x 1)):RKernelSpan H)

lemma rKernelVector_inner (x y:Ball H):
    ⟪rKernelVector x,rKernelVector y⟫_ℂ=RK x y:=by
  unfold rKernelVector
  rw [UniformSpace.Completion.inner_coe]
  change rKernelForm _ _=_
  unfold rKernelForm
  dsimp
  rw [Finsupp.sum_single_index,Finsupp.sum_single_index] <;> simp

def rKernelEval (f:RealKernelHilbert H) (x:Ball H):ℂ:=⟪rKernelVector x,f⟫_ℂ

lemma rKernelEval_reproduces (x y:Ball H):rKernelEval (rKernelVector y) x=RK x y:=rKernelVector_inner x y

lemma rKernelVector_dist_sq (x y:Ball H):
    dist (rKernelVector x) (rKernelVector y)^2=dist (kernelVector x) (kernelVector y)^2:=by
  rw [dist_eq_norm,norm_sq_eq_re_inner (𝕜:=ℂ),inner_sub_left,inner_sub_right,
    inner_sub_right,rKernelVector_inner,rKernelVector_inner,rKernelVector_inner,rKernelVector_inner,
    kernelVector_dist_sq]
  simp only [RCLike.re_to_complex,Complex.sub_re,RK,Complex.ofReal_re]
  rw [R_symm y.val x.val]
  ring

lemma rKernelVector_continuous:Continuous (@rKernelVector H _ _):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h: (fun y:Ball H=>dist (rKernelVector y) (rKernelVector x))=
      fun y=>dist (kernelVector y) (kernelVector x):=by
    funext y
    nlinarith [rKernelVector_dist_sq y x,dist_nonneg (x:=rKernelVector y) (y:=rKernelVector x),dist_nonneg (x:=kernelVector y) (y:=kernelVector x)]
  rw [h]
  exact tendsto_iff_dist_tendsto_zero.mp kernelVector_continuous.continuousAt

lemma rKernelEval_continuous (f:RealKernelHilbert H):Continuous (rKernelEval f):=
  rKernelVector_continuous.inner continuous_const

theorem rKernelEval_injective:Function.Injective (@rKernelEval H _ _):=by
  intro f g he
  have hz:∀ x,⟪rKernelVector x,f-g⟫_ℂ=0:=by
    intro x
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (congrFun he x)
  have hh:∀ a:RKernelSpan H,⟪(a:RealKernelHilbert H),f-g⟫_ℂ=0:=by
    intro a
    classical
    have ha:a=∑ x∈a.down.support,a.down x•(RKernelSpan.mk (Finsupp.single x (1:ℂ)):RKernelSpan H):=by
      apply rSpanEquiv.injective
      change a.down=_
      change rSpanLinear a = rSpanLinear (∑ x∈a.down.support,a.down x•(RKernelSpan.mk (Finsupp.single x (1:ℂ)):RKernelSpan H))
      rw [map_sum]
      simp only [map_smul]
      change a.down=∑ x∈a.down.support,a.down x•Finsupp.single x (1:ℂ)
      calc
        _=∑ x∈a.down.support,Finsupp.single x (a.down x):= (Finsupp.sum_single a.down).symm
        _=_:=by simp [Finsupp.smul_single_one]
    have hcv:=congrArg (UniformSpace.Completion.toComplL : RKernelSpan H→L[ℂ] RealKernelHilbert H) ha
    rw [map_sum] at hcv
    change (a:RealKernelHilbert H)=∑ x∈a.down.support,((a.down x•RKernelSpan.mk (Finsupp.single x (1:ℂ)):RKernelSpan H):RealKernelHilbert H) at hcv
    rw [hcv]
    simp only [UniformSpace.Completion.coe_smul,sum_inner,inner_smul_left]
    change ∑ x∈a.down.support,conj (a.down x)*⟪rKernelVector x,f-g⟫_ℂ=0
    simp [hz]
  have heq:∀ a:RealKernelHilbert H,⟪a,f-g⟫_ℂ=0:=by
    intro a
    exact UniformSpace.Completion.induction_on a (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq (f-g)))

end
end R144.Actual
