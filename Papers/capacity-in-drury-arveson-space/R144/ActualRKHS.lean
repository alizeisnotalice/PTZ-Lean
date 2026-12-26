import R144.ActualPositiveKernel

/-! Actual Drury--Arveson Hilbert space built from the positive kernel,
using the Hilbert seminorm on finitely supported coefficient families and
its Hausdorff completion. No RKHS construction or PSD premise is assumed. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev KernelSpan (H : Type*) [NormedAddCommGroup H] := Ball H →₀ ℂ

def kernelForm (f g : KernelSpan H) : ℂ :=
  f.sum (fun x a => g.sum (fun y b => conj a * b * K x.val y.val))

lemma kernelForm_symm (f g : KernelSpan H) : conj (kernelForm g f)=kernelForm f g := by
  unfold kernelForm Finsupp.sum
  simp only [map_sum,map_mul,starRingEnd_self_apply,K_conj_symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

lemma kernelForm_nonneg (f : KernelSpan H) : 0≤(kernelForm f f).re := by
  classical
  have h := K_quadratic_real_nonneg (fun x : {x // x∈f.support} => x.val) (fun x => f x.val)
  unfold kernelForm Finsupp.sum
  have hf : (∑ x ∈ f.support, ∑ y ∈ f.support,conj (f x)*f y*K x.val y.val) =
      ∑ x : {x // x∈f.support},∑ y : {y // y∈f.support},
        conj (f x.val)*f y.val*K x.val.val y.val.val := by
    rw [Finset.sum_subtype f.support (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro x hx
    exact Finset.sum_subtype f.support (fun _=>Iff.rfl) _
  rw [hf]
  exact h

lemma kernelForm_add_left (f g h : KernelSpan H) :
    kernelForm (f+g) h=kernelForm f h+kernelForm g h := by
  unfold kernelForm
  rw [Finsupp.sum_add_index']
  · intro x
    simp
  · intro x a b
    simp only [map_add,add_mul,Finsupp.sum_add]

lemma kernelForm_smul_left (f g : KernelSpan H) (c : ℂ) :
    kernelForm (c • f) g=conj c*kernelForm f g := by
  unfold kernelForm
  rw [Finsupp.sum_smul_index (fun _=>by simp)]
  simp only [map_mul,←mul_assoc]
  unfold Finsupp.sum
  simp_rw [Finset.mul_sum,mul_assoc]

instance kernelSpan_core : PreInnerProductSpace.Core ℂ (KernelSpan H) where
  inner := kernelForm
  conj_inner_symm := kernelForm_symm
  re_inner_nonneg := kernelForm_nonneg
  add_left := kernelForm_add_left
  smul_left := kernelForm_smul_left

instance kernelSpan_seminorm : SeminormedAddCommGroup (KernelSpan H) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (KernelSpan H) _ _ _ kernelSpan_core

instance kernelSpan_normedSpace : NormedSpace ℂ (KernelSpan H) :=
  @InnerProductSpace.Core.toSeminormedSpace ℂ (KernelSpan H) _ _ _ kernelSpan_core

instance kernelSpan_innerProductSpace : InnerProductSpace ℂ (KernelSpan H) where
  inner := kernelForm
  norm_sq_eq_re_inner f := by
    change Real.sqrt (kernelForm f f).re ^ 2 = (kernelForm f f).re
    exact Real.sq_sqrt (kernelForm_nonneg f)
  conj_inner_symm := kernelForm_symm
  add_left := kernelForm_add_left
  smul_left := kernelForm_smul_left

abbrev DruryHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  UniformSpace.Completion (KernelSpan H)

def kernelVector (x : Ball H) : DruryHilbert H := (Finsupp.single x 1 : KernelSpan H)

lemma kernelVector_inner (x y : Ball H) :
    ⟪kernelVector x,kernelVector y⟫_ℂ = K x.val y.val := by
  unfold kernelVector
  rw [UniformSpace.Completion.inner_coe]
  change kernelForm (Finsupp.single x 1) (Finsupp.single y 1) = _
  unfold kernelForm
  rw [Finsupp.sum_single_index,Finsupp.sum_single_index]
  · simp
  · simp
  · simp

def druryEval (f : DruryHilbert H) (x : Ball H) : ℂ :=
  ⟪kernelVector x,f⟫_ℂ

lemma druryEval_kernelVector (x y : Ball H) :
    druryEval (kernelVector y) x=K x.val y.val := kernelVector_inner x y

lemma kernelVector_norm_sq (x : Ball H) :
    ‖kernelVector x‖^2=(1-‖x.val‖^2)⁻¹ := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),kernelVector_inner]
  change R x.val x.val=_
  exact R_self x.val

lemma continuous_K {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Continuous (fun p : Ball H × Ball H => K p.1.val p.2.val) := by
  unfold K
  apply Continuous.inv₀
  · fun_prop
  · intro p
    exact one_sub_inner_ne_zero p.1.property p.2.property

lemma kernelVector_dist_sq (x y : Ball H) :
    dist (kernelVector x) (kernelVector y)^2 =
      R x.val x.val + R y.val y.val - 2*R x.val y.val := by
  rw [dist_eq_norm,norm_sq_eq_re_inner (𝕜:=ℂ),inner_sub_left,inner_sub_right,
    inner_sub_right,kernelVector_inner,kernelVector_inner,kernelVector_inner,kernelVector_inner]
  simp only [RCLike.re_to_complex,Complex.sub_re]
  change R x.val x.val-R x.val y.val-(R y.val x.val-R y.val y.val)=_
  rw [R_symm y.val x.val]
  ring

lemma kernelVector_continuous : Continuous (@kernelVector H _ _) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he : (fun y : Ball H => dist (kernelVector y) (kernelVector x)) =
      fun y => Real.sqrt (R y.val y.val+R x.val x.val-2*R y.val x.val) := by
    funext y
    rw [←kernelVector_dist_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg dist_nonneg]
  rw [he]
  have hcont : Continuous fun p : Ball H × Ball H => R p.1.val p.2.val :=
    Complex.continuous_re.comp continuous_K
  have hc : Continuous fun y : Ball H => Real.sqrt (R y.val y.val+R x.val x.val-2*R y.val x.val) := by
    apply Real.continuous_sqrt.comp
    exact ((hcont.comp (continuous_id.prodMk continuous_id)).add continuous_const).sub
      (continuous_const.mul (hcont.comp (continuous_id.prodMk continuous_const)))
  have h0 : Real.sqrt (R x.val x.val+R x.val x.val-2*R x.val x.val)=0 := by ring_nf; norm_num
  have hh := hc.continuousAt (x:=x)
  simpa only [ContinuousAt,h0] using hh

lemma druryEval_continuous (f : DruryHilbert H) : Continuous (druryEval f) :=
  kernelVector_continuous.inner continuous_const

lemma druryEval_reproduces_kernel (x y : Ball H) : druryEval (kernelVector y) x = K x.val y.val :=
  kernelVector_inner x y

/-- Evaluation is faithful: a vector zero at every ball point is zero.
The finite supported kernel vectors form a dense linear span by construction. -/
theorem druryEval_injective : Function.Injective (@druryEval H _ _) := by
  intro f g he
  have hz : ∀ x,⟪kernelVector x,f-g⟫_ℂ=0 := by
    intro x
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (congrFun he x)
  have hh : ∀ a : KernelSpan H,⟪(a:DruryHilbert H),f-g⟫_ℂ=0 := by
    intro a
    classical
    have ha : a = ∑ x ∈ a.support,a x • Finsupp.single x (1:ℂ) := by
      calc
        a = ∑ x ∈ a.support,Finsupp.single x (a x) := (Finsupp.sum_single a).symm
        _ = _ := by simp [Finsupp.smul_single_one]
    have hcv := congrArg (UniformSpace.Completion.toComplL : KernelSpan H →L[ℂ] DruryHilbert H) ha
    rw [map_sum] at hcv
    change (a:DruryHilbert H)=∑ x ∈ a.support,((a x • Finsupp.single x (1:ℂ):KernelSpan H):DruryHilbert H) at hcv
    rw [hcv]
    simp only [UniformSpace.Completion.coe_smul,sum_inner,inner_smul_left]
    change ∑ x ∈ a.support,conj (a x)*⟪kernelVector x,f-g⟫_ℂ=0
    simp [hz]
  have heq : ∀ a : DruryHilbert H, ⟪a,f-g⟫_ℂ=0 := by
    intro a
    exact UniformSpace.Completion.induction_on a (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (heq (f-g)))

lemma kernelVector_injective : Function.Injective (@kernelVector H _ _) := by
  intro x y h
  apply Subtype.ext
  have hi : ∀ z : Ball H, ⟪z.val,x.val⟫_ℂ=⟪z.val,y.val⟫_ℂ := by
    intro z
    have he := congrArg (druryEval · z) h
    change druryEval (kernelVector x) z=druryEval (kernelVector y) z at he
    rw [druryEval_kernelVector,druryEval_kernelVector] at he
    unfold K at he
    exact sub_right_inj.mp (inv_injective he)
  let u := x.val-y.val
  let r : ℝ := (1+‖u‖)⁻¹
  have hr : 0<r := by positivity
  have hz : r • u ∈ openUnitBall H := by
    change ‖r • u‖<1
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    unfold r
    rw [inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  let z : Ball H := ⟨r • u,hz⟩
  have he : ⟪z.val,u⟫_ℂ=0 := by
    rw [show u=x.val-y.val from rfl,inner_sub_right,hi z,sub_self]
  change ⟪r • u,u⟫_ℂ=0 at he
  rw [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal] at he
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hr.ne')))

end
end R144.Actual
