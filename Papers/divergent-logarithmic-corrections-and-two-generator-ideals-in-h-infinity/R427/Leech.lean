import R427.Gram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The genuine lurking-isometry Schur/Leech implication. The contraction
and its state Hilbert space are constructed; analytic transfer uses the
Banach-algebra inverse on the actual disk. -/
namespace R427
open scoped ComplexInnerProductSpace BigOperators
open Complex Set
noncomputable section

local notation "conj" => starRingEnd ℂ
abbrev HilbertPair (E H : Type*) := WithLp 2 (E × H)
def hpair {E H : Type*} (a : E) (b : H) : HilbertPair E H :=
  (WithLp.equiv 2 (E × H)).symm (a,b)

section State
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def hfst : HilbertPair E H →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E H).toContinuousLinearMap

def hsnd : HilbertPair E H →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ E H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E H).toContinuousLinearMap

def hinr : H →L[ℂ] HilbertPair E H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E H).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ E H)

@[simp] lemma hfst_apply (x : HilbertPair E H) : hfst x=x.1 := rfl
@[simp] lemma hsnd_apply (x : HilbertPair E H) : hsnd x=x.2 := rfl
@[simp] lemma hinr_apply (x : H) : (hinr x : HilbertPair E H)=hpair 0 x := rfl
@[simp] lemma hpair_fst (x : E) (y : H) : (hpair x y).1=x := rfl
@[simp] lemma hpair_snd (x : E) (y : H) : (hpair x y).2=y := rfl

lemma hpair_add (a c : E) (b d : H) : hpair (a+c) (b+d) = hpair a b + hpair c d := rfl
lemma hpair_smul (z : ℂ) (a : E) (b : H) : hpair (z • a) (z • b) = z • hpair a b := rfl

/-- A contractive colligation with input ℂ and actual Hilbert state has
an analytic contractive transfer and exact state relation throughout the disk. -/
theorem colligation_transfer (U : HilbertPair ℂ H →L[ℂ] HilbertPair E H)
    (hU : ‖U‖≤1) :
    ∃ (g : ℂ→E) (h : ℂ→H),
      DifferentiableOn ℂ g unitDisk ∧
      (∀ z ∈ unitDisk, ‖g z‖≤1) ∧
      ∀ z∈unitDisk,U (hpair 1 (z • h z))=hpair (g z) (h z) := by
  let D : H→L[ℂ] H := hsnd.comp (U.comp hinr)
  have hD : ‖D‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖(U (hpair 0 x)).2‖≤1*‖x‖
    calc
      _ ≤ ‖U (hpair 0 x)‖ := WithLp.norm_snd_le E _
      _ ≤ 1*‖hpair (0:ℂ) x‖ := U.le_of_opNorm_le hU _
      _ = _ := by rw [show ‖hpair (0:ℂ) x‖=‖x‖ from WithLp.norm_equiv_symm_snd 2 ℂ H x]
  let b := (U (hpair (1:ℂ) (0:H))).2
  let A : ℂ→(H→L[ℂ] H) := fun z=>1-z • D
  have hAn : ∀ z∈unitDisk,IsUnit (A z) := by
    intro z hz
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hD).trans_lt ((mem_unitDisk_iff _).mp hz)
  let h : ℂ→H := fun z=>(Ring.inverse (A z)) b
  have hfix : ∀ z∈unitDisk, h z = b+z • D (h z) := by
    intro z hz
    have hh := congrArg (fun T : H→L[ℂ] H=>T b) (Ring.mul_inverse_cancel (A z) (hAn z hz))
    change (A z) (h z) = b at hh
    simp only [A,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply] at hh
    exact sub_eq_iff_eq_add.mp hh
  let g : ℂ→E := fun z=>(U (hpair 1 (z • h z))).1
  have he : ∀ z∈unitDisk, (U (hpair 1 (z • h z))).2=h z := by
    intro z hz
    rw [show hpair (1:ℂ) (z • h z)=hpair 1 0 + z • hpair 0 (h z) from by
      rw [← hpair_smul,← hpair_add,smul_zero,add_zero,zero_add]]
    rw [map_add, map_smul,WithLp.add_snd,WithLp.smul_snd]
    exact (hfix z hz).symm
  have heq : ∀ z∈unitDisk,U (hpair 1 (z • h z))=hpair (g z) (h z) := by
    intro z hz
    apply (WithLp.equiv 2 (E×H)).injective
    apply Prod.ext
    · rfl
    · exact he z hz
  refine ⟨g,h,?_,?_,heq⟩
  · intro z hz
    have hA : DifferentiableAt ℂ A z := by unfold A; fun_prop
    have hh : DifferentiableAt ℂ h z := (hA.inverse (hAn z hz)).clm_apply (differentiableAt_const b)
    have hzh : DifferentiableAt ℂ (fun z=>z • h z) z := differentiableAt_id.smul hh
    have hp : DifferentiableAt ℂ (fun z=>hpair (1:ℂ) (z • h z)) z := by
      change DifferentiableAt ℂ (fun z=>(WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).symm ((1:ℂ),z • h z)) z
      exact (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H).symm.toContinuousLinearMap.differentiable.differentiableAt.comp z
        ((differentiableAt_const (1:ℂ)).prod hzh)
    exact ((hfst.comp U).differentiable.differentiableAt.comp z hp).differentiableWithinAt
  · intro z hz
    have hn := U.le_of_opNorm_le hU (hpair (1:ℂ) (z • h z))
    rw [one_mul,heq z hz] at hn
    have hs : ‖hpair (g z) (h z)‖^2≤‖hpair (1:ℂ) (z • h z)‖^2 := by
      nlinarith [norm_nonneg (hpair (g z) (h z)),norm_nonneg (hpair (1:ℂ) (z • h z))]
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,hpair_fst,hpair_snd,hpair_fst,hpair_snd,
      norm_one,norm_smul,mul_pow] at hs
    have hb : ‖z‖^2≤1 := by
      nlinarith [norm_nonneg z, (mem_unitDisk_iff _).mp hz]
    have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖h z‖)
    nlinarith [norm_nonneg (g z)]

end State

section Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact scalar Leech receiver from a positive kernel identity. The final
holomorphic vector is constructed, rather than hypothesized. -/
theorem leech_of_positive_kernel (a : ℂ→E) (τ : ℂ→ℂ)
    (K : unitDisk → unitDisk → ℂ)
    (hHerm : ∀ i j,conj (K j i)=K i j)
    (hPos : ∀ u : unitDisk →₀ ℂ, 0 ≤ (gramForm K u u).re)
    (hId : ∀ i j : unitDisk, ⟪a i.1,a j.1⟫ + (i.1 * conj j.1)*K i j =
      τ i.1 * conj (τ j.1) + K i j) :
    ∃ g : ℂ→E,DifferentiableOn ℂ g unitDisk ∧ (∀ z∈unitDisk,‖g z‖≤1) ∧
      ∀ z∈unitDisk,⟪a z,g z⟫=τ z := by
  obtain ⟨H,nH,iH,cH,v,hv⟩ := exists_gram_realization K hHerm hPos
  letI := nH
  letI := iH
  letI := cH
  let x : unitDisk→HilbertPair E H := fun i=>hpair (a i.1) (conj i.1 • v i)
  let y : unitDisk→HilbertPair ℂ H := fun i=>hpair (conj (τ i.1)) (v i)
  have he : ∀ i j,⟪x i,x j⟫=⟪y i,y j⟫ := by
    intro i j
    simp only [x,y,WithLp.prod_inner_apply,hpair_fst,hpair_snd,inner_smul_left,inner_smul_right,
      starRingEnd_self_apply,RCLike.inner_apply,hv]
    rw [← mul_assoc,mul_comm (conj j.1) i.1,mul_comm (conj (τ j.1)) (τ i.1)]
    exact hId i j
  obtain ⟨V,hV,hxy⟩ := exists_contraction_of_equal_gram x y he
  let U := V.adjoint
  have hU : ‖U‖≤1 := by simpa [U] using hV
  obtain ⟨g,h,hg,hgb,hu⟩ := colligation_transfer U hU
  refine ⟨g,hg,hgb,?_⟩
  intro z hz
  let i : unitDisk := ⟨z,hz⟩
  have hh := V.adjoint_inner_right (x i) (hpair 1 (z • h z))
  change ⟪x i,U (hpair 1 (z • h z))⟫=⟪V (x i),hpair 1 (z • h z)⟫ at hh
  rw [hu z hz,hxy i] at hh
  simp only [x,y,WithLp.prod_inner_apply,hpair_fst,hpair_snd,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,RCLike.inner_apply,one_mul] at hh
  exact add_right_cancel hh

end Kernel
end
end R427
