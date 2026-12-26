import R427.RadialProfileActual

/-! Operator-valued Schur–Leech transfer, general Hilbert input and output,
with a genuinely operator-norm analytic factor. -/
namespace R427
open scoped ComplexInnerProductSpace BigOperators
open Complex Set
noncomputable section
set_option maxHeartbeats 1500000
local notation "conj" => starRingEnd ℂ

section Transfer
variable {U E H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def hinl : U→L[ℂ] HilbertPair U H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ U H).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ U H)

@[simp] lemma hinl_apply (x : U) : (hinl x : HilbertPair U H)=hpair x 0 := rfl

theorem operator_colligation_transfer (T : HilbertPair U H →L[ℂ] HilbertPair E H)
    (hT : ‖T‖≤1) :
    ∃ (g : ℂ→(U→L[ℂ] E)) (h : ℂ→(U→L[ℂ] H)),
      DifferentiableOn ℂ g unitDisk ∧
      (∀ z∈unitDisk,‖g z‖≤1) ∧
      ∀ z∈unitDisk,∀ v : U,T (hpair v (z • h z v))=hpair (g z v) (h z v) := by
  let D : H→L[ℂ] H := hsnd.comp (T.comp hinr)
  let B : U→L[ℂ] H := hsnd.comp (T.comp hinl)
  have hD : ‖D‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖(T (hpair 0 x)).2‖≤1*‖x‖
    calc
      _ ≤ ‖T (hpair 0 x)‖ := WithLp.norm_snd_le E _
      _ ≤ 1*‖hpair (0:U) x‖ := T.le_of_opNorm_le hT _
      _ = _ := by rw [show ‖hpair (0:U) x‖=‖x‖ from WithLp.norm_equiv_symm_snd 2 U H x]
  let A : ℂ→(H→L[ℂ] H) := fun z=>1-z • D
  have hAn : ∀ z∈unitDisk,IsUnit (A z) := by
    intro z hz
    apply isUnit_one_sub_of_norm_lt_one
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hD).trans_lt ((mem_unitDisk_iff _).mp hz)
  let h : ℂ→(U→L[ℂ] H) := fun z=>(Ring.inverse (A z)).comp B
  have hfix : ∀ z∈unitDisk,∀ v, h z v = B v+z • D (h z v) := by
    intro z hz v
    have hh := congrArg (fun L : H→L[ℂ] H=>L (B v)) (Ring.mul_inverse_cancel (A z) (hAn z hz))
    change (A z) (h z v) = B v at hh
    simp only [A,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply] at hh
    exact sub_eq_iff_eq_add.mp hh
  let L : ℂ→(U→L[ℂ] HilbertPair U H) := fun z=>hinl+z • (hinr.comp (h z))
  have hLapp : ∀ z v, L z v=hpair v (z • h z v) := by
    intro z v
    change hpair v 0 + z • hpair (0:U) (h z v) = _
    rw [← hpair_smul,← hpair_add,smul_zero,add_zero,zero_add]
  let g : ℂ→(U→L[ℂ] E) := fun z=>hfst.comp (T.comp (L z))
  have he : ∀ z∈unitDisk,∀ v, (T (hpair v (z • h z v))).2=h z v := by
    intro z hz v
    rw [show hpair v (z • h z v)=hpair v 0 + z • hpair (0:U) (h z v) from by
      rw [← hpair_smul,← hpair_add,smul_zero,add_zero,zero_add]]
    rw [map_add,map_smul,WithLp.add_snd,WithLp.smul_snd]
    exact (hfix z hz v).symm
  have heq : ∀ z∈unitDisk,∀ v,T (hpair v (z • h z v))=hpair (g z v) (h z v) := by
    intro z hz v
    apply (WithLp.equiv 2 (E×H)).injective
    apply Prod.ext
    · change (T (hpair v (z • h z v))).1=g z v
      change _=(T (L z v)).1
      rw [hLapp]
    · exact he z hz v
  refine ⟨g,h,?_,?_,heq⟩
  · intro z hz
    have hA : DifferentiableAt ℂ A z := by unfold A; fun_prop
    have hh : DifferentiableAt ℂ h z := (hA.inverse (hAn z hz)).clm_comp (differentiableAt_const B)
    have hL : DifferentiableAt ℂ L z := by
      unfold L
      have hl : DifferentiableAt ℂ (fun _ : ℂ=>(hinl : U→L[ℂ] HilbertPair U H)) z :=
        differentiableAt_const (𝕜:=ℂ) (E:=ℂ) (F:=U→L[ℂ] HilbertPair U H) (x:=z) hinl
      have hr : DifferentiableAt ℂ (fun _ : ℂ=>(hinr : H→L[ℂ] HilbertPair U H)) z :=
        differentiableAt_const (𝕜:=ℂ) (E:=ℂ) (F:=H→L[ℂ] HilbertPair U H) (x:=z) hinr
      have hp : DifferentiableAt ℂ (fun x : ℂ=>(hinr : H→L[ℂ] HilbertPair U H).comp (h x)) z :=
        hr.clm_comp hh
      have hz' : DifferentiableAt ℂ (fun x : ℂ=>x • (hinr : H→L[ℂ] HilbertPair U H).comp (h x)) z :=
        DifferentiableAt.smul (𝕜:=ℂ) (E:=ℂ) (F:=U→L[ℂ] HilbertPair U H) (𝕜':=ℂ)
          (differentiableAt_id (𝕜:=ℂ) (E:=ℂ) (x:=z)) hp
      exact DifferentiableAt.add (𝕜:=ℂ) (E:=ℂ) (F:=U→L[ℂ] HilbertPair U H) hl hz' 
    have hcomp : DifferentiableAt ℂ (fun z=>T.comp (L z)) z :=
      (differentiableAt_const (𝕜:=ℂ) (E:=ℂ) (F:=HilbertPair U H→L[ℂ] HilbertPair E H) (x:=z) T).clm_comp hL
    have hfinal : DifferentiableAt ℂ (fun z=>(hfst : HilbertPair E H →L[ℂ] E).comp (T.comp (L z))) z :=
      (differentiableAt_const (𝕜:=ℂ) (E:=ℂ) (F:=HilbertPair E H→L[ℂ] E) (x:=z) hfst).clm_comp hcomp
    exact hfinal.differentiableWithinAt
  · intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have hn := T.le_of_opNorm_le hT (hpair v (z • h z v))
    rw [one_mul,heq z hz v] at hn
    have hs : ‖hpair (g z v) (h z v)‖^2≤‖hpair v (z • h z v)‖^2 := by
      nlinarith [norm_nonneg (hpair (g z v) (h z v)),norm_nonneg (hpair v (z • h z v))]
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,hpair_fst,hpair_snd,hpair_fst,hpair_snd,
      norm_smul,mul_pow] at hs
    have hb : ‖z‖^2≤1 := by nlinarith [norm_nonneg z,(mem_unitDisk_iff _).mp hz]
    have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖h z v‖)
    rw [one_mul]
    nlinarith [norm_nonneg (g z v),norm_nonneg v]
end Transfer

section OperatorLeech
variable {U E W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- All-output Gram-positive operator Leech theorem. Kernel positivity is an
ordinary finite-support Hermitian Gram condition, and we construct the actual
operator-norm analytic factor. -/
theorem operator_leech_of_positive_kernel (F : ℂ→(E→L[ℂ] W)) (τ : ℂ→(U→L[ℂ] W))
    (K : (unitDisk×W)→(unitDisk×W)→ℂ)
    (hHerm : ∀ i j,conj (K j i)=K i j)
    (hPos : ∀ c : (unitDisk×W)→₀ ℂ,0≤(gramForm K c c).re)
    (hId : ∀ i j : unitDisk×W,
      ⟪(F i.1.1).adjoint i.2,(F j.1.1).adjoint j.2⟫ + diskCross i.1 j.1*K i j =
      ⟪(τ i.1.1).adjoint i.2,(τ j.1.1).adjoint j.2⟫ + K i j) :
    ∃ G : ℂ→(U→L[ℂ] E),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤1) ∧ ∀ z∈unitDisk,(F z).comp (G z)=τ z := by
  obtain ⟨H,nH,iH,cH,v,hv⟩ := exists_gram_realization K hHerm hPos
  letI := nH
  letI := iH
  letI := cH
  let x : unitDisk×W→HilbertPair E H := fun i=>hpair ((F i.1.1).adjoint i.2) (conj i.1.1 • v i)
  let y : unitDisk×W→HilbertPair U H := fun i=>hpair ((τ i.1.1).adjoint i.2) (v i)
  have he : ∀ i j,⟪x i,x j⟫=⟪y i,y j⟫ := by
    intro i j
    simp only [x,y,WithLp.prod_inner_apply,hpair_fst,hpair_snd,inner_smul_left,inner_smul_right,
      starRingEnd_self_apply,hv]
    rw [← mul_assoc,mul_comm (conj j.1.1) i.1.1]
    exact hId i j
  obtain ⟨V,hV,hxy⟩ := exists_contraction_of_equal_gram x y he
  let T := V.adjoint
  have hT : ‖T‖≤1 := by simpa [T] using hV
  obtain ⟨g,h,hg,hgb,hu⟩ := operator_colligation_transfer T hT
  refine ⟨g,hg,hgb,?_⟩
  intro z hz
  ext a
  apply ext_inner_left ℂ
  intro b
  let i : unitDisk×W := (⟨z,hz⟩,b)
  have hh := V.adjoint_inner_right (x i) (hpair a (z • h z a))
  change ⟪x i,T (hpair a (z • h z a))⟫=⟪V (x i),hpair a (z • h z a)⟫ at hh
  rw [hu z hz a,hxy i] at hh
  simp only [x,y,WithLp.prod_inner_apply,hpair_fst,hpair_snd,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,ContinuousLinearMap.adjoint_inner_left] at hh
  exact add_right_cancel hh
end OperatorLeech
end
end R427
