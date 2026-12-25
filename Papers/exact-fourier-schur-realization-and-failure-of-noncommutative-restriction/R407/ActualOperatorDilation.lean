import R407.ActualHermitianCompression
import Mathlib.Analysis.InnerProductSpace.ProdL2
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev HilbertPair (H:Type*) := WithLp 2 (H×H)

def hilbertPairBlock (A B:HOp H) : HOp (HilbertPair H) :=
  let e:=WithLp.prodContinuousLinearEquiv (p:=2) (𝕜:=ℂ) (α:=H) (β:=H)
  e.symm.toContinuousLinearMap.comp
    (((A.comp (ContinuousLinearMap.fst ℂ H H)).prod (B.comp (ContinuousLinearMap.snd ℂ H H))).comp e.toContinuousLinearMap)

@[simp] lemma hilbertPairBlock_fst (A B:HOp H) (v:HilbertPair H):
    (hilbertPairBlock A B v).fst=A v.fst:=rfl
@[simp] lemma hilbertPairBlock_snd (A B:HOp H) (v:HilbertPair H):
    (hilbertPairBlock A B v).snd=B v.snd:=rfl

lemma hilbertPair_ext {a b:HilbertPair H} (h1:a.fst=b.fst)(h2:a.snd=b.snd):a=b:=Prod.ext h1 h2

def hilbertPairHom : (HOp H×HOp H)→⋆ₐ[ℂ]HOp (HilbertPair H) where
  toFun A:=hilbertPairBlock A.1 A.2
  map_one':=by ext v; apply hilbertPair_ext <;> simp
  map_zero':=by ext v; apply hilbertPair_ext <;> simp
  map_add':=by intro A B; ext v;apply hilbertPair_ext <;> simp
  map_mul':=by intro A B; ext v;apply hilbertPair_ext <;> simp
  commutes':=by intro r;ext v;apply hilbertPair_ext <;> simp [Algebra.algebraMap_eq_smul_one]
  map_star':=by
    intro A
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro w
    change ⟪w,hilbertPairBlock (star A.1) (star A.2) v⟫_ℂ=⟪w,star (hilbertPairBlock A.1 A.2) v⟫_ℂ
    rw [show ⟪w,star (hilbertPairBlock A.1 A.2) v⟫_ℂ=⟪hilbertPairBlock A.1 A.2 w,v⟫_ℂ from
      ContinuousLinearMap.adjoint_inner_right _ _ _]
    simp only [WithLp.prod_inner_apply,hilbertPairBlock_fst,hilbertPairBlock_snd]
    rw [show ⟪w.fst,star A.1 v.fst⟫_ℂ=⟪A.1 w.fst,v.fst⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _,
      show ⟪w.snd,star A.2 v.snd⟫_ℂ=⟪A.2 w.snd,v.snd⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]

lemma hilbertPairBlock_norm (A B:HOp H):‖hilbertPairBlock A B‖≤ max ‖A‖ ‖B‖ := by
  let r:=max ‖A‖ ‖B‖
  have hr:0≤r:=(norm_nonneg A).trans (le_max_left _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro v
  have hA:‖A v.fst‖≤r*‖v.fst‖:=(A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hB:‖B v.snd‖≤r*‖v.snd‖:=(B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hs:‖hilbertPairBlock A B v‖^2≤(r*‖v‖)^2:=by
    rw [WithLp.prod_norm_sq_eq_of_L2,hilbertPairBlock_fst,hilbertPairBlock_snd,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add]
    nlinarith [sq_le_sq' (by linarith [mul_nonneg hr (norm_nonneg v.fst),norm_nonneg (A v.fst)]) hA,
      sq_le_sq' (by linarith [mul_nonneg hr (norm_nonneg v.snd),norm_nonneg (B v.snd)]) hB]
  exact le_of_sq_le_sq hs (mul_nonneg hr (norm_nonneg v))

lemma hilbertPairBlock_cfc (A B:HOp H)(hA:IsSelfAdjoint A)(hB:IsSelfAdjoint B)
    (f:ℝ→ℝ)(hf:Continuous f):
    cfc f (hilbertPairBlock A B)=hilbertPairBlock (cfc f A) (cfc f B) := by
  let φ:=(hilbertPairHom (H:=H))
  have hφ:Continuous φ:=by
    let L:=φ.toAlgHom.toLinearMap
    apply (L.mkContinuous 1 ?_).continuous
    intro x
    change ‖hilbertPairBlock x.1 x.2‖≤1*‖x‖
    simpa only [one_mul,Prod.norm_def] using hilbertPairBlock_norm x.1 x.2
  have hAB:IsSelfAdjoint (A,B):=Prod.ext hA.star_eq hB.star_eq
  have he:=φ.map_cfc f (A,B) hf.continuousOn hφ hAB (hAB.map φ)
  rw [cfc_map_prod (S:=ℂ) f A B hf.continuousOn hAB hA hB] at he
  exact he.symm

/-- Actual offdiagonal selfadjoint Hilbert operator, not a formal matrix on
a finite surrogate. -/
def operatorDilation (T:HOp H):HOp (HilbertPair H) :=
  let e:=WithLp.prodContinuousLinearEquiv (p:=2) (𝕜:=ℂ) (α:=H) (β:=H)
  e.symm.toContinuousLinearMap.comp
    (((T.comp (ContinuousLinearMap.snd ℂ H H)).prod ((star T).comp (ContinuousLinearMap.fst ℂ H H))).comp e.toContinuousLinearMap)

@[simp] lemma operatorDilation_fst (T:HOp H) (v:HilbertPair H):
    (operatorDilation T v).fst=T v.snd:=rfl
@[simp] lemma operatorDilation_snd (T:HOp H) (v:HilbertPair H):
    (operatorDilation T v).snd=star T v.fst:=rfl

lemma operatorDilation_self (T:HOp H):IsSelfAdjoint (operatorDilation T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change ⟪w,star (operatorDilation T) v⟫_ℂ=⟪w,operatorDilation T v⟫_ℂ
  rw [show ⟪w,star (operatorDilation T) v⟫_ℂ=⟪operatorDilation T w,v⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  simp only [WithLp.prod_inner_apply,operatorDilation_fst,operatorDilation_snd]
  rw [show ⟪star T w.fst,v.snd⟫_ℂ=⟪w.fst,T v.snd⟫_ℂ from ContinuousLinearMap.adjoint_inner_left _ _ _,
    ←show ⟪w.snd,star T v.fst⟫_ℂ=⟪T w.snd,v.fst⟫_ℂ from ContinuousLinearMap.adjoint_inner_right _ _ _]
  ring

lemma operatorDilation_square (T:HOp H):
    operatorDilation T*operatorDilation T=hilbertPairBlock (T*star T) (star T*T) := by
  ext v
  apply hilbertPair_ext <;> simp

/-- Actual continuous functional calculus of the doubled selfadjoint
operator separates into the powers of TT* and T*T. -/
theorem operatorDilation_abs_power (T:HOp H){p:ℝ}(hp:0<p):
    cfc (fun t:ℝ=>|t|^p) (operatorDilation T)=
      hilbertPairBlock (cfc (fun t:ℝ=>t^(p/2)) (T*star T))
        (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let g:ℝ→ℝ:=fun t=>t^(p/2)
  let W:=operatorDilation T
  have hW:=operatorDilation_self T
  have hg:Continuous g:=Real.continuous_rpow_const (by positivity)
  have h1:cfc (fun t:ℝ=>|t|^p) W=cfc (fun t:ℝ=>g (t^2)) W:=by
    apply cfc_congr
    intro t ht
    change |t|^p=(t^2)^(p/2)
    rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg t)]
    congr 1
    norm_num <;> ring
  rw [h1,cfc_comp' g (fun t:ℝ=>t^2) W hg.continuousOn (by fun_prop) hW,cfc_pow_id W 2 hW]
  change cfc g ((operatorDilation T)^2)=_
  rw [pow_two,operatorDilation_square,hilbertPairBlock_cfc _ _ (IsSelfAdjoint.mul_star_self T) (IsSelfAdjoint.star_mul_self T) _ hg]

end
end R407
