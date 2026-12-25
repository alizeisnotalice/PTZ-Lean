import R407.ActualHermitianNorm
import R407.ActualSimpleSchur
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 350000
variable {I:Type*} [Fintype I]
local instance : DecidableEq (I⊕I) := Classical.decEq _
local instance matrixCStarAll {J:Type*} [Fintype J] : CStarAlgebra (Matrix J J ℂ) where

lemma matrix_trace_cfc (B:Matrix I I ℂ) (hB:B.IsHermitian) (f:ℝ→ℝ) :
    Matrix.trace (cfc f B)=∑i:I,(f (hB.eigenvalues i):ℂ) := by
  rw [hB.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  let U:Matrix I I ℂ:=hB.eigenvectorUnitary
  have hU:star U*U=1:=unitary.star_mul_self_of_mem (SetLike.coe_mem hB.eigenvectorUnitary)
  change Matrix.trace (U*Matrix.diagonal (fun i=>(f (hB.eigenvalues i):ℂ))*star U)=_
  rw [Matrix.trace_mul_comm,←mul_assoc,hU,one_mul,Matrix.trace_diagonal]

/-- Arbitrary finite-dimensional spectral functions intertwine across an
actual matrix intertwiner, proved by common-spectrum Stone-Weierstrass. -/
theorem matrix_cfc_intertwine (A B C:Matrix I I ℂ)
    (hB:B.IsHermitian) (hC:C.IsHermitian) (hABC:A*B=C*A) (g:ℝ→ℝ) :
    A*cfc g B=cfc g C*A := by
  let S:=spectrum ℝ B∪spectrum ℝ C
  have hS:S.Finite:=(Matrix.finite_real_spectrum (A:=B)).union (Matrix.finite_real_spectrum (A:=C))
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp hS.isCompact
  let hBS:spectrum ℝ B⊆S:=subset_union_left
  let hCS:spectrum ℝ C⊆S:=subset_union_right
  let φ:=cfcHomSuperset (show IsSelfAdjoint B from hB) hBS
  let ψ:=cfcHomSuperset (show IsSelfAdjoint C from hC) hCS
  let P:C(S,ℝ)→Prop:=fun f=>A*φ f=ψ f*A
  have hClosed:IsClosed {f:C(S,ℝ)|P f}:=by
    change IsClosed {f:C(S,ℝ)|A*φ f=ψ f*A}
    exact isClosed_eq (continuous_const.mul (cfcHomSuperset_continuous _ hBS))
      ((cfcHomSuperset_continuous _ hCS).mul continuous_const)
  have hAll(f:C(S,ℝ)):P f := by
    refine ContinuousMap.induction_on_of_compact (p:=P) ?_ ?_ ?_ ?_ ?_ ?_ f
    · intro r
      have he:ContinuousMap.const S r=algebraMap ℝ C(S,ℝ) r:=rfl
      change A*φ (ContinuousMap.const S r)=ψ (ContinuousMap.const S r)*A
      rw [he,AlgHomClass.commutes,AlgHomClass.commutes]
      exact (Algebra.commutes r A).symm
    · change A*φ ((ContinuousMap.id ℝ).restrict S)=ψ ((ContinuousMap.id ℝ).restrict S)*A
      rw [show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      exact hABC
    · change A*φ (star ((ContinuousMap.id ℝ).restrict S))=ψ (star ((ContinuousMap.id ℝ).restrict S))*A
      rw [map_star,map_star,show φ ((ContinuousMap.id ℝ).restrict S)=B from cfcHomSuperset_id _ hBS,
        show ψ ((ContinuousMap.id ℝ).restrict S)=C from cfcHomSuperset_id _ hCS]
      rw [show star B=B from hB,show star C=C from hC]
      exact hABC
    · intro f h hf hh
      change A*φ (f+h)=ψ (f+h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_add,map_add,mul_add,add_mul,hf,hh]
    · intro f h hf hh
      change A*φ (f*h)=ψ (f*h)*A
      change A*φ f=ψ f*A at hf
      change A*φ h=ψ h*A at hh
      rw [map_mul,map_mul,←mul_assoc,hf,mul_assoc,hh,←mul_assoc]
    · intro f hf
      exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  let G:C(S,ℝ):=⟨_,(hS.continuousOn g).restrict⟩
  have hφ:φ G=cfc g B:=by rw [cfc_apply g B _ (hS.continuousOn g |>.mono hBS)];rfl
  have hψ:ψ G=cfc g C:=by rw [cfc_apply g C _ (hS.continuousOn g |>.mono hCS)];rfl
  have hh:=hAll G
  change A*φ G=ψ G*A at hh
  rwa [hφ,hψ] at hh

/-- Trace equality of arbitrary zero-preserving functions of A* A and AA*.
Uses exact finite real spectra and intertwiners, not a claimed SVD theorem. -/
theorem matrix_trace_cfc_squares (A:Matrix I I ℂ) (f:ℝ→ℝ) (hf:f 0=0) :
    Matrix.trace (cfc f (star A*A))=Matrix.trace (cfc f (A*star A)) := by
  let B:=star A*A
  let C:=A*star A
  let hB:Matrix.IsHermitian B:=IsSelfAdjoint.star_mul_self A
  let hC:Matrix.IsHermitian C:=IsSelfAdjoint.mul_star_self A
  let g:ℝ→ℝ:=fun t=>f t/t
  have hABC:A*B=C*A:=by simp [B,C,mul_assoc]
  have hInt:=matrix_cfc_intertwine A B C hB hC hABC g
  have heq (t:ℝ):f t=t*g t := by
    unfold g
    by_cases h:t=0
    · simp [h,hf]
    · field_simp
  have hb:cfc f B=B*cfc g B := by
    calc
      _=cfc (fun x=>x*g x) B:=by apply cfc_congr;exact fun t _=>heq t
      _=cfc (fun x:ℝ=>x) B*cfc g B:=by
        exact cfc_mul (fun x:ℝ=>x) g B continuous_id.continuousOn ((Matrix.finite_real_spectrum (A:=B)).continuousOn g)
      _=_:=by rw [cfc_id' ℝ B (show IsSelfAdjoint B from hB)]
  have hc:cfc f C=C*cfc g C := by
    calc
      _=cfc (fun x=>x*g x) C:=by apply cfc_congr;exact fun t _=>heq t
      _=cfc (fun x:ℝ=>x) C*cfc g C:=by
        exact cfc_mul (fun x:ℝ=>x) g C continuous_id.continuousOn ((Matrix.finite_real_spectrum (A:=C)).continuousOn g)
      _=_:=by rw [cfc_id' ℝ C (show IsSelfAdjoint C from hC)]
  change Matrix.trace (cfc f B)=Matrix.trace (cfc f C)
  rw [hb,hc]
  calc
    _=Matrix.trace (star A*(A*cfc g B)):=by simp only [B,mul_assoc]
    _=Matrix.trace (star A*(cfc g C*A)):=by rw [hInt]
    _=Matrix.trace ((star A*cfc g C)*A):=by rw [mul_assoc]
    _=Matrix.trace (A*(star A*cfc g C)):=Matrix.trace_mul_comm _ _
    _=Matrix.trace (C*cfc g C):=by simp only [C,mul_assoc]

def pairBlockHom : (Matrix I I ℂ×Matrix I I ℂ)→⋆ₐ[ℂ] Matrix (I⊕I) (I⊕I) ℂ where
  toFun A:=Matrix.fromBlocks A.1 0 0 A.2
  map_one':=by ext i j;rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.fromBlocks,Matrix.one_apply]
  map_mul':=by intro A B;rw [Matrix.fromBlocks_multiply];simp
  map_zero':=Matrix.fromBlocks_zero
  map_add':=by intro A B;rw [Matrix.fromBlocks_add];simp
  commutes':=by intro r;ext i j;rcases i with i|i <;> rcases j with j|j <;> simp [Algebra.algebraMap_eq_smul_one,Matrix.fromBlocks,Matrix.one_apply]
  map_star':=by intro A;rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose];simp [Matrix.star_eq_conjTranspose]

lemma pairBlock_cfc (B C:Matrix I I ℂ) (hB:IsSelfAdjoint B) (hC:IsSelfAdjoint C)
    (f:ℝ→ℝ) (hf:Continuous f) :
    cfc f (Matrix.fromBlocks B 0 0 C)=Matrix.fromBlocks (cfc f B) 0 0 (cfc f C) := by
  let φ:=(pairBlockHom (I:=I))
  let L:(Matrix I I ℂ×Matrix I I ℂ)→ₗ[ℂ]Matrix (I⊕I) (I⊕I) ℂ:=φ.toAlgHom.toLinearMap
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hBC:IsSelfAdjoint (B,C):=Prod.ext hB.star_eq hC.star_eq
  have hφBC:=hBC.map φ
  have he:=φ.map_cfc f (B,C) hf.continuousOn hφ hBC hφBC
  rw [cfc_map_prod (S:=ℂ) f B C hf.continuousOn hBC hB hC] at he
  change Matrix.fromBlocks (cfc f B) 0 0 (cfc f C)=cfc f (Matrix.fromBlocks B 0 0 C) at he
  exact he.symm

lemma trace_pairBlock (B C:Matrix I I ℂ) :
    Matrix.trace (Matrix.fromBlocks B 0 0 C)=Matrix.trace B+Matrix.trace C := by
  unfold Matrix.trace
  rw [Fintype.sum_sum_type]
  simp [Matrix.fromBlocks]

def hermitianDilation (A:Matrix I I ℂ) : Matrix (I⊕I) (I⊕I) ℂ :=
  Matrix.fromBlocks 0 A (star A) 0

lemma hermitianDilation_self (A:Matrix I I ℂ) : (hermitianDilation A).IsHermitian := by
  unfold hermitianDilation
  change star (Matrix.fromBlocks 0 A (star A) 0)=_
  rw [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
  simp [←Matrix.star_eq_conjTranspose]

lemma hermitianDilation_add (A B:Matrix I I ℂ) :
    hermitianDilation (A+B)=hermitianDilation A+hermitianDilation B := by
  unfold hermitianDilation
  rw [Matrix.fromBlocks_add,star_add]
  simp

lemma hermitianDilation_square (A:Matrix I I ℂ) :
    (hermitianDilation A)^2=Matrix.fromBlocks (A*star A) 0 0 (star A*A) := by
  rw [pow_two]
  unfold hermitianDilation
  rw [Matrix.fromBlocks_multiply]
  simp

/-- Hermitian dilation converts the true finite Schatten p norm to a
Hermitian eigenvalue l^p norm with exact factor 2^(1/p). -/
theorem hermitianDilation_norm (A:Matrix I I ℂ) {p:ℝ}(hp:0<p):
    hermitianPNorm p (hermitianDilation A) (hermitianDilation_self A)=
      (2:ℝ)^(1/p)*finiteSchatten p A := by
  let H:=hermitianDilation A
  let hH:=hermitianDilation_self A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have heq(t:ℝ):f (t^2)=|t|^p:=by
    change (t^2)^(p/2)=|t|^p
    have ht:t^2=|t|^2:=(sq_abs t).symm
    rw [ht,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    norm_num
    ring
  have hfc:cfc (fun t:ℝ=>|t|^p) H=cfc f (H^2) := by
    simp_rw [←heq]
    exact cfc_comp_pow f 2 H hf.continuousOn hH
  rw [show H^2=Matrix.fromBlocks (A*star A) 0 0 (star A*A) from hermitianDilation_square A] at hfc
  rw [pairBlock_cfc (A*star A) (star A*A) (IsSelfAdjoint.mul_star_self A) (IsSelfAdjoint.star_mul_self A) f hf] at hfc
  have ht:=congrArg Matrix.trace hfc
  rw [trace_pairBlock,matrix_trace_cfc_squares A f hf0 |>.symm] at ht
  have hleft:=matrix_trace_cfc (I:=I⊕I) H hH (fun t:ℝ=>|t|^p)
  have hright:=matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1 f
  have ht':(∑i:I⊕I,((|hH.eigenvalues i|^p:ℝ):ℂ))=
      (∑i:I,(f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i):ℂ)) +
      (∑i:I,(f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i):ℂ)) := by
    exact hleft.symm.trans (ht.trans (congrArg₂ (·+·) hright hright))
  have hh:=congrArg Complex.re ht'
  simp only [Complex.re_sum,Complex.add_re,Complex.ofReal_re] at hh
  change (∑i:I⊕I,|hH.eigenvalues i|^p)=
    (∑i:I,f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i))+
    (∑i:I,f ((Matrix.posSemidef_conjTranspose_mul_self A).1.eigenvalues i)) at hh
  unfold hermitianPNorm finiteRealPNorm finiteSchatten
  change (∑i:I⊕I,|hH.eigenvalues i|^p)^(1/p)=_
  rw [hh,←two_mul,Real.mul_rpow (by norm_num:0≤(2:ℝ)) (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i) _))]
  rfl

/-- The genuine finite Schatten p triangle inequality, p≥1, derived from
scalar Jensen on Hermitian spectral data (no assumed Schatten norm). -/
theorem finiteSchatten_triangle (A B:Matrix I I ℂ) {p:ℝ} (hp:1≤p) :
    finiteSchatten p (A+B)≤finiteSchatten p A+finiteSchatten p B := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hh:=hermitianPNorm_triangle (hermitianDilation A) (hermitianDilation B)
    (hermitianDilation_self A) (hermitianDilation_self B) hp
  have he:hermitianPNorm p (hermitianDilation A+hermitianDilation B)
    ((hermitianDilation_self A).add (hermitianDilation_self B))=
    hermitianPNorm p (hermitianDilation (A+B)) (hermitianDilation_self (A+B)) := by
    congr 1
    exact (hermitianDilation_add A B).symm
  rw [he,hermitianDilation_norm _ hp0,hermitianDilation_norm _ hp0,hermitianDilation_norm _ hp0,←mul_add] at hh
  exact (mul_le_mul_left (Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _)).mp hh
end
end R407
