import R157.PrefixDiagonalPerturbation
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace R157
open Set Function Matrix Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {m n r q:ℕ}

def prefixDiagValue (hm:r≤m)(a:Fin r→ℂ)(i:Fin m):ℂ:=
  if h:i.val<r then a ⟨i.val,h⟩ else 0

def prefixIdentity (m n:ℕ):Matrix (Fin m) (Fin n) ℂ:=
  fun i j=>if i.val=j.val then 1 else 0
lemma prefixDiagonal_as_diag (hm:r≤m)(hn:r≤n)(a:Fin r→ℂ):
    prefixDiagonal hm hn a=Matrix.diagonal (prefixDiagValue hm a)*prefixIdentity m n:=by
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases h:i.val<r <;> simp [prefixDiagonal,prefixIdentity,prefixDiagValue,h]
lemma diagValue_as_prefix (hm:r≤m)(hn:r≤n)(a:Fin r→ℂ):
    Matrix.diagonal (prefixDiagValue hm a)=prefixDiagonal hm hn a*prefixIdentity n m:=by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi:i.val<r
  · let k:Fin n:=⟨i.val,hi.trans_le hn⟩
    rw [Finset.sum_eq_single k]
    · by_cases h:i=j
      · subst j;simp [prefixDiagonal,prefixIdentity,prefixDiagValue,hi,k]
      · have hV:i.val≠j.val:=fun hh=>h (Fin.ext hh)
        simp [prefixDiagonal,prefixIdentity,prefixDiagValue,hi,k,h,hV]
    · intro b hb hbne
      have hV:i.val≠b.val:=fun h=>hbne (Fin.ext h.symm)
      simp [prefixDiagonal,hi,hV]
    · simp
  · by_cases h:i=j
    · subst j;simp [prefixDiagonal,prefixDiagValue,hi]
    · simp [prefixDiagonal,prefixDiagValue,hi,h]
lemma rank_prefixDiagonal (hm:r≤m)(hn:r≤n)(a:Fin r→ℂ):
    (prefixDiagonal hm hn a).rank=Fintype.card {i:Fin m // prefixDiagValue hm a i≠0}:=by
  rw [←Matrix.rank_diagonal]
  apply le_antisymm
  · rw [prefixDiagonal_as_diag]
    exact Matrix.rank_mul_le_left _ _
  · rw [diagValue_as_prefix]
    exact Matrix.rank_mul_le_left _ _

def completionVandermonde (m q:ℕ):Matrix (Fin m) (Fin q) ℂ:=
  fun i j=>(i.val:ℂ)^j.val

lemma vecMul_prefix_active (hm:r≤m)(hn:r≤n)(a:Fin r→ℂ)(y:Fin m→ℂ)
    (hy:Matrix.vecMul y (prefixDiagonal hm hn a)=0):
    ∀i:Fin m,prefixDiagValue hm a i≠0→y i=0:=by
  classical
  intro i hi
  have hI:i.val<r:=by by_contra! h;exact hi (by simp [prefixDiagValue,not_lt.mpr h])
  let j:Fin n:=⟨i.val,hI.trans_le hn⟩
  have H:=congrFun hy j
  change ∑k:Fin m,y k*prefixDiagonal hm hn a k j=0 at H
  rw [Finset.sum_eq_single i] at H
  · have hP:prefixDiagonal hm hn a i j=prefixDiagValue hm a i:=by simp [prefixDiagonal,prefixDiagValue,hI,j]
    rw [hP] at H
    exact (mul_eq_zero.mp H).resolve_right hi
  · intro k hk hki
    have hV:k.val≠j.val:=fun h=>hki (Fin.ext h)
    simp [prefixDiagonal,hV]
  · simp

/-- A genuine full-spark constant completion of a diagonal matrix.
It works simultaneously for arbitrary patterns of vanished diagonal
entries up to q, without requiring divisibility of invariant factors.
Full row rank follows by an actual Vandermonde moment inversion on
the missing rows. -/
theorem actual_prefix_vandermonde_completion (hm:r≤m)(hn:r≤n)(a:Fin r→ℂ)
    (ε:ℂ)(hε:ε≠0)(hQ:m-(prefixDiagonal hm hn a).rank≤q):
    (Matrix.fromCols (prefixDiagonal hm hn a) (ε•completionVandermonde m q)).rank=m:=by
  classical
  let D:=prefixDiagonal hm hn a
  let d:=prefixDiagValue hm a
  let C:=ε•completionVandermonde m q
  let A:=Matrix.fromCols D C
  let Z:Type:={i:Fin m // d i=0}
  let t:=Fintype.card Z
  have ht:t≤q:=by
    have hCard:Fintype.card Z=m-Fintype.card {i:Fin m // d i≠0}:=by
      have H:=Fintype.card_subtype_compl (fun i:Fin m=>d i≠0)
      simpa [Z,not_not] using H
    rw [show t=Fintype.card Z from rfl,hCard,←rank_prefixDiagonal hm hn a]
    exact hQ
  let e:Fin t≃Z:= (Fintype.equivFin Z).symm
  have hKer:∀y:Fin m→ℂ,Matrix.vecMul y A=0→y=0:=by
    intro y hY
    have hD:Matrix.vecMul y D=0:=by
      funext j
      have H:=congrFun hY (Sum.inl j)
      simpa [A,Matrix.vecMul_fromCols] using H
    have hC:Matrix.vecMul y C=0:=by
      funext j
      have H:=congrFun hY (Sum.inr j)
      simpa [A,Matrix.vecMul_fromCols] using H
    have hAct:=vecMul_prefix_active hm hn a y hD
    let v:Fin t→ℂ:=fun i=>y (e i).1
    let nodes:Fin t→ℂ:=fun i=>((e i).1.val:ℂ)
    have hNodes:Injective nodes:=by
      intro i j h
      apply e.injective
      apply Subtype.ext
      apply Fin.ext
      change ((e i).1.val:ℂ)=((e j).1.val:ℂ) at h
      exact_mod_cast h
    have hMom:∀k:Fin t,∑i:Fin t,v i*nodes i^k.val=0:=by
      intro k
      let j:=Fin.castLE ht k
      have H:=congrFun hC j
      change ∑i:Fin m,y i*(ε*(i.val:ℂ)^j.val)=0 at H
      have H':ε*(∑i:Fin m,y i*(i.val:ℂ)^k.val)=0:=by
        rw [Finset.mul_sum]
        simpa only [mul_assoc,mul_left_comm,mul_comm,j,Fin.val_castLE] using H
      have H0:∑i:Fin m,y i*(i.val:ℂ)^k.val=0:=(mul_eq_zero.mp H').resolve_left hε
      change (∑i:Fin t,y (e i).1*((e i).1.val:ℂ)^k.val)=0
      rw [Equiv.sum_comp e (fun z:Z=>y z.1*(z.1.val:ℂ)^k.val)]
      change ∑z:Z,y z.1*(z.1.val:ℂ)^k.val=0
      have Hsum:=Fintype.sum_subtype_add_sum_subtype (fun i:Fin m=>d i=0)
        (fun i:Fin m=>y i*(i.val:ℂ)^k.val)
      have Hzero:(∑i:{i:Fin m // ¬d i=0},y i.1*(i.1.val:ℂ)^k.val)=0:=by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hAct i.1 i.2,zero_mul]
      rw [Hzero,add_zero,H0] at Hsum
      exact Hsum
    have hv:v=0:=Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hNodes hMom
    funext i
    by_cases hi:d i=0
    · let k:=e.symm (⟨i,hi⟩:Z)
      have H:=congrFun hv k
      change y (e k).1=0 at H
      simpa [k] using H
    · exact hAct i hi
  have hInj:Injective A.transpose.mulVec:=by
    intro x y hxy
    have H:A.transpose*ᵥ(x-y)=0:=by rw [Matrix.mulVec_sub,hxy,sub_self]
    rw [Matrix.mulVec_transpose] at H
    exact sub_eq_zero.mp (hKer (x-y) H)
  change A.rank=m
  rw [←Matrix.rank_transpose,Matrix.rank,LinearMap.finrank_range_of_inj hInj]
  simp
end
end R157
