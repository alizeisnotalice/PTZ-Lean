import R163.ActualHypersurfaceDegreeFull
import Mathlib.Algebra.MvPolynomial.Monad

/-! Polynomial incidence gates: generic finite fibers of every square
polynomial map, with no properness, dominance, smoothness assumptions.
For a map to higher dimension, a genuine nonzero annihilating polynomial. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def polyMap {n m:ℕ} (P:Fin m  → CoordRing n) (x:ComplexCoords n):ComplexCoords m :=
  fun i=>MvPolynomial.eval x (P i)

theorem eval_aeval_polyMap {n m:ℕ} (P:Fin m  → CoordRing n) (x:ComplexCoords n) (p:CoordRing m):
    MvPolynomial.eval x (MvPolynomial.aeval P p)=MvPolynomial.eval (polyMap P x) p:=by
  rw [MvPolynomial.aeval_eq_bind₁]
  change MvPolynomial.aeval x (MvPolynomial.bind₁ P p)=MvPolynomial.aeval (polyMap P x) p
  exact MvPolynomial.aeval_bind₁ x P p

theorem noninjective_polymap_relation {n m:ℕ} (P:Fin m  → CoordRing n)
    (h:¬ Function.Injective (MvPolynomial.aeval (R:=ℂ) P)):
    ∃ p:CoordRing m,p≠0 ∧ ∀ x,MvPolynomial.eval (polyMap P x) p=0:=by
  let f:=MvPolynomial.aeval (R:=ℂ) P
  obtain ⟨p,hp,hzero⟩:∃ p:CoordRing m,p≠0 ∧ f p=0:=by
    by_contra H
    apply h
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).2
    apply le_antisymm _ bot_le
    intro p hp
    by_contra hn
    exact H ⟨p,hn,hp⟩
  exact ⟨p,hp,fun x=>by rw [←eval_aeval_polyMap,hzero,map_zero]⟩

theorem polynomial_map_relation {n m:ℕ} (hm : n < m) (P:Fin m  → CoordRing n):
    ∃ p:CoordRing m,p≠0 ∧ ∀ x,MvPolynomial.eval (polyMap P x) p=0:=by
  apply noninjective_polymap_relation
  intro H
  have hi:AlgebraicIndependent ℂ P:=algebraicIndependent_iff_injective_aeval.mpr H
  have h:=hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,Cardinal.lift_natCast] at h
  have h':m≤n:=by exact_mod_cast h
  omega

theorem actual_generic_polynomial_fibers {n:ℕ} (P:Fin n  → CoordRing n):
    ∃ G:CoordRing n,G≠0 ∧ ∀ y,MvPolynomial.eval y G≠0 → 
      ({x:ComplexCoords n|polyMap P x=y}:Set (ComplexCoords n)).Finite:=by
  classical
  by_cases h:Function.Injective (MvPolynomial.aeval (R:=ℂ) P)
  · choose p hp hp0 using fun i:Fin n=>polynomial_map_relation (Nat.lt_succ_self n)
      (Fin.cons (MvPolynomial.X i) P)
    let Q:Fin n → Polynomial (CoordRing n):=fun i=>MvPolynomial.finSuccEquiv ℂ n (p i)
    have hQ:∀ i,Q i≠0:=fun i h0=>hp i ((MvPolynomial.finSuccEquiv ℂ n).injective (h0.trans (map_zero _).symm))
    let G:=∏ i:Fin n,(Q i).leadingCoeff
    refine ⟨G,Finset.prod_ne_zero_iff.mpr (fun i _=>Polynomial.leadingCoeff_ne_zero.mpr (hQ i)),?_⟩
    intro y hy
    let R:Fin n → Polynomial ℂ:=fun i=>(Q i).map (MvPolynomial.eval y)
    have hlead:∀ i,MvPolynomial.eval y (Q i).leadingCoeff≠0:=by
      intro i hi
      apply hy
      rw [show G=∏ i:Fin n,(Q i).leadingCoeff from rfl,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hR:∀ i,R i≠0:=by
      intro i hi
      have H:=congrArg (fun r:Polynomial ℂ=>r.coeff (Q i).natDegree) hi
      change ((Q i).map (MvPolynomial.eval y)).coeff (Q i).natDegree=(0:Polynomial ℂ).coeff (Q i).natDegree at H
      rw [Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coeff_natDegree] at H
      exact hlead i H
    let S:Fin n → Set ℂ:=fun i=>{t|(R i).IsRoot t}
    have hS:∀ i,(S i).Finite:=fun i=>by
      exact Set.not_infinite.mp (fun H=>hR i ((R i).eq_zero_of_infinite_isRoot H))
    apply (Set.Finite.pi hS).subset
    intro x hx
    change x∈Set.univ.pi S
    intro i hi
    change (R i).IsRoot (x i)
    have H:=hp0 i x
    have he:polyMap (Fin.cons (MvPolynomial.X i) P) x=Fin.cons (x i) y:=by
      funext j
      cases j using Fin.cases
      · simp [polyMap]
      · rename_i j
        simpa [polyMap] using congrFun hx j
    rw [he,MvPolynomial.eval_eq_eval_mv_eval'] at H
    exact H
  · obtain ⟨G,hG,h0⟩:=noninjective_polymap_relation P h
    refine ⟨G,hG,fun y hy=>?_⟩
    have hE:({x:ComplexCoords n|polyMap P x=y}:Set (ComplexCoords n))=∅:=by
      ext x
      constructor
      · intro hx
        exact (hy (hx ▸ h0 x)).elim
      · simp
    rw [hE]
    exact Set.finite_empty

end
end R163.Actual
