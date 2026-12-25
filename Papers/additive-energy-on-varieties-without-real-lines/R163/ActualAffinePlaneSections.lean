import R163.ActualPlaneBezoutGeneral

/-! Exact degree-product bound on any genuine finite section by an
affine complex two-plane, even when polynomial restrictions vanish
identically. The higher-dimensional total-degree/additivity step is
separate. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_plane_bezout_finite_any (p q:CoordRing 2)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).ncard≤p.totalDegree*q.totalDegree := by
  classical
  let S:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  have hf':S.Finite:=hf
  by_cases hp:p=0
  · have he:S=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      by_cases hq:q=0
      · have hu:S=univ:=by ext z;simp [S,hp,hq]
        haveI:Infinite (ComplexCoords 2):=Infinite.of_injective (fun t:ℂ=>fun _:Fin 2=>t) (fun a b h=>congrFun h 0)
        exact Set.infinite_univ (hu ▸ hf')
      · let I:=vanishingIdeal ({x}:Set (ComplexCoords 2))
        letI:I.IsMaximal:=MvPolynomial.vanishingIdeal_singleton_isMaximal
        letI:I.IsPrime:=Ideal.IsMaximal.isPrime inferInstance
        have hqI:q∈I:=(MvPolynomial.mem_vanishingIdeal_singleton_iff x q).mpr hx.2
        letI:NormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
        obtain ⟨r,hr,hrq,hrI⟩:=prime_factor_in_ideal I hq hqI
        have hs:{z:ComplexCoords 2|MvPolynomial.eval z r=0}⊆ S:=by
          intro z hz
          obtain ⟨b,hb⟩:=hrq
          have H:MvPolynomial.eval z r=0:=hz
          simp [S,hp,hb,H]
        exact plane_prime_zeros_infinite hr (hf'.subset hs)
    rw [show ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2))=S from rfl,he]
    simp
  by_cases hq:q=0
  · have he:S=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let I:=vanishingIdeal ({x}:Set (ComplexCoords 2))
      letI:I.IsMaximal:=MvPolynomial.vanishingIdeal_singleton_isMaximal
      letI:I.IsPrime:=Ideal.IsMaximal.isPrime inferInstance
      have hpI:p∈I:=(MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mpr hx.1
      letI:NormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
      obtain ⟨r,hr,hrp,hrI⟩:=prime_factor_in_ideal I hp hpI
      have hs:{z:ComplexCoords 2|MvPolynomial.eval z r=0}⊆ S:=by
        intro z hz
        obtain ⟨b,hb⟩:=hrp
        have H:MvPolynomial.eval z r=0:=hz
        simp [S,hq,hb,H]
      exact plane_prime_zeros_infinite hr (hf'.subset hs)
    rw [show ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2))=S from rfl,he]
    simp
  exact actual_plane_bezout_finite hp hq hf

theorem complexLinearPullback_degree {n s:ℕ}
    (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (p:CoordRing s):
    (complexLinearPullback L p).totalDegree≤p.totalDegree := by
  classical
  let F:CoordRing s→ₐ[ℂ]CoordRing n:=MvPolynomial.aeval (linearComponentPoly L)
  change (F p).totalDegree≤_
  have he:F p=∑ m∈p.support,F (MvPolynomial.monomial m (MvPolynomial.coeff m p)):=by
    rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hsum:∑ i:Fin s,(linearComponentPoly L i^m i).totalDegree≤∑ i,m i:=by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (linearComponentPoly_degree L i))
  apply hsum.trans
  have he:m.sum (fun _ e=>e)=∑ i,m i:=Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←he]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

def actualAffinePullback {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s):CoordRing n:=complexLinearPullback L (translatePoly (-a) p)

theorem actualAffinePullback_eval {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s) (x:ComplexCoords n):
    MvPolynomial.eval x (actualAffinePullback L a p)=MvPolynomial.eval (a+L x) p:=by
  rw [actualAffinePullback,complexLinearPullback_eval,translatePoly_eval]
  simp [add_comm]

theorem actualAffinePullback_degree {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s):(actualAffinePullback L a p).totalDegree≤p.totalDegree:=
  (complexLinearPullback_degree L _).trans (translatePoly_degree (-a) p)

theorem actual_affine_plane_section_Bezout {n:ℕ} (L:ComplexCoords 2 →ₗ[ℂ] ComplexCoords n)
    (hL:Function.Injective L) (a:ComplexCoords n) (p q:CoordRing n)
    (hf:({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n)).Finite):
    ({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n)).ncard≤p.totalDegree*q.totalDegree := by
  let f:=fun z:ComplexCoords 2=>a+L z
  let P:=actualAffinePullback L a p
  let Q:=actualAffinePullback L a q
  let S:Set (ComplexCoords 2):={z|MvPolynomial.eval z P=0∧MvPolynomial.eval z Q=0}
  let T:Set (ComplexCoords n):={x| x∈Set.range f∧MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  have hfi:Function.Injective f:=fun x y h=>hL (add_left_cancel h)
  have hST:f '' S=T:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,rfl⟩,?_⟩
      have hp:MvPolynomial.eval z P=0:=hz.1
      have hq:MvPolynomial.eval z Q=0:=hz.2
      rw [show P=actualAffinePullback L a p from rfl,actualAffinePullback_eval] at hp
      rw [show Q=actualAffinePullback L a q from rfl,actualAffinePullback_eval] at hq
      exact ⟨hp,hq⟩
    · intro hx
      obtain ⟨z,rfl⟩:=hx.1
      refine ⟨z,⟨?_,?_⟩,rfl⟩
      · change MvPolynomial.eval z (actualAffinePullback L a p)=0
        rw [actualAffinePullback_eval]
        exact hx.2.1
      · change MvPolynomial.eval z (actualAffinePullback L a q)=0
        rw [actualAffinePullback_eval]
        exact hx.2.2
  have hT:T.Finite:=hf
  have hS:S.Finite:=(hST.symm ▸ hT).of_finite_image hfi.injOn
  rw [show ({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n))=T from rfl,←hST,Set.ncard_image_of_injective _ hfi]
  exact (actual_plane_bezout_finite_any P Q hS).trans (Nat.mul_le_mul (actualAffinePullback_degree L a p) (actualAffinePullback_degree L a q))

end
end R163.Actual
