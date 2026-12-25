import R163.ActualQuadraticApplications

/-! Exact B-cardinality real normalization from the genuine projective
degree bound. The generic-section parameter gate used in the original
low-degree separator argument also applies to every finite fiber of a
single selected normalization, using one real row separating that fiber.
-/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem real_row_injective_on_finite {n:ℕ} {T:Set (ComplexCoords n)} (hT:T.Finite):
    ∃ a:RealCoords n,Set.InjOn (fun z:ComplexCoords n=>∑ i:Fin n,(a i:ℂ)*z i) T := by
  let P: Set (ComplexCoords n×ComplexCoords n):=(T×ˢT)∩{p|p.1≠p.2}
  let D:= (fun p:ComplexCoords n×ComplexCoords n=>p.1-p.2) '' P
  have hP:P.Finite:=(hT.prod hT).subset inter_subset_left
  have hD:D.Finite:=hP.image _
  have h0:(0:ComplexCoords n)∉D:=by
    rintro ⟨p,hp,he⟩
    exact hp.2 (sub_eq_zero.mp he)
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hD h0
  refine ⟨a,?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hm:x-y∈D:=⟨(x,y),⟨⟨hx,hy⟩,hne⟩,rfl⟩
  have H:=ha (x-y) hm
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hxy,sub_self] at H
  exact H rfl

theorem linePoly_degree_le {n:ℕ} (a v:ComplexCoords n) (p:CoordRing n):
    (linePoly a v p).natDegree≤p.totalDegree := by
  classical
  let F:=MvPolynomial.eval₂Hom Polynomial.C (fun i:Fin n=>Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i))
  change (F p).natDegree≤_
  have he:F p=∑ m∈p.support,F (MvPolynomial.monomial m (MvPolynomial.coeff m p)):=by rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  apply (Polynomial.natDegree_mul_le).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hsum:∑ i:Fin n,((Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i))^m i).natDegree≤∑ i,m i:=by
    apply Finset.sum_le_sum
    intro i _
    have hi:(Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i)).natDegree≤1:=by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    rw [Polynomial.natDegree_pow]
    simpa using Nat.mul_le_mul_left (m i) hi
  apply hsum.trans
  have hh:m.sum (fun _ e=>e)=∑ i,m i:=Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←hh]
  exact MvPolynomial.le_totalDegree hm
  exact fun _=>pow_zero _

/-- An actual normalization satisfying one genuine generic projective
section gate has every complex affine fiber of cardinality at most B. -/
theorem exact_projective_normalization_fiber {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (H:CoordRing (k*(n+1)))
    (hH:∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M:Fin k → RealCoords n) (y0:RealCoords k)
    (hM:MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0)
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V))
    (hi:g.IsIntegral) (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (y:ComplexCoords k):
    (V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧
      (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{y}
  have hT:T.Finite:=linearNormalization_finite_fibers g M hg hi y
  obtain ⟨a,ha⟩:=real_row_injective_on_finite hT
  obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hg hi a
  have hB:=actual_projective_extra_image_degree H hH M y0 hM a hp himage
  let f:=fun x:ComplexCoords n=>∑ i:Fin n,(a i:ℂ)*x i
  let A:ComplexCoords (k+1):=Fin.cons 0 y
  let v:ComplexCoords (k+1):=Fin.cons 1 (fun _:Fin k=>0)
  let Q:=linePoly A v p
  let S: Set ℂ:={t | Q.IsRoot t}
  let π':=complexMatrixProjection (Fin.cons a M)
  have hline:∀ t:ℂ,A+t • v=Fin.cons t y:=by
    intro t
    funext i
    cases i using Fin.cases <;> simp [A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hf: f '' T=S:=by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change Q.eval (f x)=0
      rw [show Q=linePoly A v p from rfl,linePoly_eval,hline]
      have Hx:Fin.cons (f x) y=π' x:=by
        funext i
        cases i using Fin.cases with
        | zero=>rfl
        | succ i=>exact (congrFun (show complexMatrixProjection M x=y from hx.2) i).symm
      rw [Hx]
      change π' x∈{z | MvPolynomial.eval z p=0}
      rw [←himage]
      exact ⟨x,hx.1,rfl⟩
    · intro ht
      have Ht:Q.eval t=0:=ht
      rw [show Q=linePoly A v p from rfl,linePoly_eval,hline] at Ht
      have Ht':Fin.cons t y ∈ π' '' V:=himage.symm ▸ Ht
      obtain ⟨x,hx,hxt⟩:=Ht'
      refine ⟨x,⟨hx,?_⟩,congrFun hxt 0⟩
      have Ht'' := congrArg Fin.tail hxt
      rw [extraProjection_tail] at Ht''
      exact Ht''
  have hSf:S.Finite:=hf ▸ hT.image f
  have hQ:Q≠0:=by
    intro hQ
    have he:S=univ:=by ext t; simp [S,hQ,Polynomial.IsRoot]
    exact Set.infinite_univ (he ▸ hSf)
  have hSt:S.ncard≤p.totalDegree:=(polynomial_root_ncard_le hQ).trans (linePoly_degree_le A v p)
  have hncard:T.ncard=S.ncard:=by rw [←hf,Set.ncard_image_of_injOn ha]
  exact ⟨hT,hncard ▸ hSt.trans hB⟩

/-- Literal source normalization statement: actual real linear projection
onto C^k, all complex fibers finite with at most B distinct points. -/
theorem actual_projective_exact_projection {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V):
    ∃ (M:Fin k → RealCoords n), (complexMatrixProjection M) '' V=univ∧
      ∀ y:ComplexCoords k,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧
        (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  obtain ⟨H,hH,hdeg⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n k hV.1 hV.2.1 U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  refine ⟨M,?_,fun y=>exact_projective_normalization_fiber hV.1 hV.2.1 H hdeg M y0 hMU g hgint hM y⟩
  rw [integral_linear_image_eq_kernelZeroLocus hV.1.1 g M hM hgint,
    (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
  rfl

end
end R163.Actual
