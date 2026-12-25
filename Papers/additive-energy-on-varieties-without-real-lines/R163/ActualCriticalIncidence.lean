import R163.ActualPolynomialLagrange

/-! Algebraic incidence for the true Lagrange system. Finite fibers are
obtained by polynomial parameter gates, not by an assumed Morse theorem.
The projected critical-point count costs one low-degree equation, then
n−1 mixed-degree minors, not n high-degree equations. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def linearPerturb {R:Type*} [CommRing R] {n:ℕ} (a:Fin n → R):MvPolynomial (Fin n) R :=
  ∑ i:Fin n,MvPolynomial.C (a i)*MvPolynomial.X i

theorem linearPerturb_eval {R:Type*} [CommRing R] {n:ℕ} (a x:Fin n → R):
    MvPolynomial.eval x (linearPerturb a)=∑ i:Fin n,a i*x i:=by
  simp [linearPerturb]

theorem linearPerturb_degree {R:Type*} [CommRing R] [Nontrivial R] {n:ℕ} (a:Fin n → R):
    (linearPerturb a).totalDegree≤1:=by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simp)

theorem linearPerturb_deriv {R:Type*} [CommRing R] {n:ℕ} (a:Fin n → R) (i:Fin n):
    pderiv i (linearPerturb a)=MvPolynomial.C (a i):=by
  classical
  rw [linearPerturb,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ hj
    rw [pderiv_C_mul,pderiv_X_of_ne hj,mul_zero]
  · simp

theorem linearPerturb_map {n:ℕ} (a:RealCoords n):
    MvPolynomial.map Complex.ofRealHom (linearPerturb a)=linearPerturb (realEmbed a):=by
  simp [linearPerturb,realEmbed]

theorem actual_regular_gradient_gate {n:ℕ} (H:CoordRing n):
    ∃ G:CoordRing n,G≠0 ∧ ∀ b:ComplexCoords n,MvPolynomial.eval b G≠0 → 
      ({x:ComplexCoords n|∀ i,MvPolynomial.eval x (pderiv i (H+linearPerturb b))=0}:Set (ComplexCoords n)).Finite:=by
  obtain ⟨G,hG,hGf⟩:=actual_generic_polynomial_fibers (fun i:Fin n=> -pderiv i H)
  refine ⟨G,hG,fun b hb=> (hGf b hb).subset ?_⟩
  intro x hx
  change polyMap (fun i:Fin n=> -pderiv i H) x=b
  funext i
  have H0:=hx i
  simp only [map_add,linearPerturb_deriv,MvPolynomial.eval_C] at H0
  simp only [polyMap,map_neg]
  linear_combination -H0

def complexStationarySet {n:ℕ} (H Q:CoordRing n) (e:ℂ):Set (ComplexCoords n):=
  {x|MvPolynomial.eval x H=e ∧ ∃ t:ℂ,∀ i,MvPolynomial.eval x (pderiv i Q)=t*MvPolynomial.eval x (pderiv i H)}

def incidencePolys {n:ℕ} (H Q:CoordRing n):Fin (n+1)  → CoordRing (n+1):=
  Fin.cons (MvPolynomial.rename Fin.succ H)
    (fun i=>MvPolynomial.X 0*MvPolynomial.rename Fin.succ (pderiv i H)-
      MvPolynomial.rename Fin.succ (pderiv i Q))

theorem incidencePolys_eval {n:ℕ} (H Q:CoordRing n) (t:ℂ) (x:ComplexCoords n):
    polyMap (incidencePolys H Q) (Fin.cons t x)=Fin.cons (MvPolynomial.eval x H)
      (fun i=>t*MvPolynomial.eval x (pderiv i H)-MvPolynomial.eval x (pderiv i Q)):=by
  funext j
  cases j using Fin.cases with
  | zero=>simp [polyMap,incidencePolys,MvPolynomial.eval_rename,Function.comp_def]
  | succ i=>simp [polyMap,incidencePolys,MvPolynomial.eval_rename,Function.comp_def]

theorem actual_stationary_parameter_gate {n:ℕ} (H Q:CoordRing n):
    ∃ G:CoordRing (n+1),G≠0 ∧ ∀ (e:ℂ) (a:ComplexCoords n),
      MvPolynomial.eval (Fin.cons e a) G≠0 → (complexStationarySet H (Q+linearPerturb a) e).Finite:=by
  obtain ⟨G,hG,hGf⟩:=actual_generic_polynomial_fibers (incidencePolys H Q)
  refine ⟨G,hG,fun e a ha=>((hGf (Fin.cons e a) ha).image Fin.tail).subset ?_⟩
  intro x hx
  obtain ⟨hxe,t,ht⟩:=hx
  refine ⟨Fin.cons t x,?_ ,by simp [Fin.tail]⟩
  change polyMap (incidencePolys H Q) (Fin.cons t x)=Fin.cons e a
  rw [incidencePolys_eval,hxe]
  funext j
  cases j using Fin.cases with
  | zero=>simp
  | succ i=>
    simp only [Fin.cons_succ]
    have H0:=ht i
    simp only [map_add,linearPerturb_deriv,MvPolynomial.eval_C] at H0
    linear_combination -H0

def criticalMinor {n:ℕ} (H Q:CoordRing n) (i j:Fin n):CoordRing n:=
  pderiv i H*pderiv j Q-pderiv j H*pderiv i Q

theorem criticalMinor_degree {n:ℕ} (H Q:CoordRing n) (i j:Fin n):
    (criticalMinor H Q i j).totalDegree≤H.totalDegree+Q.totalDegree:=by
  apply (totalDegree_sub _ _).trans
  exact max_le (by exact (totalDegree_mul _ _).trans (Nat.add_le_add (pderiv_totalDegree_le H i) (pderiv_totalDegree_le Q j)))
    (by exact (totalDegree_mul _ _).trans (Nat.add_le_add (pderiv_totalDegree_le H j) (pderiv_totalDegree_le Q i)))

def pivotCriticalSet {n:ℕ} (H Q:CoordRing n) (e:ℂ) (i:Fin n):Set (ComplexCoords n):=
  {x|MvPolynomial.eval x H=e ∧ ∀ j≠i,MvPolynomial.eval x (criticalMinor H Q i j)=0}

theorem pivotCritical_nonzero_subset {n:ℕ} (H Q:CoordRing n) (e:ℂ) (i:Fin n):
    pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}⊆complexStationarySet H Q e := by
  rintro x ⟨⟨hx,hj⟩,hi⟩
  refine ⟨hx,MvPolynomial.eval x (pderiv i Q)/MvPolynomial.eval x (pderiv i H),?_⟩
  intro j
  change MvPolynomial.eval x (pderiv i H)≠0 at hi
  by_cases he:j=i
  · subst j
    field_simp [hi]
  · have H0:=hj j he
    simp only [criticalMinor,map_sub,map_mul,sub_eq_zero] at H0
    field_simp [hi]
    linear_combination H0

theorem actual_pivot_critical_bound {n:ℕ} (H Q:CoordRing (n+1)) (e:ℂ) (i:Fin (n+1))
    (hfin:(complexStationarySet H Q e).Finite) {E L:ℕ} (hE:1≤E) (hL:1≤L)
    (hHd:H.totalDegree≤E) (hMQ:H.totalDegree+Q.totalDegree≤L):
    let S:=pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}
    S.Finite ∧ S.ncard≤E*L^n:=by
  classical
  let Z:=pivotCriticalSet H Q e i
  let G:=pderiv i H
  let S:=Z∩{x|MvPolynomial.eval x G≠0}
  have hf:S.Finite:=hfin.subset (pivotCritical_nonzero_subset H Q e i)
  let J:Finset (Fin (n+1)):=Finset.univ.erase i
  let A:List (CoordRing (n+1)):=(H-MvPolynomial.C e)::(J.toList.map (criticalMinor H Q i))
  have he:Z={x∈(univ:Set (ComplexCoords (n+1)))|∀ P∈A,MvPolynomial.eval x P=0}:=by
    ext x
    simp only [Z,pivotCriticalSet,mem_setOf_eq,A,List.mem_cons,List.mem_map,Finset.mem_toList,mem_univ,true_and]
    constructor
    · rintro ⟨hx,hj⟩ P (hP|⟨j,hJ,hP⟩)
      · rw [hP,map_sub,MvPolynomial.eval_C,hx,sub_self]
      · rw [←hP]
        exact hj j (Finset.mem_erase.mp hJ).1
    · intro hx
      have H0:=hx (H-MvPolynomial.C e) (Or.inl rfl)
      rw [map_sub,MvPolynomial.eval_C,sub_eq_zero] at H0
      refine ⟨H0,fun j hj=>hx _ (Or.inr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩)⟩
  have hU:ProjectiveVarietyBudget (n+1) 1 (univ:Set (ComplexCoords (n+1))):=
    ⟨1,fun _=>univ,fun _=>n+1,fun _=>1,by ext x;simp,fun _=>⟨le_rfl,actual_projective_univ_degree _⟩,by simp⟩
  have hB:=actual_projective_variety_poly_cuts hU A
  rw [←he,one_mul] at hB
  have hD:(A.map (fun P=>max 1 P.totalDegree)).prod≤E*L^n:=by
    simp only [A,List.map_cons,List.prod_cons,List.map_map,Function.comp_apply]
    apply Nat.mul_le_mul
    · exact max_le hE ((totalDegree_sub _ _).trans (by simpa using hHd))
    · have hh:∀ j∈J.toList,max 1 (criticalMinor H Q i j).totalDegree≤L:=
        fun j _=>max_le hL ((criticalMinor_degree H Q i j).trans hMQ)
      have hcard:J.toList.length=n:=by simp [J]
      have H0:∀ T:List (Fin (n+1)),(∀ j∈T,max 1 (criticalMinor H Q i j).totalDegree≤L)→
          (T.map ((fun P=>max 1 P.totalDegree) ∘ criticalMinor H Q i)).prod≤L^T.length:=by
        intro T ht
        induction T with
        | nil=>simp
        | cons j T ih=>
          simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,Function.comp_apply]
          rw [mul_comm (L^T.length)]
          exact Nat.mul_le_mul (ht j List.mem_cons_self) (ih (fun k hk=>ht k (List.mem_cons_of_mem _ hk)))
      exact (H0 J.toList hh).trans_eq (congrArg (fun j:ℕ=>L^j) hcard)
  exact ⟨hf,(actual_finite_nonzero_gate_degree_le hB G hf).trans hD⟩

theorem actual_stationary_count {n:ℕ} (H Q:CoordRing (n+1)) (e:ℂ)
    (hfin:(complexStationarySet H Q e).Finite)
    (hreg:∀ x:ComplexCoords (n+1),MvPolynomial.eval x H=e→∃ i,MvPolynomial.eval x (pderiv i H)≠0)
    {E L:ℕ} (hE:1≤E) (hL:1≤L)
    (hHd:H.totalDegree≤E) (hMQ:H.totalDegree+Q.totalDegree≤L):
    (complexStationarySet H Q e).ncard≤(n+1)*E*L^n:=by
  classical
  let U:=fun i:Fin (n+1)=>pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}
  have hU:∀ i,(U i).Finite∧(U i).ncard≤E*L^n:=fun i=>actual_pivot_critical_bound H Q e i hfin hE hL hHd hMQ
  have he:complexStationarySet H Q e=⋃ i,U i:=by
    ext x
    constructor
    · rintro ⟨hx,t,ht⟩
      obtain ⟨i,hi⟩:=hreg x hx
      refine mem_iUnion.mpr ⟨i,⟨⟨hx,fun j _=>?_⟩,hi⟩⟩
      simp only [criticalMinor,map_sub,map_mul,ht]
      ring
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact pivotCritical_nonzero_subset H Q e i hi
  let F:=Finset.univ.biUnion (fun i:Fin (n+1)=>(hU i).1.toFinset)
  have hF:hfin.toFinset=F:=by
    ext x
    simp only [F,Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
    change x∈complexStationarySet H Q e ↔ ∃ i:Fin (n+1),x∈U i
    rw [he,Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card _ hfin,hF]
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _≤∑ i:Fin (n+1),E*L^n:=Finset.sum_le_sum (fun i _=>by rw [←Set.ncard_eq_toFinset_card _ (hU i).1];exact (hU i).2)
    _=_:=by simp [mul_assoc]

end
end R163.Actual
