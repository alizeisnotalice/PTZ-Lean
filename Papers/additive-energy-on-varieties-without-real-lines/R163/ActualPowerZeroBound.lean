import R163.ActualComponentEquationBound
import R163.ActualPlaneBezoutBound

/-! Elementary, degree-sharp power basis bound for systems
with pure powers plus lower-total-degree remainder. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def fullEvaluation {n : ℕ} (T : Finset (ComplexCoords n)) :
    CoordRing n →ₗ[ℂ] (T→ℂ) where
  toFun P x := MvPolynomial.eval x.val P
  map_add' x y := by ext a; simp
  map_smul' c x := by ext a; simp [Algebra.smul_def]

theorem fullEvaluation_surjective {n : ℕ} (T : Finset (ComplexCoords n)) :
    Function.Surjective (fullEvaluation T) := by
  intro f
  obtain ⟨p,hp⟩ := finiteEvaluation_surjective T (N:=T.card) le_rfl f
  exact ⟨p.val,hp⟩

abbrev powerBasisIndex (n K : ℕ) := Fin n → Fin K

def powerBasisPoly {n K : ℕ} (b : powerBasisIndex n K) : CoordRing n :=
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (b i:ℕ))) 1

/-- No finite-zero-set or genericity assumption needed. -/
theorem power_system_finite_bound {n K : ℕ} (hK:0<K) (Q : Fin n → CoordRing n)
    (hQ:∀ i,(Q i).totalDegree<K)
    (T:Finset (ComplexCoords n))
    (hT:∀ x∈T,∀ i,x i^K=MvPolynomial.eval x (Q i)) : T.card≤K^n := by
  classical
  let E:=fullEvaluation T
  let f:powerBasisIndex n K→(T→ℂ):=fun b=>E (powerBasisPoly b)
  let L:=Submodule.span ℂ (Set.range f)
  have hmem:∀ P:CoordRing n,E P∈L := by
    have H : ∀ D:ℕ,∀ P:CoordRing n,P.totalDegree≤D→E P∈L := by
      intro D
      induction D using Nat.strong_induction_on with
      | h D ih =>
        intro P hP
        rw [←P.support_sum_monomial_coeff, map_sum]
        apply Submodule.sum_mem
        intro m hm
        rw [show MvPolynomial.monomial m (MvPolynomial.coeff m P) =
          MvPolynomial.coeff m P • MvPolynomial.monomial m (1:ℂ) by rw [smul_monomial,smul_eq_mul,mul_one]]
        rw [map_smul]
        apply Submodule.smul_mem
        by_cases hmK:∀ i,m i<K
        · let b:powerBasisIndex n K:=fun i=>⟨m i,hmK i⟩
          apply Submodule.subset_span
          refine ⟨b,congrArg E ?_⟩
          unfold powerBasisPoly
          congr 1
          ext i
          simp [b]
        · push_neg at hmK
          obtain ⟨i,hi⟩:=hmK
          let u:=m-Finsupp.single i K
          have he:u+Finsupp.single i K=m := by
            ext j
            by_cases hj:j=i
            · subst j
              simp [u,Finsupp.sub_apply,Finsupp.add_apply, Nat.sub_add_cancel hi]
            · simp [u,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm hj)]
          have hsum: (∑ j:Fin n,u j)+K=∑ j:Fin n,m j := by
            have h:=congrArg (fun v : Fin n→₀ℕ => ∑ j:Fin n,v j) he
            simpa [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply] using h
          have heu: u.sum (fun _ e=>e)=∑ j:Fin n,u j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
          have hem: m.sum (fun _ e=>e)=∑ j:Fin n,m j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
          have hmd:=le_totalDegree hm
          rw [hem] at hmd
          let R:CoordRing n:=MvPolynomial.monomial u 1 * Q i
          have hR:R.totalDegree<D:=by
            have h:=totalDegree_mul (MvPolynomial.monomial u (1:ℂ)) (Q i)
            rw [totalDegree_monomial _ one_ne_zero,heu] at h
            have hqi:=hQ i
            change R.totalDegree≤_ at h
            omega
          have hEA:E (MvPolynomial.monomial m 1)=E R := by
            funext x
            change MvPolynomial.eval x.val (MvPolynomial.monomial m 1)=MvPolynomial.eval x.val R
            rw [←he,show MvPolynomial.monomial (u+Finsupp.single i K) (1:ℂ)=
                MvPolynomial.monomial u 1 * MvPolynomial.monomial (Finsupp.single i K) 1 by rw [monomial_mul,mul_one]]
            rw [show R=MvPolynomial.monomial u 1 * Q i from rfl,map_mul,map_mul]
            congr 1
            rw [MvPolynomial.eval_monomial,Finsupp.prod_single_index (by simp),one_mul]
            exact hT x.val x.2 i
          rw [hEA]
          exact ih R.totalDegree hR R le_rfl
    exact fun P=>H _ P le_rfl
  have htop:L=⊤:=by
    apply top_unique
    intro v _
    obtain ⟨P,rfl⟩:=fullEvaluation_surjective T v
    exact hmem P
  have hcard:=finrank_range_le_card (R:=ℂ) f
  change Module.finrank ℂ L≤_ at hcard
  rw [htop,finrank_top,Module.finrank_pi,Fintype.card_coe] at hcard
  simpa [powerBasisIndex,Fintype.card_fun] using hcard

end
end R163.Actual
