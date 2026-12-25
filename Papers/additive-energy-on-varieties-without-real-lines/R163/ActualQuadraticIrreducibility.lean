import R163.ActualQuadraticProjectiveDegree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

namespace R163.Actual
open Set Ideal MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

theorem monic_quadratic_irreducible_of_nonsquare {R:Type*} [CommRing R] [IsDomain R]
    (q:R) (h:∀ a:R,a^2≠ -q): Irreducible (Polynomial.X^2+Polynomial.C q:Polynomial R) := by
  let P:Polynomial R:=Polynomial.X^2+Polynomial.C q
  have hP: P.natDegree=2:=by
    unfold P
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    simp
  have hPm:P.Monic:=by
    unfold P
    exact (Polynomial.monic_X_pow 2).add_of_left (by have H: (Polynomial.C q).degree≤0:=Polynomial.degree_C_le; simpa using H.trans_lt (by decide:(0:WithBot ℕ)<2))
  rw [irreducible_iff]
  refine ⟨fun hu=>by have HH:=Polynomial.natDegree_eq_zero_of_isUnit hu;change P.natDegree=0 at HH;omega,?_⟩
  intro a b hab
  change P=a*b at hab
  have ha:a≠0:=fun ha=>hPm.ne_zero (by rw [hab,ha,zero_mul])
  have hb:b≠0:=fun hb=>hPm.ne_zero (by rw [hab,hb,mul_zero])
  have hdeg:a.natDegree+b.natDegree=2:=by rw [←Polynomial.natDegree_mul ha hb,←hab,hP]
  by_cases ha0:a.natDegree=0
  · left
    have hu:=hPm.isUnit_leadingCoeff_of_dvd (show a∣P from ⟨b,hab⟩)
    have hh:=Polynomial.eq_C_of_natDegree_eq_zero ha0
    rw [Polynomial.leadingCoeff,ha0] at hu
    rw [hh]
    exact Polynomial.isUnit_C.mpr hu
  by_cases hb0:b.natDegree=0
  · right
    have hu:=hPm.isUnit_leadingCoeff_of_dvd (show b∣P from ⟨a,hab.trans (mul_comm a b)⟩)
    have hh:=Polynomial.eq_C_of_natDegree_eq_zero hb0
    rw [Polynomial.leadingCoeff,hb0] at hu
    rw [hh]
    exact Polynomial.isUnit_C.mpr hu
  exfalso
  obtain ⟨a1,a0,haeq⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show a.natDegree≤1 by omega)
  obtain ⟨b1,b0,hbeq⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show b.natDegree≤1 by omega)
  have H:P=Polynomial.C (a1*b1)*Polynomial.X^2+Polynomial.C (a1*b0+a0*b1)*Polynomial.X+Polynomial.C (a0*b0):=by
    rw [hab,haeq,hbeq]
    simp only [map_mul,map_add]
    ring
  have H0:=congrArg (fun p:Polynomial R=>p.coeff 0) H
  have H1:=congrArg (fun p:Polynomial R=>p.coeff 1) H
  have H2:=congrArg (fun p:Polynomial R=>p.coeff 2) H
  simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C,Polynomial.coeff_X] at H0 H1 H2
  norm_num at H0 H1 H2
  apply h (a0*b1)
  linear_combination a0*b1*(-H1) + a0*b0*H2 + H0

def sphereComplexPoly (n:ℕ):CoordRing n:=(∑ i:Fin n,MvPolynomial.X i^2)-1

theorem sphereComplexPoly_eval (n:ℕ) (x:ComplexCoords n):
    MvPolynomial.eval x (sphereComplexPoly n)=(∑ i:Fin n,(x i)^2)-1:=by simp [sphereComplexPoly]

theorem sphere_equation_nonsquare {n:ℕ} (hn:0<n) :
    ∀ a:CoordRing n,a^2≠ -(sphereComplexPoly n):=by
  intro a he
  let i:Fin n:=⟨0,hn⟩
  let x:ComplexCoords n:=Pi.single i 1
  have heval: MvPolynomial.eval x (sphereComplexPoly n)=0:=by
    rw [sphereComplexPoly_eval]
    have H:(∑ j:Fin n,(x j)^2)=1:=by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro j _ hj;simp [x,Pi.single_apply,hj]
      · simp
    rw [H,sub_self]
  have ha:=congrArg (MvPolynomial.eval x) he
  rw [map_pow,map_neg,heval,neg_zero] at ha
  have ha0:=sq_eq_zero_iff.mp ha
  have H:=congrArg (MvPolynomial.pderiv i) he
  have hD: MvPolynomial.eval x (MvPolynomial.pderiv i (sphereComplexPoly n))=2 := by
    unfold sphereComplexPoly
    simp only [map_sub,MvPolynomial.pderiv_pow,map_sum,MvPolynomial.pderiv_one,sub_zero]
    simp only [map_mul,map_pow,map_natCast,MvPolynomial.eval_X,MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hj;simp [hj,Ne.symm hj]
    · simp
  rw [MvPolynomial.pderiv_pow,map_neg] at H
  have H':=congrArg (MvPolynomial.eval x) H
  simp [map_mul,map_pow,ha0,hD] at H'

theorem sphereComplexPoly_prime {n:ℕ} (hn:0<n):
    Prime (sphereComplexPoly (n+1)) := by
  let e:=MvPolynomial.finSuccEquiv ℂ n
  have he:e (sphereComplexPoly (n+1))=Polynomial.X^2+Polynomial.C (sphereComplexPoly n):=by
    unfold sphereComplexPoly
    rw [Fin.sum_univ_succ]
    simp only [map_sub,map_add,map_sum,map_pow,map_one,e,MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ]
    simp only [←map_pow,←map_sum,←Polynomial.C_1,←map_sub]
    simp [MvPolynomial.C_1,sub_eq_add_neg,add_comm]
    ring
  apply (MulEquiv.irreducible_iff e).mp _ |>.prime
  rw [he]
  exact monic_quadratic_irreducible_of_nonsquare _ (sphere_equation_nonsquare hn)

def paraboloidComplexPoly (n:ℕ):CoordRing (n+1):=
  MvPolynomial.X (Fin.last n)-∑ i:Fin n,MvPolynomial.X i.castSucc^2

theorem paraboloidComplexPoly_eval (n:ℕ) (x:ComplexCoords (n+1)):
    MvPolynomial.eval x (paraboloidComplexPoly n)=x (Fin.last n)-∑ i:Fin n,(x i.castSucc)^2:=by
  simp [paraboloidComplexPoly]

theorem paraboloidComplexPoly_prime (n:ℕ):Prime (paraboloidComplexPoly n) := by
  let e:=MvPolynomial.renameEquiv ℂ (Fin.revPerm (n:=n+1))
  let f:=MvPolynomial.finSuccEquiv ℂ n
  have hfe:f (e (paraboloidComplexPoly n))=Polynomial.X-Polynomial.C (∑ i:Fin n,MvPolynomial.X i.rev^2):=by
    unfold paraboloidComplexPoly
    simp only [map_sub,map_sum,map_pow,e,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
      Fin.revPerm_apply,Fin.rev_last,Fin.rev_castSucc]
    simp only [f,MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ,←map_pow,←map_sum]
  have hp:Prime (f (e (paraboloidComplexPoly n))) := by
    rw [hfe]
    exact Polynomial.prime_X_sub_C _
  exact (MulEquiv.prime_iff e).mp ((MulEquiv.prime_iff f).mp hp)

theorem prime_hypersurface_projective_budget {n B:ℕ} {V:Set (ComplexCoords (n+1))}
    {p:CoordRing (n+1)} (hp:Prime p) (he:V={x|MvPolynomial.eval x p=0})
    (hB:1≤B) (hdegree:ProjectiveDegreeLE V n B) : ProjectiveIrredBudget n B V := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  have hI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hVI:V=zeroLocus I:=by
    rw [he,show I=Ideal.span {p} by rfl,zeroLocus_span]
    ext x
    simp
  have hVvan:vanishingIdeal V=I:=by
    rw [hVI]
    letI:I.IsPrime:=hI
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  refine ⟨⟨hVI.symm ▸ actual_zeroLocus_algebraic _,hVvan.symm ▸ hI⟩,?_,hB,hdegree⟩
  change ringKrullDim (CoordRing (n+1)⧸vanishingIdeal V)=_
  rw [hVvan]
  exact prime_hypersurface_dim hp

/-- Actual single irreducible sphere and elliptic paraboloid of
dimension n and genuine generic projective degree at most two. -/
theorem complexUnitSphere_projective_budget (n:ℕ) (hn:0<n):
    ProjectiveIrredBudget n 2 (complexUnitSphere (n+1)) := by
  apply prime_hypersurface_projective_budget (sphereComplexPoly_prime hn) _ (by decide)
    (unitSphere_projective_degree_le_two n)
  ext x
  simp [complexUnitSphere,sphereComplexPoly_eval,sub_eq_zero]

theorem complexEllipticParaboloid_projective_budget (n:ℕ) (hn:0<n):
    ProjectiveIrredBudget n 2 (complexEllipticParaboloid n) := by
  apply prime_hypersurface_projective_budget (paraboloidComplexPoly_prime n) _ (by decide)
    (ellipticParaboloid_projective_degree_le_two n (by omega))
  ext x
  simp [complexEllipticParaboloid,paraboloidComplexPoly_eval,sub_eq_zero]

theorem complexUnitSphere_realPart (n:ℕ):realPart (complexUnitSphere n)=unitSphere n := by
  ext x
  change (∑ i:Fin n,(x i:ℂ)^2)=1 ↔ (∑ i:Fin n,(x i)^2)=1
  norm_cast

theorem complexEllipticParaboloid_realPart (n:ℕ):realPart (complexEllipticParaboloid n)=ellipticParaboloid n := by
  ext x
  change (x (Fin.last n):ℂ)=∑ i:Fin n,(x i.castSucc:ℂ)^2 ↔ x (Fin.last n)=∑ i:Fin n,(x i.castSucc)^2
  norm_cast

theorem projectiveIrred_to_variety {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:ProjectiveIrredBudget k B V):
    ProjectiveVarietyBudget k B V := by
  refine ⟨1,fun _=>V,fun _=>k,fun _=>B,?_,fun i=>⟨le_rfl,hV⟩,?_⟩
  · rw [Set.iUnion_const]
  · simp

theorem actual_sphere_projective_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=R163_V10_theorem_1_1_log (n+1) n 2 hn (by decide)
  let V:=complexUnitSphere (n+1)
  have hV:ProjectiveVarietyBudget n 2 V:=projectiveIrred_to_variety (complexUnitSphere_projective_budget n (by omega))
  have he:realPart V=unitSphere (n+1):=complexUnitSphere_realPart _
  exact ⟨C,L,hC,hL,fun A hA=> H V hV (he.symm ▸ unitSphere_no_real_line _) A (he.symm ▸ hA)⟩

theorem actual_paraboloid_projective_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=R163_V10_theorem_1_1_log (n+1) n 2 hn (by decide)
  let V:=complexEllipticParaboloid n
  have hV:ProjectiveVarietyBudget n 2 V:=projectiveIrred_to_variety (complexEllipticParaboloid_projective_budget n (by omega))
  have he:realPart V=ellipticParaboloid n:=complexEllipticParaboloid_realPart _
  exact ⟨C,L,hC,hL,fun A hA=> H V hV (he.symm ▸ ellipticParaboloid_no_real_line _) A (he.symm ▸ hA)⟩


end
end R163.Actual
