import R163.ActualProjectiveCurveBezout

/-! The degree-two upper bound for the concrete quadrics is sharp:
a genuine irreducible variety of projective degree at most one is
defined by affine-linear equations, so two distinct real points force
a full real line. The exact source quadrics are line-free and each has
two explicit distinct real points. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000

theorem projective_degree_not_le_one_linefree {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hl:¬ContainsRealLine (realPart V))
    {x y:RealCoords n} (hx:x∈realPart V) (hy:y∈realPart V) (hxy:x≠y):
    ¬ProjectiveDegreeLE V k 1 := by
  intro hB
  obtain ⟨m,P,hP,hPd⟩:=actual_projective_lowDegree_equations hV hd hB
  apply hl
  refine ⟨x,y-x,(sub_ne_zero.mpr (Ne.symm hxy)),?_⟩
  intro t
  change realEmbed (x+t • (y-x))∈V
  rw [←hP]
  intro i
  let q:=linePoly (realEmbed x) (realEmbed (y-x)) (P i)
  have hqdeg:q.natDegree≤1:=(linePoly_degree_le _ _ _).trans (hPd i)
  have h0:q.eval 0=0:=by
    rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,zero_smul,add_zero]
    have H:realEmbed x∈systemZeros P:=hP.symm ▸ hx
    exact H i
  have h1:q.eval 1=0:=by
    rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,one_smul]
    have he:realEmbed x+realEmbed (y-x)=realEmbed y:=by
      funext j;simp [realEmbed,Pi.add_apply,Pi.sub_apply]
    rw [he]
    have H:realEmbed y∈systemZeros P:=hP.symm ▸ hy
    exact H i
  have hq:q=0:=by
    obtain ⟨a,b,he⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one hqdeg
    rw [he] at h0 h1
    simp at h0 h1
    have ha:a=0:=by simpa [h0] using h1
    simp [he,ha,h0]
  have H:=congrArg (Polynomial.eval (t:ℂ)) hq
  rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,Polynomial.eval_zero] at H
  have he:realEmbed x+(t:ℂ) • realEmbed (y-x)=realEmbed (x+t • (y-x)):=by
    funext j;simp [realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rwa [he] at H

theorem complexUnitSphere_projective_degree_exact_two (n:ℕ) (hn:0<n):
    ProjectiveDegreeLE (complexUnitSphere (n+1)) n 2 ∧¬ProjectiveDegreeLE (complexUnitSphere (n+1)) n 1 := by
  have hV:=complexUnitSphere_projective_budget n hn
  refine ⟨hV.2.2.2,?_⟩
  let x:RealCoords (n+1):=Pi.single (0:Fin (n+1)) (1:ℝ)
  let y:RealCoords (n+1):= -x
  have hx:x∈unitSphere (n+1):=by simp [unitSphere,x,Pi.single_apply,ite_pow]
  have hy:y∈unitSphere (n+1):=by simpa [unitSphere,y,Pi.neg_apply,neg_sq] using hx
  have hxy:x≠y:=by
    intro h
    have H:=congrFun h 0
    norm_num [x,y] at H
  have he:=complexUnitSphere_realPart (n+1)
  exact projective_degree_not_le_one_linefree hV.1 hV.2.1 (he.symm ▸ unitSphere_no_real_line _)
    (he.symm ▸ hx) (he.symm ▸ hy) hxy

theorem complexEllipticParaboloid_projective_degree_exact_two (n:ℕ) (hn:0<n):
    ProjectiveDegreeLE (complexEllipticParaboloid n) n 2∧¬ProjectiveDegreeLE (complexEllipticParaboloid n) n 1 := by
  have hV:=complexEllipticParaboloid_projective_budget n hn
  refine ⟨hV.2.2.2,?_⟩
  let x:RealCoords (n+1):=0
  let i:Fin n:=⟨0,hn⟩
  let y:RealCoords (n+1):=Fin.snoc (Pi.single i (1:ℝ)) 1
  have hx:x∈ellipticParaboloid n:=by simp [ellipticParaboloid,x]
  have hy:y∈ellipticParaboloid n:=by simp [ellipticParaboloid,y,Pi.single_apply,ite_pow]
  have hxy:x≠y:=by
    intro h
    have H:=congrFun h (Fin.last n)
    norm_num [x,y] at H
  have he:=complexEllipticParaboloid_realPart n
  exact projective_degree_not_le_one_linefree hV.1 hV.2.1 (he.symm ▸ ellipticParaboloid_no_real_line _)
    (he.symm ▸ hx) (he.symm ▸ hy) hxy

end
end R163.Actual
