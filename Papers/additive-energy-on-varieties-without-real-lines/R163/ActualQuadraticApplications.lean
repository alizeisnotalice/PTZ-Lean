import R163.ActualProjectiveMain

/-! Actual spherical and elliptic-paraboloid consequences of the main
energy theorem, without imposing the dimension/degree bound as a
hypothesis on these concrete sets. A polynomial-in-dimension fixed
budget suffices for the original uniform-in-A applications. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem affine_univ_budget (n:ℕ):IrredBudget n 1 (univ:Set (ComplexCoords n)) := by
  refine ⟨⟨?_,?_⟩,?_,le_rfl,?_⟩
  · rw [show IsAlgebraic (univ:Set (ComplexCoords n)) ↔ (univ:Set (ComplexCoords n))=zeroLocus (vanishingIdeal univ) from Iff.rfl,
      actual_vanishingIdeal_univ,MvPolynomial.zeroLocus_bot]
    rfl
  · rw [actual_vanishingIdeal_univ]
    exact Ideal.bot_prime
  · change ringKrullDim (CoordRing n⧸vanishingIdeal (univ:Set (ComplexCoords n)))=_
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
  · intro L z hf
    apply (Set.ncard_le_one hf).mpr
    intro x hx y hy
    by_contra hne
    let f (t:ℂ):ComplexCoords n:=x+t • (y-x)
    have hfi:Function.Injective f:=by
      intro a b hab
      have H:a • (y-x)=b • (y-x):=add_left_cancel hab
      exact smul_left_injective ℂ (by simpa [sub_eq_zero,eq_comm] using hne) H
    have hfSub:f '' (univ:Set ℂ)⊆(univ:Set (ComplexCoords n))∩L⁻¹'{z}:=by
      rintro _ ⟨r,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      change L (f r)=z
      have hx':L x=z:=hx.2
      have hy':L y=z:=hy.2
      simp [f,map_add,map_smul,map_sub,hx',hy']
    exact ((Set.infinite_univ.image hfi.injOn).mono hfSub) hf

theorem real_identity_projection (n:ℕ):
    realMatrixProjection (fun i j:Fin n=>if j=i then 1 else 0)=LinearMap.id := by
  apply LinearMap.ext
  intro x;funext i
  change (∑ j:Fin n,(if j=i then (1:ℝ) else 0)*x j)=x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

/-- General actual fixed-degree hypersurface budget for real polynomial q,
as an immediate geometric application of the previously proved pure wall
degree receiver starting at the full affine space. -/
theorem real_polynomial_hypersurface_budget {n D:ℕ} (q:MvPolynomial (Fin (n+1)) ℝ)
    (hq:q≠0) (hD:1≤D) (hqD:q.totalDegree≤D):
    ∃ V:Set (ComplexCoords (n+1)),VarietyBudget n (D^(4^(n+1)-1)) V∧
      realPart V={x | MvPolynomial.eval x q=0} := by
  let M:Fin (n+1) → RealCoords (n+1):=fun i j=>if j=i then 1 else 0
  let V0:Set (ComplexCoords (n+1)):=univ
  let g:=Ideal.Quotient.mkₐ ℂ (vanishingIdeal V0)
  have hgi:Function.Injective g:=((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ _)).1
  have hgin:g.IsIntegral:=isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)):=by
    intro i
    rw [show realLinearForm (M i)=MvPolynomial.X i from realLinearForm_basis i]
    rfl
  let V:=actualWall V0 (complexMatrixProjection M) q
  refine ⟨V,?_,?_⟩
  · simpa only [one_mul] using (actual_wall_coarse_budget (affine_univ_budget (n+1)) (by omega) hD g M hgi hgin hg q hq hqD)
  · change realPart (actualWall V0 (complexMatrixProjection M) q)=_
    rw [actualWall_realPart (realMatrixProjection M).toContinuousLinearMap _ (matrixProjection_real_compatible M) q]
    ext x
    change realEmbed x∈V0 ∧ MvPolynomial.eval (realMatrixProjection M x) q=0 ↔ MvPolynomial.eval x q=0
    rw [real_identity_projection]
    simp [V0]

def unitSpherePoly (n:ℕ):MvPolynomial (Fin n) ℝ :=
  (∑ i:Fin n,MvPolynomial.X i ^ 2)-1

theorem unitSpherePoly_ne_zero (n:ℕ):unitSpherePoly n≠0 := by
  intro h
  have H:=congrArg (MvPolynomial.eval (fun _:Fin n=>(0:ℝ))) h
  simp [unitSpherePoly] at H

theorem unitSpherePoly_degree_le (n:ℕ):(unitSpherePoly n).totalDegree≤2 := by
  unfold unitSpherePoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact totalDegree_finsetSum_le (fun i _=>(totalDegree_pow _ _).trans (by simp))
  · simp

theorem unitSpherePoly_real (n:ℕ):{x | MvPolynomial.eval x (unitSpherePoly n)=0}=unitSphere n := by
  ext x
  simp [unitSpherePoly,unitSphere,sub_eq_zero]

def ellipticParaboloidPoly (n:ℕ):MvPolynomial (Fin (n+1)) ℝ :=
  MvPolynomial.X (Fin.last n)-(∑ i:Fin n,MvPolynomial.X i.castSucc ^ 2)

theorem ellipticParaboloidPoly_ne_zero (n:ℕ):ellipticParaboloidPoly n≠0 := by
  classical
  intro h
  let x:Fin (n+1) → ℝ:=fun j=>if j=Fin.last n then 1 else 0
  have H:=congrArg (MvPolynomial.eval x) h
  have hx:∀ i:Fin n,x i.castSucc=0:=by
    intro i
    simp [x,Fin.castSucc_ne_last]
  simp [ellipticParaboloidPoly,x,hx,Fin.castSucc_ne_last] at H

theorem ellipticParaboloidPoly_degree_le (n:ℕ):(ellipticParaboloidPoly n).totalDegree≤2 := by
  unfold ellipticParaboloidPoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · simp
  · exact totalDegree_finsetSum_le (fun i _=>(totalDegree_pow _ _).trans (by simp))

theorem ellipticParaboloidPoly_real (n:ℕ):{x | MvPolynomial.eval x (ellipticParaboloidPoly n)=0}=ellipticParaboloid n := by
  ext x
  simp [ellipticParaboloidPoly,ellipticParaboloid,sub_eq_zero]

theorem actual_unitSphere_energy_eps (n:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C>0,∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n+ε) := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (unitSpherePoly (n+1)) (unitSpherePoly_ne_zero _) (by decide:1≤2) (unitSpherePoly_degree_le _)
  rw [unitSpherePoly_real] at hS
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional (n+1) n ε hε
  let B:ℕ:=2^(4^(n+1)-1)
  refine ⟨C*(B:ℝ)^L,by positivity,?_⟩
  intro A hA
  exact H B (Nat.one_le_pow _ _ (by decide)) V hV (hS.symm ▸ unitSphere_no_real_line _) A (hS.symm ▸ hA)

theorem actual_unitSphere_energy_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
        (addEnergy A:ℝ)≤C*(A.card:ℝ)^R163.PolyWall.exponent n*(Real.log (2+A.card))^L := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (unitSpherePoly (n+1)) (unitSpherePoly_ne_zero _) (by decide:1≤2) (unitSpherePoly_degree_le _)
  rw [unitSpherePoly_real] at hS
  let B:ℕ:=2^(4^(n+1)-1)
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional (n+1) n B hn (Nat.one_le_pow _ _ (by decide))
  exact ⟨C,L,hC,hL,fun A hA=>H V hV (hS.symm ▸ unitSphere_no_real_line _) A (hS.symm ▸ hA)⟩

theorem actual_ellipticParaboloid_energy_eps (n:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C>0,∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n+ε) := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (ellipticParaboloidPoly n) (ellipticParaboloidPoly_ne_zero _) (by decide:1≤2) (ellipticParaboloidPoly_degree_le _)
  rw [ellipticParaboloidPoly_real] at hS
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional (n+1) n ε hε
  let B:ℕ:=2^(4^(n+1)-1)
  refine ⟨C*(B:ℝ)^L,by positivity,?_⟩
  intro A hA
  exact H B (Nat.one_le_pow _ _ (by decide)) V hV (hS.symm ▸ ellipticParaboloid_no_real_line _) A (hS.symm ▸ hA)

theorem actual_ellipticParaboloid_energy_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
        (addEnergy A:ℝ)≤C*(A.card:ℝ)^R163.PolyWall.exponent n*(Real.log (2+A.card))^L := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (ellipticParaboloidPoly n) (ellipticParaboloidPoly_ne_zero _) (by decide:1≤2) (ellipticParaboloidPoly_degree_le _)
  rw [ellipticParaboloidPoly_real] at hS
  let B:ℕ:=2^(4^(n+1)-1)
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional (n+1) n B hn (Nat.one_le_pow _ _ (by decide))
  exact ⟨C,L,hC,hL,fun A hA=>H V hV (hS.symm ▸ ellipticParaboloid_no_real_line _) A (hS.symm ▸ hA)⟩

end
end R163.Actual
