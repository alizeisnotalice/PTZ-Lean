import R407.ActualMatrixUnits
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1000000

section Conjugation
variable {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
variable (U:H≃ₗᵢ[ℂ]K)

lemma conjugate_centralizer (S:Set (H→L[ℂ]H)) :
    conjugateOperator U '' Set.centralizer S =
      Set.centralizer (conjugateOperator U '' S) := by
  ext B
  constructor
  · rintro ⟨A,hA,rfl⟩
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨X,hX,rfl⟩
    change (conjugateOperator U X).comp (conjugateOperator U A)=
      (conjugateOperator U A).comp (conjugateOperator U X)
    rw [←conjugate_comp,←conjugate_comp]
    exact congrArg (conjugateOperator U) ((Set.mem_centralizer_iff.mp hA) X hX)
  · intro hB
    refine ⟨conjugateOperator U.symm B,?_,conjugate_symm U B⟩
    apply Set.mem_centralizer_iff.mpr
    intro X hX
    apply conjugate_injective U
    change conjugateOperator U (X.comp (conjugateOperator U.symm B))=
      conjugateOperator U ((conjugateOperator U.symm B).comp X)
    rw [conjugate_comp,conjugate_comp,conjugate_symm]
    exact (Set.mem_centralizer_iff.mp hB) _ (mem_image_of_mem _ hX)

end Conjugation

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma orbitShift_one : orbitShiftOp D hD (1:Γ)=1 := by
  ext f
  filter_upwards [orbitShiftOp_ae D hD (1:Γ) f] with p hp
  change orbitShiftOp D hD (1:Γ) f p=f p
  rw [hp]
  simp [orbitShiftMap]

lemma orbitChar_zero : orbitDiagonalCharacter ρ D 0=1 := by
  ext f
  filter_upwards [orbitDiagonalCharacter_ae ρ D 0 f] with p hp
  change orbitDiagonalCharacter ρ D 0 f p=f p
  rw [hp]
  simp [matChar,matPairing]

def orbitRegularSet : Set (orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) :=
  Set.range (fun p:RealMat d×Γ=>(orbitDiagonalCharacter ρ D p.1).comp (orbitShiftOp D hD p.2))

include hDX hU hdis
/-- Commutant equality of the genuine transformed regular generators with
the scalar multiplication times finite matrix units generating the spatial
tensor-product von Neumann algebra. All multiplicities remain on r. -/
theorem actual_orbit_centralizer_eq :
    Set.centralizer (orbitRegularSet ρ D hD)=
      Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  ext T
  constructor
  · intro hT
    have hchar (v:RealMat d) : T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T := by
      have h := (Set.mem_centralizer_iff.mp hT) _ ⟨(v,1),rfl⟩
      change ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD 1)).comp T =
        T.comp ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD 1)) at h
      rw [orbitShift_one D hD] at h
      change (orbitDiagonalCharacter ρ D v * 1) * T=T*(orbitDiagonalCharacter ρ D v * 1) at h
      simpa only [mul_one] using h.symm
    have hshift (g:Γ) : T.comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp T := by
      have h := (Set.mem_centralizer_iff.mp hT) _ ⟨(0,g),rfl⟩
      change ((orbitDiagonalCharacter ρ D 0).comp (orbitShiftOp D hD g)).comp T =
        T.comp ((orbitDiagonalCharacter ρ D 0).comp (orbitShiftOp D hD g)) at h
      rw [orbitChar_zero ρ D] at h
      change (1 * orbitShiftOp D hD g) * T=T*(1 * orbitShiftOp D hD g) at h
      simpa only [one_mul] using h.symm
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨a,ha,C,hC0,hC,t,s,rfl⟩
    have hDg:=orbit_characters_generate_diagonals ρ D hD hDX hU hdis T hchar
      (weightedCorner D a t) (weightedCorner_measurable D a ha t) hC0 (weightedCorner_bound D a hC0 hC t)
    change (orbitMatrixUnit D hD a ha hC0 hC t s).comp T=T.comp (orbitMatrixUnit D hD a ha hC0 hC t s)
    unfold orbitMatrixUnit
    rw [ContinuousLinearMap.comp_assoc,←hshift,←ContinuousLinearMap.comp_assoc,←hDg,
      ContinuousLinearMap.comp_assoc]
  · intro hT
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨⟨v,g⟩,rfl⟩
    have hDg:=tensor_commutes_diagonal D hD T hT (matChar v ∘ orbitBase ρ D)
      ((matChar_cont v).measurable.comp (orbitBase_measurable ρ D)) (by norm_num:0≤(1:ℝ)) (fun p=>(matChar_norm v _).le)
    have hS:=tensor_commutes_shift D hD T hT g
    change T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T at hDg
    change ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g)).comp T=
      T.comp ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g))
    rw [ContinuousLinearMap.comp_assoc,←hS,←ContinuousLinearMap.comp_assoc,←hDg,
      ContinuousLinearMap.comp_assoc]

lemma actual_conjugateRegular_range :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
       Set.range (regularOp (actualHaar ρ))=orbitRegularSet ρ D hD := by
  ext A
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    have h:actualGPair ρ (actualGCoords ρ g).1 (actualGCoords ρ g).2=g :=
      (actualGCoords ρ).symm_apply_apply g
    refine ⟨actualGCoords ρ g,?_⟩
    change (orbitDiagonalCharacter ρ D (actualGCoords ρ g).1).comp (orbitShiftOp D hD (actualGCoords ρ g).2)=_
    rw [←conjugateRegular_eq ρ D hD hDX hU hdis,h]
  · rintro ⟨⟨v,g⟩,rfl⟩
    exact ⟨_,⟨actualGPair ρ v g,rfl⟩,conjugateRegular_eq ρ D hD hDX hU hdis v g⟩

/-- Genuine spatial algebra realization as a double commutant of all
multiplication operators on D tensor the true countable matrix units,
acting trivially on the extra representation multiplicity. -/
theorem actual_VN_tensor_bicommutant :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
      (actualAmbientVN ρ:Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) =
      Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  change conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
    (haarVNStarAlg (actualHaar ρ):Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) = _
  rw [haarVNStarAlg_carrier,conjugate_centralizer,conjugate_centralizer,
    actual_conjugateRegular_range ρ D hD hDX hU hdis,actual_orbit_centralizer_eq ρ D hD hDX hU hdis]

omit hDX hU hdis in
theorem actual_VN_tensor_realization (hρ:Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃(D:Set (RealMat d))(hD:MeasurableSet D),
      D⊆nonsingular d ∧ 0<(volume:Measure (RealMat d)) D ∧
      ∃U:HaarHilbert (actualHaar ρ)≃ₗᵢ[ℂ]orbitHilbert (Γ:=Γ) D,
        conjugateOperator U ''
          (actualAmbientVN ρ:Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) =
          Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩:=actual_dual_domain_exists ρ hρ
  exact ⟨D,hD,hDX,hpos,actualOrbitHilbertEquiv ρ D hD hDX hU hdis,
    actual_VN_tensor_bicommutant ρ D hD hDX hU hdis⟩

end
end R407
