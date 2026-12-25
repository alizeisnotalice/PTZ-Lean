import R407.ActualDisintegration
namespace R407
open MeasureTheory Matrix Set Function
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ]

def dualRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) : Γ →* SpecialLinearGroup (Fin d) ℝ where
  toFun g := ⟨(ρ g⁻¹).valᵀ, by rw [Matrix.det_transpose]; exact (ρ _).prop⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    simp [_root_.mul_inv_rev,Matrix.transpose_mul]

lemma dualRep_injective (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (hρ:Injective ρ) :
    Injective (dualRep ρ) := by
  intro g h he
  have he' := congrArg (fun x:SpecialLinearGroup (Fin d) ℝ=>x.valᵀ) he
  change (ρ g⁻¹).valᵀᵀ=(ρ h⁻¹).valᵀᵀ at he'
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose] at he'
  exact inv_injective (hρ (Subtype.ext he'))

lemma dualRep_range (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) :
    Set.range (matRep (dualRep ρ)) = (transposition d) '' Set.range (matRep ρ) := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨matRep ρ g⁻¹,mem_range_self _,rfl⟩
  · rintro ⟨y,⟨g,rfl⟩,rfl⟩
    refine ⟨g⁻¹,?_⟩
    change (fun i j => (ρ (g⁻¹)⁻¹).val j i) = fun i j => (ρ g).val j i
    rw [inv_inv]

lemma dualRep_discrete (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    DiscreteTopology (Set.range (matRep (dualRep ρ))) := by
  rw [dualRep_range]
  exact ((transposition d).toContinuousLinearEquiv.toHomeomorph.image (Set.range (matRep ρ))).discreteTopology

lemma dualRep_act_eq (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) :
    matrixAction (dualRep ρ) g x = (fun i j => betaAct (ρ g) x i j) := by
  unfold matrixAction
  change (fun i j => rmatMul (ρ g⁻¹).valᵀ x i j) = fun i j => rmatMul ((ρ g)⁻¹).valᵀ x i j
  rw [map_inv]

/-- Actual dual full-measure fundamental domain and disintegration for
all closed discrete determinant-one matrix groups. -/
theorem actual_dual_domain_exists (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d), MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume : Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,(fun i j=>betaAct (ρ p.2) p.1.val i j)=x) ∧
      ∀ h:RealMat d → ℝ≥0∞, Measurable h →
        ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (fun i j=>betaAct (ρ g) x i j) ∂volume := by
  letI := dualRep_discrete ρ
  simpa only [dualRep_act_eq] using actual_domain_exists (dualRep ρ) (dualRep_injective ρ hρ)

end
end R407
