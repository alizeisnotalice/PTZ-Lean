import R407.ActualSelector
namespace R407
open MeasureTheory Matrix Set Function
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Γ : Type*} [Group Γ]

def matRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) : RealMat d :=
  fun i j => (ρ g).val i j

def matrixAction (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) : RealMat d :=
  fun i j => alphaAct (ρ g) x i j

def rmatInv (A:Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A⁻¹

def nonsingular (d:ℕ) : Set (RealMat d) := {A | Matrix.det A ≠ 0}

lemma matrixAction_one (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (x:RealMat d) :
    matrixAction ρ 1 x=x := by
  unfold matrixAction
  rw [map_one]
  exact alphaAct_one x

lemma matrixAction_mul (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g h:Γ) (x:RealMat d) :
    matrixAction ρ (g*h) x=matrixAction ρ g (matrixAction ρ h x) := by
  unfold matrixAction
  rw [map_mul]
  exact alphaAct_mul _ _ _

lemma matrixAction_cont (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    Continuous (matrixAction ρ g) :=
  continuous_col_mul d (ρ g).val

lemma matrixAction_measurePreserving (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    MeasurePreserving (matrixAction ρ g) volume volume :=
  alphaAct_measurePreserving (ρ g)

lemma matrixAction_det (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) :
    Matrix.det (matrixAction ρ g x)=Matrix.det x := by
  change Matrix.det (rmatMul (ρ g).val x)=_
  rw [rmatMul,Matrix.det_mul,(ρ g).prop,one_mul]

lemma matrixAction_free (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (hρ:Injective ρ)
    {x:RealMat d} (hx:x ∈ nonsingular d) {g:Γ} (h:matrixAction ρ g x=x) : g = 1 := by
  apply hρ
  rw [map_one]
  apply Subtype.ext
  change (ρ g).val=1
  have hunit : IsUnit (Matrix.det x) := isUnit_iff_ne_zero.mpr hx
  have he := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ=>rmatMul A (rmatInv x)) h
  change rmatMul (rmatMul (ρ g).val x) (rmatInv x) = rmatMul x (rmatInv x) at he
  simp only [rmatMul,rmatInv] at he
  rwa [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hunit,Matrix.mul_one] at he

lemma matrixAction_measEmbedding (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    MeasurableEmbedding (matrixAction ρ g) := by
  apply MeasurableEmbedding.of_measurable_inverse (matrixAction_cont ρ g).measurable
  · have hsurj:Surjective (matrixAction ρ g) := fun x=>⟨matrixAction ρ g⁻¹ x,by rw [← matrixAction_mul,mul_inv_cancel,matrixAction_one]⟩
    rw [hsurj.range_eq]
    exact MeasurableSet.univ
  · exact (matrixAction_cont ρ g⁻¹).measurable
  · intro x
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]

lemma continuous_rep_isolation (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))]
    (x:RealMat d) (hx:x ∈ nonsingular d) :
    ∃ U:Set (RealMat d), IsOpen U ∧ x ∈ U ∧ ∀g:Γ,g ≠ 1→matrixAction ρ g x ∉ U := by
  let e : Set.range (matRep ρ) := ⟨matRep ρ 1,mem_range_self 1⟩
  have hopen := isOpen_discrete ({e}:Set (Set.range (matRep ρ)))
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hopen
  have heV : matRep ρ 1∈V := by
    change e ∈ Subtype.val ⁻¹' V
    rw [he]; simp
  let U : Set (RealMat d) := (fun y : RealMat d => fun i j => rmatMul y (rmatInv x) i j) ⁻¹' V
  have hunit : IsUnit (Matrix.det x) := isUnit_iff_ne_zero.mpr hx
  have hback (g:Γ) : (fun i j=>rmatMul (matrixAction ρ g x) (rmatInv x) i j)=matRep ρ g := by
    change rmatMul (rmatMul (ρ g).val x) (rmatInv x) = (ρ g).val
    simp only [rmatMul,rmatInv]
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hunit,Matrix.mul_one]
  refine ⟨U,hV.preimage (continuous_row_mul d _),?_,?_⟩
  · change (fun i j=>rmatMul x (rmatInv x) i j) ∈ V
    rw [← hback 1,matrixAction_one] at heV
    exact heV
  · intro g hg h
    have hb : matRep ρ g∈V := by simpa [U,hback] using h
    let t : Set.range (matRep ρ) := ⟨matRep ρ g,mem_range_self g⟩
    have ht : t ∈ Subtype.val ⁻¹' V := hb
    rw [he,mem_singleton_iff] at ht
    apply hg
    apply hρ
    apply Subtype.ext
    exact congrArg (fun t : Set.range (matRep ρ) => t.val) ht

lemma countable_of_matRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] : Countable Γ := by
  haveI : Countable (Set.range (matRep ρ)) := countable_of_Lindelof_of_discrete
  apply Function.Injective.countable (f:=fun g:Γ=> (⟨matRep ρ g,mem_range_self g⟩:Set.range (matRep ρ)))
  intro g h he
  apply hρ
  apply Subtype.ext
  exact congrArg (fun t : Set.range (matRep ρ) => t.val) he

/-- No fundamental-domain structure hypothesis: the actual matrix action
admits a measurable transversal solely from the given discrete embedding. -/
theorem matrix_Borel_transversal (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      (∀ x ∈ nonsingular d,∃g:Γ,matrixAction ρ g x ∈ D) ∧
      ∀x ∈ D,∀g:Γ,matrixAction ρ g x ∈ D→ g = 1 := by
  letI := countable_of_matRep ρ hρ
  apply actual_Borel_transversal (matrixAction ρ) (matrixAction_one ρ) (matrixAction_mul ρ)
    (matrixAction_cont ρ) (nonsingular d) (measurableSet_det_ne d)
  · intro g x hx
    change Matrix.det (matrixAction ρ g x) ≠ 0
    rwa [matrixAction_det]
  · exact continuous_rep_isolation ρ hρ

end
end R407
