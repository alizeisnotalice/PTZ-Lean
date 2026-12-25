import R407.DualAction

/-! Lebesgue invariance and null singular locus in the actual full matrix space. -/
namespace R407
open MeasureTheory Matrix Finset Set
open scoped ENNReal
noncomputable section

abbrev RealMat (d : ℕ) := Fin d → Fin d → ℝ

lemma continuous_det_mat (d : ℕ) : Continuous (fun A : RealMat d => Matrix.det A) := by
  unfold Matrix.det
  fun_prop

def rmatMul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A*B

lemma continuous_col_mul (d : ℕ) (A : RealMat d) :
    Continuous (fun B : RealMat d => (rmatMul A B : RealMat d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : RealMat d => ∑ k : Fin d, A i k * B k j)
  fun_prop

lemma continuous_row_mul (d : ℕ) (A : RealMat d) :
    Continuous (fun B : RealMat d => (rmatMul B A : RealMat d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : RealMat d => ∑ k : Fin d, B i k * A k j)
  fun_prop

lemma measurableSet_det_ne (d : ℕ) : MeasurableSet {A : RealMat d | Matrix.det A≠0} :=
  (measurableSet_eq_fun (continuous_det_mat d).measurable measurable_const).compl

lemma row_tail_ae {n : ℕ} (P : (Fin n → Fin n → ℝ) → Prop)
    (hp : MeasurableSet {A | P A}) (h : ∀ᵐ A ∂(volume : Measure (RealMat n)), P A) :
    ∀ᵐ B ∂(volume : Measure (Fin n → Fin (n+1) → ℝ)), P (fun i j => B i j.succ) := by
  let L : (Fin n → Fin (n+1) → ℝ) →ₗ[ℝ] RealMat n :=
    { toFun := fun B i j => B i j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro A
    exact ⟨fun i => Fin.cons 0 (A i),by ext i j; rfl⟩
  exact (ae_comp_linearMap_mem_iff L volume volume hsurj hp).mpr h

/-- Singular matrices have Lebesgue measure zero.  Induct on the dimension,
using the bottom-right minor and the nonzero linear determinant in the first row. -/
theorem ae_det_ne_zero : ∀ d : ℕ, ∀ᵐ A ∂(volume : Measure (RealMat d)), Matrix.det A≠0 := by
  intro d
  induction d with
  | zero => exact Filter.Eventually.of_forall (fun A => by simp)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin (n+1) → ℝ) 0
    have he : MeasurePreserving e volume
        ((volume : Measure (Fin (n+1) → ℝ)).prod
          (volume : Measure (Fin n → Fin (n+1) → ℝ))) := by
      simpa only [volume_pi] using measurePreserving_piFinSuccAbove
        (fun _ : Fin (n+1) => (volume : Measure (Fin (n+1) → ℝ))) 0
    let p : ((Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ)) → Prop :=
      fun z => Matrix.det (Fin.cons z.1 z.2 : RealMat (n+1))≠0
    have hm : MeasurableSet {z | p z} := by
      have hcont : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ) =>
        (Fin.cons z.1 z.2 : RealMat (n+1))) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ) => z.1))
        · simp only [Fin.cons_succ]; fun_prop
      exact (measurableSet_eq_fun ((continuous_det_mat (n+1)).comp hcont).measurable measurable_const).compl
    have hprod : ∀ᵐ z ∂((volume : Measure (Fin (n+1) → ℝ)).prod
        (volume : Measure (Fin n → Fin (n+1) → ℝ))), p z := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply (Measure.ae_ae_comm hm).mpr
      filter_upwards [row_tail_ae (fun A : RealMat n => Matrix.det A≠0) (measurableSet_det_ne n) ih] with B hB
      let L := (Matrix.detRowAlternating (n:=Fin (n+1)) (R:=ℝ)).toMultilinearMap.toLinearMap (Fin.cons 0 B) 0
      have hL (r : Fin (n+1) → ℝ) : L r = Matrix.det (Fin.cons r B : RealMat (n+1)) := by
        dsimp only [L]
        rw [MultilinearMap.toLinearMap_apply]
        change Matrix.det (Function.update (Fin.cons 0 B) 0 r) = Matrix.det (Fin.cons r B : RealMat (n+1))
        apply congrArg Matrix.det
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp
        · simp [Fin.succ_ne_zero]
      have hLn : L ≠ 0 := by
        intro h
        have hh := hL (Pi.single 0 1)
        rw [h,LinearMap.zero_apply,Matrix.det_succ_row_zero,Fin.sum_univ_succ] at hh
        simp [Fin.cons_zero,Fin.zero_succAbove,Matrix.submatrix] at hh
        exact hB hh.symm
      have hk : (volume : Measure (Fin (n+1) → ℝ)) (LinearMap.ker L) = 0 :=
        Measure.addHaar_submodule volume _ (fun h => hLn (LinearMap.ker_eq_top.mp h))
      have hAE : ∀ᵐ r ∂(volume : Measure (Fin (n+1) → ℝ)), L r≠0 := by
        rwa [ae_iff,show {a | ¬L a≠0}=(LinearMap.ker L : Set (Fin (n+1) → ℝ)) by ext a; simp]
      filter_upwards [hAE] with r hr
      change Matrix.det (Fin.cons r B : RealMat (n+1)) ≠ 0
      rwa [← hL r]
    have hh := he.quasiMeasurePreserving.ae hprod
    filter_upwards [hh] with A hA
    have hEq : (Fin.cons (e A).1 (e A).2 : RealMat (n+1)) = A := by
      ext i j
      refine Fin.cases ?_ (fun k=>?_) i
      · simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply]
      · simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply,Fin.zero_succAbove,Fin.tail]
    change Matrix.det (Fin.cons (e A).1 (e A).2 : RealMat (n+1)) ≠ 0 at hA
    simpa only [hEq] using hA

end
end R407
