import Mathlib
import R256.Allocation
import R256.Orlicz

/-! Actual discrete variation and weighted spaces on a filtered probability space.
No variation estimate is assumed as a field of a structure. -/

namespace R256.Actual
open Set MeasureTheory Filter Finset
open scoped ENNReal BigOperators ProbabilityTheory

variable {H : Type*} [NormedAddCommGroup H]

def increment (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) (i : Fin n) : ℝ :=
  ‖m (π i.succ) - m (π i.castSucc)‖

noncomputable def rPartition (r : ℝ) (m : ℕ → H) {n : ℕ} (π : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ i, increment m π i ^ r) ^ (1/r))

noncomputable def variationR (r : ℝ) (m : ℕ → H) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ, if StrictMono π then rPartition r m π else 0

noncomputable def variationRUpTo (r : ℝ) (m : ℕ → H) (T : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ π : Fin (n+1) → ℕ,
    if StrictMono π ∧ ∀ i, π i ≤ T then rPartition r m π else 0

theorem rPartition_le_variationR (r : ℝ) (m : ℕ → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (hπ : StrictMono π) :
    rPartition r m π ≤ variationR r m := by
  unfold variationR
  apply le_iSup_of_le n
  apply le_iSup_of_le π
  simp [hπ]

theorem variationRUpTo_mono (r : ℝ) (m : ℕ → H) :
    Monotone (variationRUpTo r m) := by
  intro T U hTU
  unfold variationRUpTo
  refine iSup_le fun n => iSup_le fun π => ?_
  by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
  · have hπU : StrictMono π ∧ ∀ i, π i ≤ U := ⟨hπ.1, fun i => (hπ.2 i).trans hTU⟩
    simp only [hπ, if_true]
    apply le_iSup_of_le n
    apply le_iSup_of_le π
    simp [hπU]
  · simp [hπ]

theorem variationR_eq_iSup_trunc (r : ℝ) (m : ℕ → H) :
    variationR r m = ⨆ T, variationRUpTo r m T := by
  apply le_antisymm
  · unfold variationR
    refine iSup_le fun n => iSup_le fun π => ?_
    by_cases hπ : StrictMono π
    · let T := π (Fin.last n)
      have hbound (i : Fin (n+1)) : π i ≤ T := hπ.monotone (Fin.le_last i)
      have h : StrictMono π ∧ ∀ i, π i ≤ T := ⟨hπ, hbound⟩
      rw [if_pos hπ]
      have hle : rPartition r m π ≤ variationRUpTo r m T := by
        unfold variationRUpTo
        apply le_iSup_of_le n
        apply le_iSup_of_le π
        simp [h]
      exact hle.trans (le_iSup _ T)
    · simp [hπ]
  · refine iSup_le fun T => ?_
    unfold variationRUpTo
    refine iSup_le fun n => iSup_le fun π => ?_
    by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
    · simpa [hπ] using rPartition_le_variationR r m π hπ.1
    · simp [hπ]

section MeasurableVariation
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]

theorem measurable_rPartition (r : ℝ) (m : ℕ → Ω → H) {n : ℕ}
    (π : Fin (n+1) → ℕ) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => rPartition r (fun k => m k x) π) := by
  unfold rPartition increment
  fun_prop

theorem measurable_variationR (r : ℝ) (m : ℕ → Ω → H) (hm : ∀ k, Measurable (m k)) :
    Measurable (fun x => variationR r (fun k => m k x)) := by
  unfold variationR
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π
  · simpa [hπ] using measurable_rPartition r m π hm
  · simp [hπ]

theorem measurable_variationRUpTo (r : ℝ) (m : ℕ → Ω → H) (hm : ∀ k, Measurable (m k)) (T : ℕ) :
    Measurable (fun x => variationRUpTo r (fun k => m k x) T) := by
  unfold variationRUpTo
  apply Measurable.iSup
  intro n
  apply Measurable.iSup
  intro π
  by_cases hπ : StrictMono π ∧ ∀ i, π i ≤ T
  · simpa [hπ] using measurable_rPartition r m π hm
  · simp [hπ]

theorem ae_variation_congr {μ : Measure Ω} (r : ℝ) (m m' : ℕ → Ω → H)
    (h : ∀ k, m k =ᵐ[μ] m' k) :
    (fun x => variationR r (fun k => m k x)) =ᵐ[μ]
      (fun x => variationR r (fun k => m' k x)) := by
  have hh : ∀ᵐ x ∂μ, ∀ k, m k x = m' k x := ae_all_iff.mpr h
  filter_upwards [hh] with x hx
  rw [show (fun k => m k x) = fun k => m' k x from funext hx]

end MeasurableVariation

end R256.Actual
