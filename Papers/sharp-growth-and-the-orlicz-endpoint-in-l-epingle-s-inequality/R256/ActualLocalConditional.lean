import R256.ActualWeightExhaustion

/-! Localized conditional expectation for inputs integrable only on
the actual F0 weight exhaustion. The chosen first gate cannot depend
on future martingale values, and all versions agree on each gate
outside a single genuine null set. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 100000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def actualWeightGateIndex (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x : Ω) : ℕ :=
  if h : ∃ N:ℕ,x∈actualWeightGate μ filt σ w N then Nat.find h else 0

theorem actualWeightGateIndex_le (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x:Ω) {N:ℕ} (hx : x∈actualWeightGate μ filt σ w N) :
    actualWeightGateIndex μ filt σ w x≤N := by
  unfold actualWeightGateIndex
  rw [dif_pos (show ∃ k:ℕ,x∈actualWeightGate μ filt σ w k from ⟨N,hx⟩)]
  exact Nat.find_min' _ hx

theorem actualWeightGateIndex_mem (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (x:Ω) (hx : ∃ N:ℕ,x∈actualWeightGate μ filt σ w N) :
    x∈actualWeightGate μ filt σ w (actualWeightGateIndex μ filt σ w x) := by
  unfold actualWeightGateIndex
  rw [dif_pos hx]
  exact Nat.find_spec hx

theorem actualWeightGateIndex_measurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) : Measurable[filt 0] (actualWeightGateIndex μ filt σ w) := by
  let A := actualWeightGate μ filt σ w
  let I := actualWeightGateIndex μ filt σ w
  have hlevel (N : ℕ) : {x|I x≤N}=A N∪(⋃ k:ℕ,A k)ᶜ := by
    ext x
    constructor
    · intro hx
      by_cases H : ∃ k:ℕ,x∈A k
      · left
        exact actualWeightGate_mono μ filt σ w hx (actualWeightGateIndex_mem μ filt σ w x H)
      · right
        exact fun hh=>H (mem_iUnion.mp hh)
    · intro hx
      rcases hx with hx|hx
      · exact actualWeightGateIndex_le μ filt σ w x hx
      · have H : ¬∃ k:ℕ,x∈A k := fun h=>hx (mem_iUnion.mpr h)
        change actualWeightGateIndex μ filt σ w x≤N
        rw [actualWeightGateIndex,dif_neg H]
        exact Nat.zero_le _
  have hmeas (N:ℕ) : MeasurableSet[filt 0] {x|I x≤N} := by
    rw [hlevel]
    exact (actualWeightGate_measurable μ filt σ w N).union
      (MeasurableSet.iUnion (actualWeightGate_measurable μ filt σ w)).compl
  letI : MeasurableSpace Ω := filt 0
  apply measurable_to_countable'
  intro N
  change MeasurableSet[filt 0] (I ⁻¹' {N})
  cases N with
  | zero =>
      have H : I⁻¹' {0}={x|I x≤0} := by ext x; exact ⟨fun hx=>le_of_eq hx,fun hx=>Nat.eq_zero_of_le_zero hx⟩
      rw [H]; exact hmeas 0
  | succ k =>
      have H : I⁻¹' {k+1}={x|I x≤k+1}\{x|I x≤k} := by
        ext x
        change I x=k+1 ↔ I x≤k+1 ∧ ¬I x≤k
        omega
      rw [H]; exact (hmeas (k+1)).diff (hmeas k)

def actualLocalCondExp (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (f : Ω→H) (t : ℕ) (x:Ω) : H :=
  (μ.restrict (actualWeightGate μ filt σ w (actualWeightGateIndex μ filt σ w x)))[f|filt t] x

theorem measurable_select_nat_value {E : Type*} [MeasurableSpace E]
    (I : Ω→ℕ) (hI : Measurable I) (v : ℕ→Ω→E) (hv : ∀ n,Measurable (v n)) :
    Measurable (fun x=>v (I x) x) := by
  intro B hB
  have he : (fun x=>v (I x) x) ⁻¹' B=⋃ n:ℕ,I ⁻¹' {n}∩(v n) ⁻¹' B := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨I x,⟨rfl,hx⟩⟩
    · intro hx
      obtain ⟨n,⟨hn,hx'⟩⟩ := mem_iUnion.mp hx
      have H : I x=n := hn
      change v (I x) x∈B
      rwa [H]
  rw [he]
  exact MeasurableSet.iUnion (fun n=>(hI (measurableSet_singleton n)).inter (hv n hB))

theorem actualLocalCondExp_measurable [MeasurableSpace H] [BorelSpace H]
    (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0)
    (f : Ω→H) (t:ℕ) : Measurable[filt t] (actualLocalCondExp μ filt σ w f t) := by
  have hIdx : Measurable[filt t] (actualWeightGateIndex μ filt σ w) :=
    (actualWeightGateIndex_measurable μ filt σ w).mono (filt.mono (Nat.zero_le t)) le_rfl
  let v : ℕ→Ω→H := fun n=> (μ.restrict (actualWeightGate μ filt σ w n))[f|filt t]
  have hce (n:ℕ) : Measurable[filt t] (v n) :=
    (stronglyMeasurable_condExp (μ:=μ.restrict (actualWeightGate μ filt σ w n)) (m:=filt t) (f:=f)).measurable
  change Measurable[filt t] (fun x=>v (actualWeightGateIndex μ filt σ w x) x)
  exact @measurable_select_nat_value Ω (filt t) H _ (actualWeightGateIndex μ filt σ w) hIdx v hce

theorem actualLocalCondExp_agrees_gate (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (f : Ω→H) (N t : ℕ)
    (hf : Integrable f (μ.restrict (actualWeightGate μ filt σ w N))) :
    actualLocalCondExp μ filt σ w f t=ᵐ[μ.restrict (actualWeightGate μ filt σ w N)]
      (μ.restrict (actualWeightGate μ filt σ w N))[f|filt t] := by
  let A := actualWeightGate μ filt σ w
  have hA (k:ℕ) : MeasurableSet (A k) := (filt.le 0) _ (actualWeightGate_measurable μ filt σ w k)
  have H (k:ℕ) : ∀ᵐ x ∂μ,k≤N→x∈A k→
      (μ.restrict (A k))[f|filt t] x=(μ.restrict (A N))[f|filt t] x := by
    by_cases hk : k≤N
    · have he : (μ.restrict (A N)).restrict (A k)=μ.restrict (A k) :=
        Measure.restrict_restrict_of_subset (actualWeightGate_mono μ filt σ w hk)
      have H' := condExp_restrict_ae_eq_restrict (μ:=μ.restrict (A N)) (filt.le t)
        ((filt.mono (Nat.zero_le t)) _ (actualWeightGate_measurable μ filt σ w k)) hf
      rw [he] at H'
      exact ((ae_restrict_iff' (hA k)).1 H').mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ hk'=>False.elim (hk hk'))
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr H),ae_restrict_mem (μ:=μ) (hA N)] with x he hx
  have hm := actualWeightGateIndex_mem μ filt σ w x ⟨N,hx⟩
  exact he _ (actualWeightGateIndex_le μ filt σ w x hx) hm

/-- On globally integrable input the local conditional-expectation
realization agrees a.e. with the usual global Bochner conditional mean. -/
theorem actualLocalCondExp_agrees_global (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (f : Ω→H) (hf : Integrable f μ) (t : ℕ)
    (hcover : ∀ᵐ x ∂μ,∃ N:ℕ,x∈actualWeightGate μ filt σ w N) :
    actualLocalCondExp μ filt σ w f t=ᵐ[μ] μ[f|filt t] := by
  let A := actualWeightGate μ filt σ w
  have H (N:ℕ) : ∀ᵐ x ∂μ,x∈A N→
      actualLocalCondExp μ filt σ w f t x=μ[f|filt t] x := by
    have hA : MeasurableSet[filt 0] (A N) := actualWeightGate_measurable μ filt σ w N
    have h1 := actualLocalCondExp_agrees_gate μ filt σ w f N t hf.integrableOn
    have h2 := condExp_restrict_ae_eq_restrict (μ:=μ) (filt.le t)
      ((filt.mono (Nat.zero_le t)) _ hA) hf
    exact (ae_restrict_iff' ((filt.le 0) _ hA)).1 (h1.trans h2)
  filter_upwards [ae_all_iff.mpr H,hcover] with x hx he
  obtain ⟨N,hN⟩ := he
  exact hx N hN

end
end R256.Actual
