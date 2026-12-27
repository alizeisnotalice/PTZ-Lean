import R256.ActualRationalLux
import Mathlib.Probability.Process.Stopping

/-! True first-crossing stopping times and the pathwise good-lambda
receiver for a continuous accumulated Luxemburg clock. The path
continuity and finite analytic envelope are those proved in ActualShortLux.
The conditional martingale window probability estimate remains separate. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def crossingSet (U : ℝ→ℝ) (lam : ℝ) : Set ℝ :=
  Icc 0 1∩U ⁻¹' Ici lam

/-- Time 2 is a finite sentinel when no crossing occurs in the unit window.
Up to and including time 1 the stopping event agrees exactly with
crossing the threshold. -/
def firstCrossing (U : ℝ→ℝ) (lam : ℝ) : ℝ :=
  if (crossingSet U lam).Nonempty then sInf (crossingSet U lam) else 2

theorem crossingSet_compact {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1)) (lam : ℝ) :
    IsCompact (crossingSet U lam) :=
  isCompact_Icc.of_isClosed_subset (hU.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left

theorem firstCrossing_nonneg (U : ℝ→ℝ) (lam : ℝ)
    (hU : ContinuousOn U (Icc 0 1)) : 0 ≤ firstCrossing U lam := by
  unfold firstCrossing
  split_ifs with h
  · exact ((crossingSet_compact hU lam).sInf_mem h).1.1
  · norm_num

theorem firstCrossing_le_two (U : ℝ→ℝ) (lam : ℝ)
    (hU : ContinuousOn U (Icc 0 1)) : firstCrossing U lam ≤ 2 := by
  unfold firstCrossing
  split_ifs with h
  · exact ((crossingSet_compact hU lam).sInf_mem h).1.2.trans (by norm_num)
  · rfl

theorem firstCrossing_le_iff {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1))
    (hm : MonotoneOn U (Icc 0 1)) (lam : ℝ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    firstCrossing U lam ≤ t ↔ lam ≤ U t := by
  let S := crossingSet U lam
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra H
      have h' : 2≤t := by simpa [firstCrossing,S,H] using h
      linarith [ht.2]
    have hσ : firstCrossing U lam∈S := by
      simpa [firstCrossing,S,hne] using (crossingSet_compact hU lam).sInf_mem hne
    exact hσ.2.trans (hm hσ.1 ht h)
  · intro h
    have htS : t∈S := ⟨ht,h⟩
    have hne : S.Nonempty := ⟨t,htS⟩
    have hs : sInf S≤t := csInf_le (crossingSet_compact hU lam).bddBelow htS
    simpa [firstCrossing,S,hne] using hs

theorem firstCrossing_eq_level {U : ℝ→ℝ} (hU : ContinuousOn U (Icc 0 1))
    {lam : ℝ} (h0 : U 0 < lam) (hne : (crossingSet U lam).Nonempty) :
    firstCrossing U lam∈Icc (0:ℝ) 1 ∧ U (firstCrossing U lam)=lam := by
  let σ := firstCrossing U lam
  let S := crossingSet U lam
  have hσ : σ∈S := by simpa [σ,firstCrossing,S,hne] using (crossingSet_compact hU lam).sInf_mem hne
  have hmin (s : ℝ) (hs : s∈S) : σ≤s := by
    simpa [σ,firstCrossing,S,hne] using csInf_le (crossingSet_compact hU lam).bddBelow hs
  have hsub : Icc (0:ℝ) σ⊆Icc 0 1 := fun x hx=>⟨hx.1,hx.2.trans hσ.1.2⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hσ.1.1 (hU.mono hsub) ⟨h0.le,hσ.2⟩
  have hs' : s∈S := ⟨hsub hs,he.ge⟩
  have heq := le_antisymm (hmin _ hs') hs.2
  rw [←heq] at he
  exact ⟨hσ.1,he⟩

section Stopping
variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- For a pathwise continuous increasing process on the unit interval,
actual sublevel measurability at each deterministic time proves the
first-crossing stopping-time property in the real-index filtration. -/
theorem isStoppingTime_firstCrossing (f : Filtration ℝ m) (U : ℝ→Ω→ℝ)
    (hM : ∀ t∈Icc (0:ℝ) 1,Measurable[f t] (U t))
    (hC : ∀ ω,ContinuousOn (fun t=>U t ω) (Icc 0 1))
    (hMono : ∀ ω,MonotoneOn (fun t=>U t ω) (Icc 0 1)) (lam : ℝ) :
    IsStoppingTime f (fun ω=>firstCrossing (fun t=>U t ω) lam) := by
  classical
  intro t
  by_cases hneg : t<0
  · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}=∅ := by
      ext ω
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact not_le_of_gt (hneg.trans_le (firstCrossing_nonneg _ _ (hC ω)))
    rw [he]
    letI : MeasurableSpace Ω := f t
    exact MeasurableSet.empty
  · by_cases hle : t≤1
    · have ht : t∈Icc (0:ℝ) 1 := ⟨le_of_not_gt hneg,hle⟩
      have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}={ω | lam ≤ U t ω} := by
        ext ω
        exact firstCrossing_le_iff (hC ω) (hMono ω) lam ht
      rw [he]
      letI : MeasurableSpace Ω := f t
      exact measurableSet_le measurable_const (hM t ht)
    · by_cases h2 : t<2
      · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}={ω | lam ≤ U 1 ω} := by
          ext ω
          change firstCrossing (fun s=>U s ω) lam ≤ t ↔ lam ≤ U 1 ω
          constructor
          · intro h
            have hne : (crossingSet (fun s=>U s ω) lam).Nonempty := by
              by_cases H : (crossingSet (fun s=>U s ω) lam).Nonempty
              · exact H
              · have h' : 2≤t := by simpa only [firstCrossing,if_neg H] using h
                exact False.elim ((not_le_of_gt h2) h')
            have hσ : firstCrossing (fun s=>U s ω) lam∈crossingSet (fun s=>U s ω) lam := by
              simpa [firstCrossing,hne] using (crossingSet_compact (hC ω) lam).sInf_mem hne
            exact hσ.2.trans (hMono ω hσ.1 (by norm_num) hσ.1.2)
          · intro h
            exact ((firstCrossing_le_iff (hC ω) (hMono ω) lam (by norm_num)).2 h).trans (le_of_not_ge hle)
        rw [he]
        have H1 : MeasurableSet[f 1] {ω | lam≤U 1 ω} := by
          letI : MeasurableSpace Ω := f 1
          exact measurableSet_le measurable_const (hM 1 (by norm_num))
        exact (f.mono (le_of_not_ge hle)) _ H1
      · have he : {ω | firstCrossing (fun s=>U s ω) lam ≤ t}=univ := by
          ext ω
          simp only [mem_setOf_eq,mem_univ,iff_true]
          exact (firstCrossing_le_two _ _ (hC ω)).trans (le_of_not_gt h2)
        rw [he]
        letI : MeasurableSpace Ω := f t
        exact MeasurableSet.univ
end Stopping

variable {H : Type*} [NormedAddCommGroup H]

def accumulatedLux (m : ℝ→H) (t : ℝ) : ℝ := (intervalLux orliczPsi m 0 t).toReal

theorem accumulatedLux_mono (m : ℝ→H)
    (hfin : ∀ t∈Icc (0:ℝ) 1,intervalLux orliczPsi m 0 t≠⊤) :
    MonotoneOn (accumulatedLux m) (Icc 0 1) := by
  intro a ha b hb hab
  exact ENNReal.toReal_mono (hfin b hb) (intervalLux_mono _ m (fun x hx=>⟨hx.1,hx.2.trans hab⟩))

theorem accumulatedLux_zero (m : ℝ→H) : accumulatedLux m 0=0 := by
  unfold accumulatedLux
  rw [intervalLux_eq_zero_of_le _ le_rfl,ENNReal.toReal_zero]

/-- Exact threshold equality and actual tail variation after first crossing:
the deterministic event implication used in the paper's good-lambda
inequality. The conditional probability input is not assumed here. -/
theorem actual_lux_crossing_tail (m : ℝ→H) (hm : ContinuousOn m (Icc 0 1))
    (hfin : (∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi m x)≠⊤)
    {lam τ : ℝ} (hlam : 0 < lam) (hτ : τ∈Icc (0:ℝ) 1)
    (h : 2*lam < accumulatedLux m τ) :
    let σ := firstCrossing (accumulatedLux m) lam
    σ≤τ ∧ σ∈Icc (0:ℝ) 1 ∧ accumulatedLux m σ=lam ∧
      lam < (intervalLux orliczPsi m σ τ).toReal := by
  let U := accumulatedLux m
  let σ := firstCrossing U lam
  change 2*lam<U τ at h
  obtain ⟨hf,hUc⟩ := actual_accumulated_intervalLux_continuous m hm hfin
  have hC : ContinuousOn U (Icc 0 1) := hUc.continuousOn
  have hM := accumulatedLux_mono m hf
  have htLam : lam≤U τ := by linarith
  have hσt : σ≤τ := (firstCrossing_le_iff hC hM lam hτ).2 htLam
  have hne : (crossingSet U lam).Nonempty := ⟨τ,⟨hτ,htLam⟩⟩
  have hU0 : U 0 < lam := by change accumulatedLux m 0<lam; rw [accumulatedLux_zero]; exact hlam
  obtain ⟨hσ,he⟩ := firstCrossing_eq_level hC hU0 hne
  refine ⟨hσt,hσ,he,?_⟩
  have htail : intervalLux orliczPsi m σ τ≠⊤ :=
    ne_top_of_le_ne_top (hf 1 (by norm_num)) (intervalLux_mono _ m (fun x hx=>⟨hσ.1.trans hx.1,hx.2.trans hτ.2⟩))
  have hsub := intervalLux_subadditive m hσ.1 hσt (hm.mono (fun x hx=>⟨hx.1,hx.2.trans hτ.2⟩))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf σ hσ,htail⟩) hsub
  rw [ENNReal.toReal_add (hf σ hσ) htail] at hreal
  change U τ≤U σ+(intervalLux orliczPsi m σ τ).toReal at hreal
  linarith

section Adapted
variable {Ω : Type*} {mspace : MeasurableSpace Ω}
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_accumulatedLux_measurable_at (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    Measurable[f t] (fun ω=>accumulatedLux (fun s=>m s ω) t) := by
  letI := f t
  apply ENNReal.measurable_toReal.comp
  apply measurable_intervalLux_psi m 0 t
  · intro r hr
    exact (hM r).mono (f.mono hr.2) le_rfl
  · intro ω
    exact (hC ω).mono (fun x hx=>⟨hx.1,hx.2.trans ht.2⟩)

theorem actual_lux_firstCrossing_isStoppingTime (f : Filtration ℝ mspace) (m : ℝ→Ω→H)
    (hM : ∀ t,Measurable[f t] (m t))
    (hC : ∀ ω,ContinuousOn (fun t=>m t ω) (Icc 0 1))
    (hfin : ∀ ω,(∫⁻ x in Icc (0:ℝ) 1,allocationPhi orliczPsi (fun t=>m t ω) x)≠⊤)
    (lam : ℝ) : IsStoppingTime f (fun ω=>firstCrossing (accumulatedLux (fun s=>m s ω)) lam) := by
  apply isStoppingTime_firstCrossing f (fun t ω=>accumulatedLux (fun s=>m s ω) t)
  · intro t ht
    exact actual_accumulatedLux_measurable_at f m hM hC ht
  · intro ω
    exact (actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)).2.continuousOn
  · intro ω
    exact accumulatedLux_mono _ (actual_accumulated_intervalLux_continuous _ (hC ω) (hfin ω)).1
end Adapted

end
end R256.Actual
