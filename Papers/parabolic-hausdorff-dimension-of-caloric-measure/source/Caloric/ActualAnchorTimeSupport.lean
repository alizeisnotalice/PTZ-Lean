import Caloric.ActualAnchorFrostman

/-! Draft literal probability on the common closed time complement.
The support is compact and the interval Frostman law holds for
arbitrary deterministic separated onsets. -/
noncomputable section
open scoped ENNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory Finset Metric

def anchorGoodTime (B : ℕ) (onset : ℕ→ℤ→ℝ) : Set ℝ :=
  Icc 1 5 ∩ ⋂ j : ℕ,(clockOpenWindows (anchorRad B j) (onset j))ᶜ

theorem anchorGoodTime_compact (B : ℕ) (onset : ℕ→ℤ→ℝ) :
    IsCompact (anchorGoodTime B onset) :=
  isCompact_Icc.inter_right (isClosed_iInter (fun j=>(clockOpenWindows_open _ _).isClosed_compl))

theorem actual_anchor_time_measure {K : ℕ} (hK : 16≤K)
    (onset : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*anchorRad (2*K) k≤onset k j-onset k i) :
    ∃ σ : Measure ℝ, IsProbabilityMeasure σ ∧
      σ (anchorGoodTime (2*K) onset)ᶜ=0 ∧
      ∀ l v : ℝ,0<v→v≤1→(σ (Icc l (l+v))).toReal≤6*v^(3/4:ℝ) := by
  let B := 2*K
  have hB : 1<B := by unfold B;omega
  have hB0 : 0<B := zero_lt_one.trans hB
  letI : NeZero K := ⟨by omega⟩
  have h0 (i j : ℤ) (hij : i<j) : 26≤onset 0 j-onset 0 i := by
    simpa [anchorRad] using hSep 0 i j hij
  obtain ⟨a,ha,ha5,hAvoid0⟩ := anchor_start_interval (onset 0) h0
  have hChoices (j : ℕ) (a' : ℝ) :
      ∃ e : Fin K↪Fin B,∀ i,Disjoint
        (closedGridInterval a' (anchorRad B (j+1)) (e i))
        (clockOpenWindows (anchorRad B (j+1)) (onset (j+1))) :=
    anchor_retain_children hK (anchorRad_pos hB0 (j+1)) (onset (j+1))
      (fun i k hik=>hSep (j+1) i k hik)
  choose pick hPick using hChoices
  let σ := anchorTimeMeasure pick a
  have hProb : IsProbabilityMeasure σ := anchorTimeMeasure_probability hB pick a
  refine ⟨σ,hProb,?_,?_⟩
  · unfold σ anchorTimeMeasure
    rw [Measure.map_apply (anchorLimit_measurable hB pick a)
      ((anchorGoodTime_compact B onset).isClosed.measurableSet.compl)]
    have hAll (ω : AnchorDigits K) : anchorLimit pick a ω∈anchorGoodTime B onset := by
      have h0 := anchorLimit_bounds hB0 pick a ω 0
      change anchorLimit pick a ω∈Icc a (a+1) at h0
      refine ⟨⟨ha.trans h0.1,h0.2.trans ha5⟩,?_⟩
      apply mem_iInter.mpr
      intro j
      cases j with
      | zero =>
        have hn := Set.disjoint_left.mp hAvoid0 h0
        simpa [anchorRad] using hn
      | succ j =>
        have hb := anchorLimit_bounds hB0 pick a ω (j+1)
        let i := ω j
        have hg : anchorLimit pick a ω∈closedGridInterval (anchorLeft pick a ω j)
            (anchorRad B (j+1)) (pick j (anchorLeft pick a ω j) i) := by
          unfold closedGridInterval
          have hL : anchorLeft pick a ω (j+1)=anchorLeft pick a ω j+
            ((pick j (anchorLeft pick a ω j) i:Fin B):ℕ)*anchorRad B (j+1) := rfl
          rw [hL] at hb
          refine ⟨hb.1,?_⟩
          unfold anchorRight at hb
          rw [hL] at hb
          linarith [hb.2]
        exact Set.disjoint_left.mp (hPick j (anchorLeft pick a ω j) i) hg
    have he : anchorLimit pick a ⁻¹' (anchorGoodTime B onset)ᶜ=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun ω h=>h (hAll ω))
    rw [he,measure_empty]
  · intro l v hv hv1
    exact anchorTimeMeasure_frostman hK pick a l v hv hv1

end Caloric.Actual
