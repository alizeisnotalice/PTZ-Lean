import R363.ActualOccupationMeasure
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

/-- A nonnegative continuous compactly supported test inequality implies
actual Borel measure domination. Local finiteness of the left-hand measure
is proved, not assumed, by a compact bump in a finite neighborhood. -/
theorem measure_le_of_positive_compact_tests (μ ν:Measure ℝ) [IsLocallyFiniteMeasure ν]
    (H:∀ g:ℝ→ℝ,Continuous g→HasCompactSupport g→(∀ x,0≤g x)→
      (∫⁻ x,ENNReal.ofReal (g x) ∂μ)≤∫⁻ x,ENNReal.ofReal (g x) ∂ν):μ≤ν:=by
  have hK (K U:Set ℝ) (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U):μ K≤ν U:=by
    obtain ⟨g,hg1,hg0,hgc,hgb⟩:=exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr hKU)
    have h1:μ K≤∫⁻ x,ENNReal.ofReal (g x) ∂μ:=by
      calc μ K=(∫⁻ x,K.indicator (fun _=>(1:ℝ≥0∞)) x ∂μ):=by rw [lintegral_indicator_const hK.isClosed.measurableSet];simp
        _≤_:=by
          apply lintegral_mono
          intro x
          by_cases hx:x∈K
          · rw [indicator_of_mem hx];change 1≤ENNReal.ofReal (g x);rw [hg1 hx];simp
          · simp [hx]
    have h2a:(∫⁻ x,ENNReal.ofReal (g x) ∂ν)≤∫⁻ x,U.indicator (fun _=>(1:ℝ≥0∞)) x ∂ν:=by
      apply lintegral_mono
      intro x
      by_cases hx:x∈U
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_one.mpr (hgb x).2
      · rw [indicator_of_notMem hx]
        change ENNReal.ofReal (g x)≤0
        rw [hg0 (show x∈Uᶜ from hx)]
        simp
    have h2:(∫⁻ x,ENNReal.ofReal (g x) ∂ν)≤ν U:=by
      simpa [lintegral_indicator_const hU.measurableSet] using h2a
    exact h1.trans ((H g g.continuous hgc (fun x=>(hgb x).1)).trans h2)
  letI: IsLocallyFiniteMeasure μ:=by
    constructor
    intro x
    have hFin:ν (Icc (x-2) (x+2))<⊤ :=isCompact_Icc.measure_lt_top
    refine ⟨Icc (x-1) (x+1),Icc_mem_nhds (by linarith) (by linarith),?_⟩
    have hKU:Icc (x-1) (x+1)⊆Ioo (x-2) (x+2):=fun y hy=>⟨by linarith [hy.1],by linarith [hy.2]⟩
    exact (hK _ _ isCompact_Icc isOpen_Ioo hKU).trans_lt ((measure_mono (Set.Ioo_subset_Icc_self : Ioo (x-2) (x+2) ⊆ Icc (x-2) (x+2))).trans_lt hFin)
  have hOpen (U:Set ℝ) (hU:IsOpen U):μ U≤ν U:=by
    rw [hU.measure_eq_iSup_isCompact μ]
    exact iSup_le fun K=>iSup_le fun hKU=>iSup_le fun hKC=>hK K U hKC hU hKU
  apply Measure.le_iff.mpr
  intro A hA
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf fun U=>le_iInf fun hAU=>le_iInf fun hU=>(measure_mono hAU).trans (hOpen U hU)

theorem occupationMeasure_le {d:ℕ} (C:ActualBoxChain d):
    occupationMeasure C≤volume.restrict (Ioi 0):=
  measure_le_of_positive_compact_tests _ _ (fun _ hg hc h0=>occupationMeasure_test_le C hg hc h0)

theorem occupationMeasure_eq {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0)):
    occupationMeasure C=volume.restrict (Ioi 0):=by
  have h:=occupationMeasure_le C
  haveI:IsLocallyFiniteMeasure (occupationMeasure C):=(IsLocallyFiniteMeasure.mk fun x=>
    (Measure.finiteAt_nhds (volume.restrict (Ioi (0:ℝ))) x).mono le_rfl h)
  exact le_antisymm h (measure_le_of_positive_compact_tests _ _ (fun g hg hc h0=>(occupationMeasure_test_eq C shrink hg hc h0).ge))

/-- Lemma 3.1 in the paper, for every nonnegative Borel test (extended
nonnegative real-valued), with exact equality for shrinking chains. -/
theorem paper_occupation_actual {d:ℕ} (C:ActualBoxChain d) {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (negLogAvg C.toChain l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l)≤
      ∫⁻ t in Ioi 0,g t:=by
  rw [←occupationMeasure_lintegral C hg]
  exact lintegral_mono' (occupationMeasure_le C) le_rfl

theorem paper_occupation_actual_eq {d:ℕ} (C:ActualBoxChain d) (shrink:∀ i,Tendsto (C.r i) atBot (𝓝 0))
    {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    (∫⁻ l:ℝ,∫⁻ x:Fin d→ℝ,g (negLogAvg C.toChain l x)*ENNReal.ofReal (VFun C.toChain l x) ∂physicalMeasure C.toChain l)=
      ∫⁻ t in Ioi 0,g t:=by
  rw [←occupationMeasure_lintegral C hg,occupationMeasure_eq C shrink]

end
end R363
