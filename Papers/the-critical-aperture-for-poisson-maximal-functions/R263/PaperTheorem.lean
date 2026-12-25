import R263.ActualMain
namespace R263
open Real Filter Topology Set MeasureTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def apertureLimsup (α:ℕ→ℝ):ℝ≥0∞:=Filter.limsup (fun d=>ENNReal.ofReal (α d)) atTop

lemma limsup_lt_iff_eventually {p:ℝ} (hp:1<p) (α:ℕ→ℝ) (hα:∀ d,0≤α d):
    apertureLimsup α < ENNReal.ofReal (√(p-1)) ↔
      ∃ M:ℝ,M<√(p-1) ∧ ∀ᶠ d in atTop,α d≤M := by
  constructor
  · intro h
    obtain ⟨m,h1,h2⟩:=exists_between h
    have hm:m≠⊤ := ne_top_of_lt h2
    refine ⟨m.toReal,?_,?_⟩
    · have H:=ENNReal.toReal_lt_toReal hm ENNReal.ofReal_ne_top |>.mpr h2
      simpa [ENNReal.toReal_ofReal (sqrt_nonneg _)] using H
    · have H:=eventually_lt_of_limsup_lt h1
      filter_upwards [H] with d hd
      exact (ENNReal.toReal_ofReal (hα d)).symm.trans_le (ENNReal.toReal_mono hm hd.le)
  · rintro ⟨M,hM,hE⟩
    have hM0:0≤M:=by obtain ⟨d,hd⟩:=hE.exists;exact (hα d).trans hd
    have H:∀ᶠ d:ℕ in atTop,ENNReal.ofReal (α d)≤ENNReal.ofReal M :=
      hE.mono fun _ h=>ENNReal.ofReal_le_ofReal h
    exact (limsup_le_of_le (by isBoundedDefault) H).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by linarith))).mpr hM)

/-- The actual all-real-radius Poisson maximal norm has the claimed exact
dimension-free aperture threshold, using an extended limsup to allow unbounded
apertures. The maximum norms are finite separately in each dimension. -/
theorem paper_main_theorem {p:ℝ} (hp:1<p) (α:ℕ→ℝ) (hα:∀ d,0≤α d):
    (∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ d:ℕ,poissonNorm d p (α d)≤C) ↔
      apertureLimsup α<ENNReal.ofReal (√(p-1)) := by
  rw [limsup_lt_iff_eventually hp α hα,←paper_main_eventual hp α hα]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C.toReal,?_⟩
    rintro _ ⟨d,rfl⟩
    exact ENNReal.toReal_mono hC (h d)
  · rintro ⟨B,hB⟩
    have hB0:0≤B:=(realPoissonNorm_nonneg 0 p (α 0)).trans (hB ⟨0,rfl⟩)
    refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,?_⟩
    intro d
    have H:=ENNReal.ofReal_le_ofReal (hB (Set.mem_range_self d))
    simpa only [realPoissonNorm,ENNReal.ofReal_toReal (finite_dim_bound_actual d hp (hα d))] using H

theorem paper_quantitative_critical {p:ℝ} (hp:1<p):
    ∃ T0 cp:ℝ,1≤T0 ∧ 0<cp ∧ ∀ (d:ℕ) (α:ℝ),0≤α→T0≤criticalT d p α→
      ENNReal.ofReal (cp*(criticalT d p α)^(1/(2*p)))≤poissonNorm d p α :=
  ⟨criticalT0 p,criticalC p,criticalT0_ge_one p,criticalC_pos hp,
    fun d α hα hT=>critical_lower_actual d hp hα hT⟩

theorem paper_supercritical {p α:ℝ} (hp:1<p) (hα:0≤α) (hgap:p-1<α^2):
    ∃ c:ℝ,0<c ∧ ∀ᶠ d:ℕ in atTop,ENNReal.ofReal (exp (c*(d:ℝ)))≤poissonNorm d p α := by
  obtain ⟨c,hc,N,hN⟩:=supercritical_actual hp hα hgap
  exact ⟨c,hc,eventually_atTop.mpr ⟨N,hN⟩⟩

end
end R263
