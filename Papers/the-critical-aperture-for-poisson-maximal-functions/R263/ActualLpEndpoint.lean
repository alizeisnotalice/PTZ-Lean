import R263.ActualMeasurable
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1100000

lemma poissonP_congr_ae {d:ℕ} {f g:Space d→ℂ} (h:f=ᵐ[volume]g) (t:ℝ) (x:Space d):
    poissonP t f x=poissonP t g x:=by
  unfold poissonP
  apply integral_congr_ae
  filter_upwards [h] with z hz using by rw [hz]

lemma coneMax_congr_ae {d:ℕ} {f g:Space d→ℂ} (h:f=ᵐ[volume]g) (α:ℝ):
    coneMax α f=coneMax α g := by
  funext x
  apply le_antisymm <;> apply coneMax_le <;> intro t ht y hy
  · rw [poissonP_congr_ae h]
    exact coneMax_lower α g x y ht hy
  · rw [poissonP_congr_ae h.symm]
    exact coneMax_lower α f x y ht hy

theorem coneMax_finiteEnergy {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0≤α) {f:Space d→ℂ}
    (hf:MemLp f (ENNReal.ofReal p) volume):
    coneEnergy p α f≠⊤ := by
  have hp0:0<p:=by linarith
  have h0:ENNReal.ofReal p≠0:=ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hI:inputEnergy p f≠⊤:=by
    have H:=lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
    simpa [inputEnergy,ENNReal.toReal_ofReal hp0.le] using H.ne
  have hNorm:=finite_dim_bound_actual d hp hα
  have hlt:poissonNorm d p α<⊤:=lt_top_iff_ne_top.mpr hNorm
  unfold poissonNorm at hlt
  obtain ⟨C,hC,hCfin⟩:=sInf_lt_iff.mp hlt
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le hCfin.ne) hI) (hC f hf)

theorem coneMax_ae_finite {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0≤α)
    {f:Space d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    ∀ᵐ x ∂volume,coneMax α f x<⊤ := by
  have H:=ae_lt_top ((coneMax_measurable hp hα hf).pow_const p) (coneMax_finiteEnergy hp hα hf)
  filter_upwards [H] with x hx
  by_contra! h
  rw [top_le_iff.mp h,ENNReal.top_rpow_of_pos (by linarith :0<p)] at hx
  exact (lt_irrefl _) hx

theorem coneMax_real_Lp_norm {d:ℕ} {p α:ℝ} (hp:1<p) (hα:0≤α)
    {f:Space d→ℂ} (hf:MemLp f (ENNReal.ofReal p) volume):
    eLpNorm (fun x=>(coneMax α f x).toReal) (ENNReal.ofReal p) volume =
      eLpNorm (coneMax α f) (ENNReal.ofReal p) volume := by
  apply eLpNorm_congr_enorm_ae
  filter_upwards [coneMax_ae_finite hp hα hf] with x hx
  rw [← ofReal_norm,Real.norm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne,enorm_eq_self]

end
end R263
