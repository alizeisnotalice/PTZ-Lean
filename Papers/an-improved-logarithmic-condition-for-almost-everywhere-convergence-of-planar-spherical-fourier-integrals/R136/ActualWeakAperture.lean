import R136.ActualMaximalComparison
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem aperture_weak_11 {d:ℕ} (hd:0<d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤):
    volume {x:X d|c<posMax α g x}≤
      ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let K:=ENNReal.ofReal ((1+α)^d)
  have hk:0<K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hdiv:0<c/K:=ENNReal.div_pos hc.ne' hKt
  have hdivt:c/K≠⊤:=ENNReal.div_ne_top hct hk.ne'
  have hsub:{x:X d|c<posMax α g x}⊆{x:X d|c/K<posMax 0 g x}:=by
    intro x hx
    have H:=hx.trans_le (posMax_le_centered hα g x)
    change c/K<posMax 0 g x
    exact (ENNReal.div_lt_iff (Or.inl hk.ne') (Or.inl hKt)).mpr (by simpa [mul_comm,K] using H)
  calc
    _ ≤ volume {x:X d|c/K<posMax 0 g x}:=measure_mono hsub
    _ ≤ (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K):=centered_weak_11 hd g hg hdiv hdivt
    _ = _ :=by
      have hInv:(c/K)⁻¹=c⁻¹*K:=by
        rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hc.ne') (Or.inl hct),inv_inv]
      change (3:ℝ≥0∞)^d*(∫⁻ z,g z)/(c/K)=K*3^d*(∫⁻ z,g z)/c
      rw [div_eq_mul_inv,hInv,div_eq_mul_inv]
      ac_rfl

theorem apertureMax_ae_finite {d:ℕ} (hd:0<d) {α:ℝ} (hα:0≤α)
    (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤):
    ∀ᵐ x ∂volume,posMax α g x≠⊤ := by
  let S:Set (X d):={x|posMax α g x=⊤}
  let C:=ENNReal.ofReal ((1+α)^d)*(3:ℝ≥0∞)^d*(∫⁻ z,g z)
  have hCt:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hg
  have H(n:ℕ):volume S*(n:ℝ≥0∞)≤C := by
    by_cases hn:n=0
    · simp [hn]
    have hn':0<(n:ℝ≥0∞):=by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have H:=aperture_weak_11 hd hα g hg hn' (by simp:(n:ℝ≥0∞)≠⊤)
    have hsub:S⊆{x:X d|(n:ℝ≥0∞)<posMax α g x}:=by
      intro x hx
      change posMax α g x=⊤ at hx
      change (n:ℝ≥0∞)<posMax α g x
      rw [hx]
      simp
    exact (ENNReal.le_div_iff_mul_le (Or.inl hn'.ne') (Or.inl (by simp))).mp ((measure_mono hsub).trans H)
  have hh:volume S*⊤≤C := by
    rw [←ENNReal.iSup_natCast,ENNReal.mul_iSup]
    exact iSup_le H
  have hz:volume S=0 := by
    by_contra hne
    rw [ENNReal.mul_top hne] at hh
    exact hCt (top_le_iff.mp hh)
  rw [ae_iff]
  simpa [S] using hz

end
end R136
