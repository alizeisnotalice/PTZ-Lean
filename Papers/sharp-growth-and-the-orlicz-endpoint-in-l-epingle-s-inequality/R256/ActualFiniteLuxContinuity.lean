import R256.ActualLuxPathTriangle

/-! Uniform finite-horizon variation continuity in original endpoints.
No bound on the number of partitions or input coordinates is assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000
variable {H:Type*} [NormedAddCommGroup H]

def finiteLuxReal (m:ℕ→H) (N:ℕ) : ℝ :=
  (discreteIntervalLux orliczPsi m 0 N).toReal

theorem finiteLuxReal_nonneg (m:ℕ→H) (N:ℕ) : 0≤finiteLuxReal m N := ENNReal.toReal_nonneg

theorem finiteLux_ne_top (m:ℕ→H) (N:ℕ) :
    discreteIntervalLux orliczPsi m 0 N≠⊤ :=
  ((discreteIntervalLux_le_totalVariation m N).trans_lt ENNReal.ofReal_lt_top).ne

theorem finiteLuxReal_diff_one (m z:ℕ→H) (N:ℕ) :
    finiteLuxReal m N≤finiteLuxReal z N+
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
  have H := discreteIntervalLux_add_paths z (fun k=>m k-z k) 0 N
  have he : (fun k=>z k+(m k-z k))=m := by funext k; abel
  rw [he] at H
  have H' := H.trans (add_le_add_left (discreteIntervalLux_le_totalVariation (fun k=>m k-z k) N) _)
  have H'':=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finiteLux_ne_top z N,ENNReal.ofReal_ne_top⟩) H'
  rw [ENNReal.toReal_add (finiteLux_ne_top z N) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _=>norm_nonneg _))] at H''
  exact H''

theorem finiteLuxReal_diff (m z:ℕ→H) (N:ℕ) :
    |finiteLuxReal m N-finiteLuxReal z N|≤
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
  have H := finiteLuxReal_diff_one m z N
  have H' := finiteLuxReal_diff_one z m N
  have he : (∑ k∈Finset.range N,‖(z (k+1)-m (k+1))-(z k-m k)‖)=
      ∑ k∈Finset.range N,‖(m (k+1)-z (k+1))-(m k-z k)‖ := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (z (k+1)-m (k+1))-(z k-m k)=-((m (k+1)-z (k+1))-(m k-z k)) by abel,norm_neg]
  rw [he] at H'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem finiteLuxReal_tendsto {ι:Type*} {l:Filter ι} (m:ι→ℕ→H) (z:ℕ→H) (N:ℕ)
    (h:∀ k≤N,Tendsto (fun i=>m i k) l (𝓝 (z k))) :
    Tendsto (fun i=>finiteLuxReal (m i) N) l (𝓝 (finiteLuxReal z N)) := by
  have hsum : Tendsto (fun i=>∑ k∈Finset.range N,‖(m i (k+1)-z (k+1))-(m i k-z k)‖) l (𝓝 0) := by
    have H : Tendsto (fun i=>∑ k∈Finset.range N,‖(m i (k+1)-z (k+1))-(m i k-z k)‖) l
        (𝓝 (∑ k∈Finset.range N,(0:ℝ))) := by
      apply tendsto_finset_sum
      intro k hk
      have hkn : k<N := Finset.mem_range.mp hk
      have H1 : Tendsto (fun i=>m i (k+1)-z (k+1)) l (𝓝 0) := by
        simpa using (h (k+1) (by omega)).sub (tendsto_const_nhds (x:=z (k+1)))
      have H2 : Tendsto (fun i=>m i k-z k) l (𝓝 0) := by
        simpa using (h k hkn.le).sub (tendsto_const_nhds (x:=z k))
      have H3 := (H1.sub H2).norm
      simpa using H3
    simpa using H
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _))
    (Eventually.of_forall (fun i=>finiteLuxReal_diff (m i) z N)) hsum

end
end R256.Actual
