import R369.ActualCompression
import R369.ActualCompactWeights
namespace R369.Actual
open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

def seriesC (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ s:Finset ℕ,ENNReal.ofReal (uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))

def seriesBessel (f:ℕ→E):ℝ≥0∞:=
  ⨆ s:Finset ℕ,ENNReal.ofReal (besselBound (𝕜:=𝕜) (fun i:↥s=>f i.1))

def seriesCost (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  sInf {M:ℝ≥0∞|∃ α β:ℕ→𝕜,(∀ i,α i*star (β i)=m i) ∧
    M=max (seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)) (seriesBessel (𝕜:=𝕜) fun i=>β i • ψ i)}

lemma seriesBessel_le_of_bound (f:ℕ→E) {M:ℝ}
    (h:∀ (s:Finset ℕ) (x:E),‖x‖≤1→∑ i∈s,‖inner 𝕜 (f i) x‖^2≤M):
    seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal M:=by
  apply iSup_le
  intro s
  apply ENNReal.ofReal_le_ofReal
  apply besselBound_le
  intro x hx
  have H:=h s x hx
  rw [←sum_attach] at H
  simpa only [besselSum,momentVector,Finset.univ_eq_attach] using H

lemma seriesBessel_finite_bound (f:ℕ→E) {M:ℝ} (hM:0≤M)
    (h:seriesBessel (𝕜:=𝕜) f≤ENNReal.ofReal M) (s:Finset ℕ) (x:E) (hx:‖x‖≤1):
    ∑ i∈s,‖inner 𝕜 (f i) x‖^2≤M:=by
  have H:=ENNReal.ofReal_le_ofReal (besselSum_le_bound (𝕜:=𝕜) (fun i:↥s=>f i.1) hx)
  have hF:=le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (besselBound (𝕜:=𝕜) (fun i:↥s=>f i.1))) s
  have hE:=((H.trans hF).trans h)
  have hB: besselSum (𝕜:=𝕜) (fun i:↥s=>f i.1) x≤M:=(ENNReal.ofReal_le_ofReal_iff hM).mp hE
  rw [←sum_attach]
  simpa only [besselSum,momentVector,Finset.univ_eq_attach] using hB

lemma series_finite_cost_le (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ):
    ENNReal.ofReal (rescalingCost (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))≤seriesCost m ψ φ:=by
  apply le_sInf
  rintro z ⟨α,β,hfac,rfl⟩
  have h:=rescalingCost_le_factor (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)
    (fun i=>α i.1) (fun i=>β i.1) (fun i=>hfac i.1)
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [(show Monotone ENNReal.ofReal from fun _ _ h=>ENNReal.ofReal_le_ofReal h).map_max]
  exact max_le_max (le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (besselBound (𝕜:=𝕜) (fun i:↥s=>α i.1 • φ i.1))) s)
    (le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (besselBound (𝕜:=𝕜) (fun i:↥s=>β i.1 • ψ i.1))) s)

lemma series_finiteC_le (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset ℕ):
    ENNReal.ofReal (uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))≤seriesC m ψ φ:=
  le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))) s

lemma seriesC_le_cost (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):
    seriesC m ψ φ≤seriesCost m ψ φ:=by
  apply iSup_le
  intro s
  exact (ENNReal.ofReal_le_ofReal (uncondNorm_le_rescalingCost _ _ _)).trans (series_finite_cost_le m ψ φ s)

lemma finite_factor_lt {I:Type*} [Fintype I] (m:I→𝕜) (ψ:I→E) (φ:I→F) {M:ℝ}
    (h:rescalingCost m ψ φ<M):
    ∃ α β:I→𝕜,(∀ i,α i*star (β i)=m i) ∧
      besselBound (𝕜:=𝕜) (fun i=>α i • φ i)<M ∧ besselBound (𝕜:=𝕜) (fun i=>β i • ψ i)<M:=by
  obtain ⟨z,⟨α,β,hfac,rfl⟩,hz⟩:=exists_lt_of_csInf_lt (factorCost_nonempty m ψ φ) h
  exact ⟨α,β,hfac,(le_max_left _ _).trans_lt hz,(le_max_right _ _).trans_lt hz⟩

lemma bessel_individual_bound {I:Type*} [Fintype I] (f:I→E) (i:I):
    ‖f i‖^2≤besselBound (𝕜:=𝕜) f:=by
  by_cases h:f i=0
  · rw [h,norm_zero,zero_pow (by norm_num)]
    exact besselBound_nonneg f
  let x:=((‖f i‖:𝕜)⁻¹) • f i
  have hx:‖x‖=1:=by unfold x;rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hI:‖inner 𝕜 (f i) x‖=‖f i‖:=by
    unfold x
    rw [inner_smul_right,norm_mul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inner_self_eq_norm_sq_to_K,←RCLike.ofReal_pow,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _)]
    field_simp [norm_ne_zero_iff.mpr h]
    ring
  calc
    _=‖inner 𝕜 (f i) x‖^2:=by rw [hI]
    _≤besselSum (𝕜:=𝕜) f x:=by
      unfold besselSum momentVector
      exact single_le_sum (f:=fun j=>‖inner 𝕜 (f j) x‖^2) (fun j _=>sq_nonneg _) (mem_univ i)
    _≤_:=besselSum_le_bound f hx.le

end
end R369.Actual
