import R466.ActualGeometry
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace R466
open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Genuine dyadic tails over balls; no integer radius discretization of the input. -/
theorem dyadic_kernel_tail {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure X) (c:X) (h:ℝ) (hh:0<h) (u:X→ℝ≥0∞) (H D B ρ:ℝ≥0∞)
    (hvol:∀ k:ℕ,μ (closedBall c ((2:ℝ)^k*h))≤H*D^k)
    (hdec:∀ k:ℕ,∀ x, (2:ℝ)^k*h<dist x c→u x≤B*ρ^k)
    (N:ℕ):
    (∫⁻ x in (closedBall c ((2:ℝ)^N*h))ᶜ,u x ∂μ) ≤
      B*H*D*(D*ρ)^N*(1-D*ρ)⁻¹ := by
  let F:ℕ→X→ℝ≥0∞:=fun k=>(closedBall c ((2:ℝ)^(N+k+1)*h)).indicator (fun _=>B*ρ^(N+k))
  have hF:∀ k,Measurable (F k):=fun k=>measurable_const.indicator measurableSet_closedBall
  have hpoint:∀ x∈(closedBall c ((2:ℝ)^N*h))ᶜ,u x≤∑' k,F k x := by
    intro x hx
    have hx0: (2:ℝ)^N*h<dist x c:=lt_of_not_ge hx
    have hex:∃ k:ℕ,dist x c≤(2:ℝ)^(N+k+1)*h:=by
      obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (dist x c/h)).exists
      have hk':dist x c≤(2:ℝ)^k*h:=(div_le_iff₀ hh).mp hk
      exact ⟨k,hk'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hh.le)⟩
    let k:=Nat.find hex
    have hk: x∈closedBall c ((2:ℝ)^(N+k+1)*h):=Nat.find_spec hex
    have hklo:(2:ℝ)^(N+k)*h<dist x c:=by
      by_cases hz:k=0
      · simpa [hz] using hx0
      · have H:¬dist x c≤(2:ℝ)^(N+(k-1)+1)*h:=Nat.find_min hex (by omega)
        have he:N+(k-1)+1=N+k:=by omega
        rw [he] at H
        exact lt_of_not_ge H
    have H:=ENNReal.le_tsum (f:=fun j=>F j x) k
    rw [show F k x=B*ρ^(N+k) from indicator_of_mem hk _] at H
    exact (hdec (N+k) x hklo).trans H
  calc
    _≤∫⁻ x in (closedBall c ((2:ℝ)^N*h))ᶜ,∑' k,F k x ∂μ:=lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_closedBall.compl hpoint)
    _≤∫⁻ x,∑' k,F k x ∂μ:=lintegral_mono' Measure.restrict_le_self le_rfl
    _=∑' k,∫⁻ x,F k x ∂μ:=lintegral_tsum (fun k=>(hF k).aemeasurable)
    _≤∑' k,B*H*D*(D*ρ)^N*(D*ρ)^k:=by
      apply ENNReal.tsum_le_tsum
      intro k
      unfold F
      rw [lintegral_indicator measurableSet_closedBall,lintegral_const,Measure.restrict_apply_univ]
      calc
        _≤B*ρ^(N+k)*(H*D^(N+k+1)):=mul_le_mul_left' (hvol _) _
        _=_:=by simp only [pow_add,pow_one,mul_pow]; ac_rfl
    _=_:=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- Actual full integral bound using the cap on the central ball. -/
theorem dyadic_kernel_integral {X:Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure X) (c:X) (h:ℝ) (hh:0<h) (u:X→ℝ≥0∞) (H D B ρ:ℝ≥0∞)
    (hvol:∀ k:ℕ,μ (closedBall c ((2:ℝ)^k*h))≤H*D^k)
    (hdec:∀ k:ℕ,∀ x, (2:ℝ)^k*h<dist x c→u x≤B*ρ^k)
    (hcap:∀ x,u x≤B):
    (∫⁻ x,u x ∂μ)≤B*H+B*H*D*(1-D*ρ)⁻¹ := by
  rw [←lintegral_add_compl _ measurableSet_closedBall]
  apply add_le_add
  · calc
      _≤∫⁻ x in closedBall c h,(B:ℝ≥0∞) ∂μ:=lintegral_mono hcap
      _=B*μ (closedBall c h):=by simp
      _≤B*H:=mul_le_mul_left' (by simpa using hvol 0) _
  · simpa using dyadic_kernel_tail μ c h hh u H D B ρ hvol hdec 0
end
end R466
