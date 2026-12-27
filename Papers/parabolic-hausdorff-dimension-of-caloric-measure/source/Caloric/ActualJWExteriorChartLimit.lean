import Caloric.ActualJWIncreasingExitLimit
import Caloric.ActualJWPointPolarActual

/-! Literal physical exterior truncations invert into an increasing
family of bounded chart domains with a shrinking ball removed.
The already proved point-polar theorem removes the final puncture.
Together with true exterior path test convergence and actual bounded
PWB inversion law, this is genuine conformal law at finite exterior
poles. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real
set_option maxHeartbeats 1500000

def jwChartTrunc (K:Set ℂ)(N:ℕ):Set ℂ:=
  jwInfinityChart K∩{z|1/((N:ℝ)+1)<‖z‖}

theorem jwChartTrunc_open {K:Set ℂ}(hK:IsCompact K)(N:ℕ):IsOpen (jwChartTrunc K N):=
  (jwInfinityChart_open_compact hK).inter (isOpen_lt continuous_const continuous_norm)

theorem jwChartTrunc_mono (K:Set ℂ):Monotone (jwChartTrunc K):=by
  intro i j hij z hz
  refine ⟨hz.1,?_⟩
  have hIJ:(i:ℝ)+1≤(j:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hij
  exact (one_div_le_one_div_of_le (by positivity : 0<(i:ℝ)+1) hIJ).trans_lt hz.2

theorem jwChartTrunc_union (K:Set ℂ):
    (⋃N,jwChartTrunc K N)=jwInfinityChart K\{0}:=by
  ext z
  constructor
  · intro hz
    obtain ⟨N,hN⟩:=mem_iUnion.mp hz
    refine ⟨hN.1,?_⟩
    intro he
    have hn:z=0:=he
    subst z
    have h:=hN.2
    change 1/((N:ℝ)+1)<‖(0:ℂ)‖ at h
    rw [norm_zero] at h
    exact (not_lt_of_ge (by positivity:0≤1/((N:ℝ)+1))) h
  · rintro ⟨hz,hn⟩
    have hN:0<‖z‖:=norm_pos_iff.mpr hn
    have ht:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    obtain ⟨N,hN'⟩:∃N:ℕ,1/((N:ℝ)+1)<‖z‖:=(ht.eventually_lt_const hN).exists
    exact mem_iUnion.mpr ⟨N,hz,hN'⟩

theorem jwChartTrunc_inversion (K:Set ℂ)(N:ℕ):
    jwPuncturedInverse (Kᶜ∩ball 0 ((N:ℝ)+1))=jwChartTrunc K N:=by
  ext z
  by_cases hz:z=0
  · subst z
    simp [jwPuncturedInverse,jwChartTrunc,jwInfinityChart] <;> positivity
  · have hn:0<‖z‖:=norm_pos_iff.mpr hz
    have hR:0<(N:ℝ)+1:=by positivity
    have hI:‖z⁻¹‖<(N:ℝ)+1↔1/((N:ℝ)+1)<‖z‖:=by
      rw [norm_inv,inv_lt_iff_one_lt_mul₀ hn,div_lt_iff₀ hR,mul_comm ‖z‖]
    change (z≠0∧z⁻¹∈Kᶜ∧z⁻¹∈ball 0 ((N:ℝ)+1))↔
      (z=0∨z⁻¹∉K)∧1/((N:ℝ)+1)<‖z‖
    simp only [hz,not_false_eq_true,true_and,false_or,mem_ball,dist_zero_right,hI]
    exact ⟨And.right,fun h=>⟨hz,h⟩⟩

theorem jw_exterior_trunc_closure_avoids_zero {K:Set ℂ}{r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K)(N:ℕ):
    0∉closure (Kᶜ∩ball 0 ((N:ℝ)+1)):=by
  have hClosed:IsClosed {w:ℂ|r≤‖w‖}:=isClosed_le continuous_const continuous_norm
  have hSub:Kᶜ∩ball 0 ((N:ℝ)+1)⊆{w:ℂ|r≤‖w‖}:=by
    rintro w ⟨hw,_⟩
    by_contra! h
    exact hw (hInner (by simpa [mem_ball,dist_zero_right] using h))
  intro h
  have hh:=closure_minimal hSub hClosed h
  change r≤‖(0:ℂ)‖ at hh
  rw [norm_zero] at hh
  exact (not_le_of_gt hr) hh

theorem jwExterior_inv_test_eq_chart {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K){z:ℂ}(hz:z∉K)(f:ℂ→ᵇℝ)(hf0:f 0=0):
    (∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit Kᶜ z))=
      ∫w,f w∂jwComplexExit (jwInfinityChart K) z⁻¹:=by
  let D:=jwInfinityChart K
  have hD:IsOpen D:=jwInfinityChart_open_compact hK
  have hB:Bornology.IsBounded D:=jwInfinityChart_bounded_of_inner_ball hr hInner
  have hz0:z≠0:=fun he=>hz (he ▸ hInner (mem_ball_self hr))
  have hzD:z⁻¹∈D:=Or.inr (by simpa only [inv_inv] using hz)
  have hzD0:z⁻¹≠0:=inv_ne_zero hz0
  have hA: D\{0}=⋃N,jwChartTrunc K N:=(jwChartTrunc_union K).symm
  have hChart:=jwComplexExit_increasing_test_tendsto (jwChartTrunc K)
    (jwChartTrunc_open hK) (jwChartTrunc_mono K) hA (hB.subset diff_subset) z⁻¹ f
  rw [jwComplexExit_puncture_unchanged hD hB hzD hzD0] at hChart
  have hExterior: Tendsto (fun N:ℕ=>∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ)
      (jwComplexExit (Kᶜ∩ball 0 ((N:ℝ)+1)) z)) atTop
      (𝓝 (∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit Kᶜ z))) :=by
    have H:=jwExterior_inv_test_tendsto hK.isClosed.isOpen_compl z f hf0
    have ht:Tendsto (fun N:ℕ=>N+1) atTop atTop:=tendsto_add_atTop_nat 1
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H.comp ht
  have hEq:∀ᶠN:ℕ in atTop,(∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ)
      (jwComplexExit (Kᶜ∩ball 0 ((N:ℝ)+1)) z))=
      ∫w,f w∂jwComplexExit (jwChartTrunc K N) z⁻¹:=by
    obtain ⟨N0,hN0⟩:=exists_nat_gt ‖z‖
    filter_upwards [eventually_ge_atTop N0] with N hn
    have hZ:z∈Kᶜ∩ball 0 ((N:ℝ)+1):=⟨hz,by
      rw [mem_ball,dist_zero_right]
      have hNN:(N0:ℝ)≤N:=by exact_mod_cast hn
      linarith⟩
    rw [jwComplexExit_inversion_actual (hK.isClosed.isOpen_compl.inter isOpen_ball)
      (isBounded_ball.subset inter_subset_right)
      (jw_exterior_trunc_closure_avoids_zero hr hInner N) hZ,jwChartTrunc_inversion]
  exact tendsto_nhds_unique (hExterior.congr' hEq) hChart

end Caloric.Actual
