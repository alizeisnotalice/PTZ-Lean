import R369.ActualSeries
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma sharpConstant_eq_paper {p q:ℕ} (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q):
    sharpConstant A B=R369.Kpq p q A.μ B.μ:=by
  unfold sharpConstant R369.Kpq
  rw [Real.sqrt_mul (by positivity:(0:ℝ)≤p)]

theorem fixed_dimension_finite_upper {p q:ℕ} (hp:0<p) (hq:0<q)
    (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q) (U:E≃ₗᵢ[𝕜]Euc 𝕜 p) (V:F≃ₗᵢ[𝕜]Euc 𝕜 q)
    {ι:Type*} [Fintype ι] (m:ι→𝕜) (ψ:ι→E) (φ:ι→F):
    rescalingCost m ψ φ≤R369.Kpq p q A.μ B.μ*uncondNorm m ψ φ:=by
  rw [bridgeCost m (isometricBridge ψ U) (isometricBridge φ V),bridgeUncond m (isometricBridge ψ U) (isometricBridge φ V),←sharpConstant_eq_paper A B]
  have H:=actual_finite_upper hp hq A B m (fun i=>U (ψ i)) (fun i=>V (φ i))
  unfold sharpConstant
  convert H using 1 <;> ring

theorem fixed_dimension_countable_upper {p q:ℕ} (hp:0<p) (hq:0<q)
    (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q) (U:E≃ₗᵢ[𝕜]Euc 𝕜 p) (V:F≃ₗᵢ[𝕜]Euc 𝕜 q)
    (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ≤ENNReal.ofReal (R369.Kpq p q A.μ B.μ)*seriesC m ψ φ:=
  countable_upper_of_finite m ψ φ (R369.Kpq_pos hp hq A.μ_pos B.μ_pos).le (fun s=>fixed_dimension_finite_upper hp hq A B U V _ _ _)

theorem fixed_dimension_sharp {p q:ℕ} (hp:0<p) (hq:0<q)
    (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q) (U:E≃ₗᵢ[𝕜]Euc 𝕜 p) (V:F≃ₗᵢ[𝕜]Euc 𝕜 q)
    {K:ℝ} (hK:0≤K)
    (h:∀ n l:ℕ,∀ (m:Fin l×Fin n→𝕜) (ψ:Fin l×Fin n→E) (φ:Fin l×Fin n→F),
      rescalingCost m ψ φ≤K*uncondNorm m ψ φ):
    R369.Kpq p q A.μ B.μ≤K:=by
  rw [←sharpConstant_eq_paper A B]
  apply sharpConstant_le hp hq A B hK
  intro n l m ψ φ
  have H:=h n l m (fun i=>U.symm (ψ i)) (fun i=>V.symm (φ i))
  have hψ: (fun i=>U (U.symm (ψ i)))=ψ:=funext fun i=>U.apply_symm_apply _
  have hφ: (fun i=>V (V.symm (φ i)))=φ:=funext fun i=>V.apply_symm_apply _
  rwa [bridgeCost m (isometricBridge (fun i=>U.symm (ψ i)) U) (isometricBridge (fun i=>V.symm (φ i)) V),
    bridgeUncond m (isometricBridge (fun i=>U.symm (ψ i)) U) (isometricBridge (fun i=>V.symm (φ i)) V),hψ,hφ] at H

theorem actual_real_Hilbert_dimension [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hp:0<Module.finrank ℝ E) (hq:0<Module.finrank ℝ F)
    (m:ℕ→ℝ) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ≤ENNReal.ofReal (R369.Kpq (Module.finrank ℝ E) (Module.finrank ℝ F)
      (realLaw _ hp).μ (realLaw _ hq).μ)*seriesC m ψ φ:=
  fixed_dimension_countable_upper hp hq (realLaw _ hp) (realLaw _ hq)
    (stdOrthonormalBasis ℝ E).repr (stdOrthonormalBasis ℝ F).repr m ψ φ

theorem actual_complex_Hilbert_dimension [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hp:0<Module.finrank ℂ E) (hq:0<Module.finrank ℂ F)
    (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ≤ENNReal.ofReal (R369.Kpq (Module.finrank ℂ E) (Module.finrank ℂ F)
      (complexLaw _ hp).μ (complexLaw _ hq).μ)*seriesC m ψ φ:=
  fixed_dimension_countable_upper hp hq (complexLaw _ hp) (complexLaw _ hq)
    (stdOrthonormalBasis ℂ E).repr (stdOrthonormalBasis ℂ F).repr m ψ φ

end
end R369.Actual
