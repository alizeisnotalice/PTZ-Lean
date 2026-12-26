import R369.ActualInactive
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma restrict_bessel_le {I J:Type*} [Fintype I] [Fintype J]
    (e:I↪J) (f:J→E):
    besselBound (𝕜:=𝕜) (fun i=>f (e i))≤besselBound (𝕜:=𝕜) f:=by
  classical
  apply besselBound_le
  intro x hx
  apply le_trans _ (besselSum_le_bound f hx)
  unfold besselSum momentVector
  calc
    _=∑ i∈(univ:Finset I).map e,‖inner 𝕜 (f i) x‖^2:=(sum_map (univ:Finset I) e (fun i=>‖inner 𝕜 (f i) x‖^2)).symm
    _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>sq_nonneg _)

lemma restrict_cost_le {I J:Type*} [Fintype I] [Fintype J]
    (e:I↪J) (m:J→𝕜) (ψ:J→E) (φ:J→F):
    rescalingCost (m ∘ e) (ψ ∘ e) (φ ∘ e)≤rescalingCost m ψ φ:=by
  apply le_csInf (factorCost_nonempty m ψ φ)
  rintro z ⟨α,β,h,rfl⟩
  exact (rescalingCost_le_factor (m ∘ e) (ψ ∘ e) (φ ∘ e) (α ∘ e) (β ∘ e) (fun i=>h (e i))).trans
    (max_le_max (restrict_bessel_le e (fun i=>α i • φ i)) (restrict_bessel_le e (fun i=>β i • ψ i)))

def activeFiniteEmbedding (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) (s:Finset (Active m ψ φ)):
    ↥s↪↥(s.map (activeEmbedding m ψ φ)):=
  ⟨fun i=>⟨i.1.1,mem_map.mpr ⟨i.1,i.2,rfl⟩⟩,fun _ _ h=>Subtype.ext (Subtype.ext (congrArg (fun j:↥(s.map (activeEmbedding m ψ φ))=>j.1) h))⟩

def finiteCostSup (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ s:Finset ℕ,ENNReal.ofReal (rescalingCost (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))

/-- Compact selection yields the countable infimum exactly, rather than
simply a bound from a fixed dimensional constant. -/
theorem seriesCost_eq_finiteCostSup (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ=finiteCostSup m ψ φ:=by
  apply le_antisymm
  · by_cases hTop:finiteCostSup m ψ φ=⊤
    · rw [hTop];exact le_top
    let M0:ℝ:=(finiteCostSup m ψ φ).toReal
    have hM0:0≤M0:=ENNReal.toReal_nonneg
    have hEq:ENNReal.ofReal M0=finiteCostSup m ψ φ:=ENNReal.ofReal_toReal hTop
    have hFinite (s:Finset (Active m ψ φ)):
        rescalingCost (fun i:↥s=>m i.1.1) (fun i=>ψ i.1.1) (fun i=>φ i.1.1)≤M0:=by
      let S:=s.map (activeEmbedding m ψ φ)
      have H:=restrict_cost_le (activeFiniteEmbedding m ψ φ s)
        (fun i:↥S=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)
      have hs:ENNReal.ofReal (rescalingCost (fun i:↥S=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))≤
          ENNReal.ofReal M0:=by
        rw [hEq];exact le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (rescalingCost (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1))) S
      exact H.trans ((ENNReal.ofReal_le_ofReal_iff hM0).mp hs)
    have hAny (η:ℝ) (hη:0<η):seriesCost m ψ φ≤ENNReal.ofReal (M0+η+η):=by
      have hpos:0<M0+η:=by linarith
      obtain ⟨t,ht,hP,hQ⟩:=active_weights m ψ φ hpos (fun s=>(hFinite s).trans_lt (by linarith))
      obtain ⟨α,β,hfac,hA,hB⟩:=extend_active_weights m ψ φ hη t ht hP hQ
      have hZ:seriesCost m ψ φ ≤ max (seriesBessel (𝕜:=𝕜) (fun i=>α i • φ i)) (seriesBessel (𝕜:=𝕜) (fun i=>β i • ψ i)):=by
        unfold seriesCost
        apply sInf_le
        exact ⟨α,β,hfac,rfl⟩
      exact hZ.trans (max_le hA hB)
    have hLim:Tendsto (fun η:ℝ=>ENNReal.ofReal (M0+η+η)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal M0)):=by
      have hC:Continuous (fun η:ℝ=>ENNReal.ofReal (M0+η+η)):=ENNReal.continuous_ofReal.comp (by fun_prop)
      have hCW:ContinuousWithinAt (fun η:ℝ=>ENNReal.ofReal (M0+η+η)) (Ioi 0) 0:=hC.continuousAt.continuousWithinAt
      simpa only [add_zero] using hCW.tendsto
    rw [←hEq]
    exact ge_of_tendsto hLim (by filter_upwards [self_mem_nhdsWithin] with η hη;exact hAny η hη)
  · apply iSup_le
    intro s
    exact series_finite_cost_le m ψ φ s

theorem countable_upper_of_finite (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) {K:ℝ} (hK:0≤K)
    (h:∀ s:Finset ℕ,rescalingCost (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)≤
      K*uncondNorm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)):
    seriesCost m ψ φ≤ENNReal.ofReal K*seriesC m ψ φ:=by
  rw [seriesCost_eq_finiteCostSup]
  apply iSup_le
  intro s
  apply (ENNReal.ofReal_le_ofReal (h s)).trans
  rw [ENNReal.ofReal_mul hK]
  exact mul_le_mul_left' (series_finiteC_le m ψ φ s) _

theorem countable_real_upper {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m:ℕ→ℝ) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ≤ENNReal.ofReal R369.KReal*seriesC m ψ φ:=
  countable_upper_of_finite m ψ φ R369.KReal_pos.le (fun s=>finite_real_upper_universal _ _ _)

theorem countable_complex_upper {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (m:ℕ→ℂ) (ψ:ℕ→E) (φ:ℕ→F):
    seriesCost m ψ φ≤ENNReal.ofReal R369.KComplex*seriesC m ψ φ:=
  countable_upper_of_finite m ψ φ R369.KComplex_pos.le (fun s=>finite_complex_upper_universal _ _ _)

theorem countable_real_dimensional {p q:ℕ} (hp:0<p) (hq:0<q)
    (m:ℕ→ℝ) (ψ:ℕ→Euc ℝ p) (φ:ℕ→Euc ℝ q):
    seriesCost m ψ φ≤ENNReal.ofReal (sharpConstant (realLaw p hp) (realLaw q hq))*seriesC m ψ φ:=by
  apply countable_upper_of_finite m ψ φ (by unfold sharpConstant;exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (realLaw p hp).μ_pos.le) (realLaw q hq).μ_pos.le))
  intro s
  have H:=actual_finite_upper hp hq (realLaw p hp) (realLaw q hq) (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)
  unfold sharpConstant
  convert H using 1 <;> ring

theorem countable_complex_dimensional {p q:ℕ} (hp:0<p) (hq:0<q)
    (m:ℕ→ℂ) (ψ:ℕ→Euc ℂ p) (φ:ℕ→Euc ℂ q):
    seriesCost m ψ φ≤ENNReal.ofReal (sharpConstant (complexLaw p hp) (complexLaw q hq))*seriesC m ψ φ:=by
  apply countable_upper_of_finite m ψ φ (by unfold sharpConstant;exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (complexLaw p hp).μ_pos.le) (complexLaw q hq).μ_pos.le))
  intro s
  have H:=actual_finite_upper hp hq (complexLaw p hp) (complexLaw q hq) (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1)
  unfold sharpConstant
  convert H using 1 <;> ring

end
end R369.Actual
