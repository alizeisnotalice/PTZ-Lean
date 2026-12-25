import R210.ActualPhysicalCutoff
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

def EndpointBound (m:Symbol) (p:ℝ) (K:ℝ≥0∞):Prop:=
  ∀ f:L2,MemLp f (ENNReal.ofReal p) volume→
    eLpNorm (T m f) (ENNReal.ofReal p) volume≤K*eLpNorm f (ENNReal.ofReal p) volume

lemma fourth_bound_norm {f g:Plane→ℂ} (hf:MemLp f 4 volume) (hg:MemLp g 4 volume)
    {C:ℝ} (hC:0≤C) (H:(∫ x,‖g x‖^4)≤C^4*(∫ x,‖f x‖^4)):
    eLpNorm g 4 volume≤ENNReal.ofReal C*eLpNorm f 4 volume:=by
  have HH:=ENNReal.ofReal_le_ofReal H
  rw [←eLpNorm_pow4_integral hg,ENNReal.ofReal_mul (pow_nonneg hC _),←eLpNorm_pow4_integral hf,ENNReal.ofReal_pow hC,←mul_pow] at HH
  by_contra! hn
  exact (not_le.mpr (ENNReal.rpow_lt_rpow hn (by norm_num:0<(4:ℝ)))) (by simpa [ENNReal.rpow_natCast] using HH)

theorem actual_polygon_integrable_upper :
    ∃ C:ℝ,0<C∧∀ {N:ℕ},3≤N→∀ (α:ℝ) (f:Plane→ℂ) (hf:Integrable f)
      (hf2:MemLp f 2 volume),MemLp f 4 volume→
      eLpNorm (T (polygonSymbol N α) (hf2.toLp f)) 4 volume≤
        ENNReal.ofReal (C*Real.log (2+(N:ℝ)))*eLpNorm f 4 volume:=by
  obtain ⟨D,hD,HD⟩:=actual_regular_polygon_spectral_upper
  obtain ⟨K,hK,HK⟩:=cutPhysical_fourth
  let C:=Real.sqrt (Real.sqrt (D*K))
  have hC:0<C:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (mul_pos hD hK))
  have hC4:C^4=D*K:=by unfold C; rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (mul_nonneg hD.le hK.le)]
  refine ⟨C,hC,?_⟩
  intro N hN α f hf hf2 hf4
  let s:=cutPhysicalSpectrum f hf
  let g:=(s.apply (polygonSymbol N α)).inverse
  have H1:=HD N hN α s
  have H2:=HK f hf hf2 hf4
  have hlog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have HH:(∫ x,‖g x‖^4)≤(C*Real.log (2+(N:ℝ)))^4*(∫ x,‖f x‖^4):=by
    refine H1.trans ((mul_le_mul_of_nonneg_left H2 (by positivity)).trans_eq ?_)
    rw [mul_pow,hC4]
    ring
  have H:=fourth_bound_norm hf4 (s.apply (polygonSymbol N α)).inverse_mem4 (mul_nonneg hC.le hlog) HH
  rw [cutPhysical_polygon_eq hf hf2 hN α,s.T_eq]
  exact (eLpNorm_congr_ae (s.apply (polygonSymbol N α)).inverse_ae).symm.trans_le H

/-- Full physical L²∩L⁴ bound, including all measurable input of finite
fourth norm, by actual spatial truncations and genuine Fourier L²
continuity. There is no compact-frequency assumption on the data. -/
theorem actual_polygon_endpoint_four :
    ∃ C:ℝ,0<C∧∀ (N:ℕ),3≤N→∀ α:ℝ,
      EndpointBound (polygonSymbol N α) 4 (ENNReal.ofReal (C*Real.log (2+(N:ℝ)))):=by
  obtain ⟨C,hC,HC⟩:=actual_polygon_integrable_upper
  refine ⟨C,hC,?_⟩
  intro N hN α
  unfold EndpointBound
  intro f hf
  norm_num at hf ⊢
  let m:=polygonSymbol N α
  let K:=ENNReal.ofReal (C*Real.log (2+(N:ℝ)))
  have hf2:=Lp.memLp f
  let g:=fun n=>(spatialTrunc_mem hf2 n).toLp (spatialTrunc f n)
  have hg:Tendsto g atTop (𝓝 f):=by
    have H:=spatialTrunc_tendsto_L2 hf2
    rw [Lp.toLp_coeFn f hf2] at H
    exact H
  have Htg:Tendsto (fun n=>T m (g n)) atTop (𝓝 (T m f)):=(TContinuous m).continuous.tendsto _ |>.comp hg
  obtain ⟨k,hk,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp Htg).exists_seq_tendsto_ae
  have H:=Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n=>Lp.aestronglyMeasurable (T m (g (k n)))) (⇑(T m f)) hAE (p:=4)
  have Hn:∀ n,eLpNorm (T m (g n)) 4 volume≤K*eLpNorm f 4 volume:=by
    intro n
    have H:=HC hN α (spatialTrunc f n) (spatialTrunc_int hf2 n) (spatialTrunc_mem hf2 n) (spatialTrunc_mem hf n)
    exact H.trans (mul_le_mul_left' (eLpNorm_indicator_le f) K)
  exact H.trans (liminf_le_of_frequently_le' (Eventually.of_forall (fun n=>Hn (k n))).frequently)

end
end R210.Actual
