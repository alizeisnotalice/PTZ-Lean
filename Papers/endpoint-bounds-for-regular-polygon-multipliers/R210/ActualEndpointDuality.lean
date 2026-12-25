import R210.ActualDualityTools
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000

/-- Genuine conjugate-exponent transfer on the physical L² Fourier
multiplier, with no duality principle assumed for an unspecified space.
The finite-ball dual tests are actual measurable L²∩Lq functions. -/
theorem actual_endpoint_dual_transfer (m:Symbol) (hm:CompactFrequency m)
    (hReal:∀ ξ,star (m ξ)=m ξ) {p q K:ℝ}
    (hpq:p.HolderConjugate q) (hK:0≤K)
    (H:EndpointBound m q (ENNReal.ofReal K)):
    EndpointBound m p (ENNReal.ofReal K):=by
  intro f hf
  let y:=pointwiseT m f
  let yN:=spatialTrunc y
  have hY:Measurable y:=(pointwiseT_continuous m hm f).measurable
  let B:=∫ ξ,‖m ξ*F f ξ‖
  have hB:∀ x,‖y x‖≤B:=pointwiseT_bound m hm f
  have hYn:∀ n,MemLp (yN n) (ENNReal.ofReal p) volume:=fun n=>bounded_spatialTrunc_mem hY hB _ n
  have hAE:y=ᵐ[volume] T m f:=pointwiseT_ae m hm f
  have hLim:∀ᵐ x ∂(volume:Measure Plane),Tendsto (fun n=>yN n x) atTop (𝓝 (y x)):=Eventually.of_forall fun x=>
    tendsto_const_nhds.congr' (by filter_upwards [spatialTrunc_pointwise y x] with n hn;exact hn.symm)
  have hBound:∀ n,eLpNorm (yN n) (ENNReal.ofReal p) volume≤ENNReal.ofReal K*eLpNorm f (ENNReal.ofReal p) volume:=by
    intro n
    let v:=dualTest p y n
    have hv2:MemLp v 2 volume:=dualTest_mem hpq.lt hY hB 2 n
    have hvq:MemLp v (ENNReal.ofReal q) volume:=dualTest_mem hpq.lt hY hB _ n
    let g:L2:=hv2.toLp v
    have hgq:MemLp g (ENNReal.ofReal q) volume:=hvq.ae_eq hv2.coeFn_toLp.symm
    have hTg:=H g hgq
    have hTgfinite:eLpNorm (T m g) (ENNReal.ofReal q) volume≠⊤:=ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgq.eLpNorm_ne_top) hTg
    have hTgq:MemLp (T m g) (ENNReal.ofReal q) volume:=⟨Lp.aestronglyMeasurable _,lt_top_iff_ne_top.mpr hTgfinite⟩
    let E:ℝ:=∫ x,‖yN n x‖^p
    have hE:0≤E:=integral_nonneg fun x=>Real.rpow_nonneg (norm_nonneg _) _
    have HNorm:(eLpNorm g (ENNReal.ofReal q) volume).toReal=E^(1/q):=by
      rw [eLpNorm_congr_ae hv2.coeFn_toLp,realLpNorm_eq hpq.symm.pos hvq]
      unfold E v yN
      simp_rw [dualTest_norm_rpow hpq]
    have Hpair:inner ℂ (T m f) g=↑E:=by
      rw [L2.inner_def]
      have hh:(fun x=>inner ℂ (T m f x) (g x))=ᵐ[volume] fun x=>↑(‖yN n x‖^p):=by
        filter_upwards [hAE,hv2.coeFn_toLp] with x hx hx'
        rw [←hx,hx',RCLike.inner_apply]
        exact dualTest_pair hpq.lt y n x
      rw [integral_congr_ae hh]
      exact integral_ofReal (𝕜:=ℂ) (f:=fun x:Plane=>‖yN n x‖^p) (μ:=volume)
    rw [T_real_self_adjoint m hReal] at Hpair
    have HH:=norm_pair_bound hpq f (T m g) hf hTgq
    rw [Hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE] at HH
    have Hnorm:(eLpNorm (T m g) (ENNReal.ofReal q) volume).toReal≤K*(eLpNorm g (ENNReal.ofReal q) volume).toReal:=by
      have HH:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgq.eLpNorm_ne_top) hTg
      rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at HH
    rw [HNorm] at Hnorm
    let A:=K*(eLpNorm f (ENNReal.ofReal p) volume).toReal
    have hA:0≤A:=mul_nonneg hK ENNReal.toReal_nonneg
    have Hfin:E≤A*E^(1/q):=HH.trans ((mul_le_mul_of_nonneg_left Hnorm ENNReal.toReal_nonneg).trans_eq (by unfold A;ring))
    have Hfin':(eLpNorm (yN n) (ENNReal.ofReal p) volume).toReal≤A:=by
      rw [realLpNorm_eq hpq.pos (hYn n)]
      exact dual_energy_divide hpq hE hA Hfin
    have Hfin'' := ENNReal.ofReal_le_ofReal Hfin'
    rw [ENNReal.ofReal_toReal (hYn n).eLpNorm_ne_top] at Hfin''
    unfold A at Hfin''
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at Hfin''
    exact Hfin''
  have Hfatou:=Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) (fun n=>(hYn n).aestronglyMeasurable) y hLim
  rw [←eLpNorm_congr_ae hAE]
  exact Hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hBound).frequently)

lemma polygon_symbol_real (N:ℕ) (α:ℝ) (ξ:Plane):star (polygonSymbol N α ξ)=polygonSymbol N α ξ:=by
  by_cases h:ξ∈polygon N α <;> simp [polygonSymbol,h]

theorem actual_polygon_endpoint_duality {N:ℕ} (hN:3≤N) (α:ℝ) {K:ℝ} (hK:0≤K):
    EndpointBound (polygonSymbol N α) 4 (ENNReal.ofReal K)↔
      EndpointBound (polygonSymbol N α) (4/3) (ENNReal.ofReal K):=by
  have hpq:(4:ℝ).HolderConjugate (4/3):=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  exact ⟨actual_endpoint_dual_transfer _ (polygonSymbol_compact hN α) (polygon_symbol_real N α) hpq.symm hK,
    actual_endpoint_dual_transfer _ (polygonSymbol_compact hN α) (polygon_symbol_real N α) hpq hK⟩

end
end R210.Actual
