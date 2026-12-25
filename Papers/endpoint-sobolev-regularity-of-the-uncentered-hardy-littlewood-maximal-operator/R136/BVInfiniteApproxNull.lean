import R136.BVHighLevelSmallPerimeter
import R136.BVVanishingDensityBudget
import R136.BVBoundedApproxReconstruct
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def approxPlusInfinity {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):=
  {x|∀ t:ℝ,strongApproxValue (superlevelIndicator u t) x 1}

lemma indicator_mean_tends_one {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    (h:strongApproxValue (setIndicator E) x 1):
    Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have HT:=strong_real_mean_error_tendsto (setIndicator_localIntegrable hE) h
  have hEq:(fun y:BVSpace d=>|setIndicator E y-1|)=(fun y=>1-setIndicator E y):=by
    funext y
    rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E y).2),neg_sub]
  rw [hEq] at HT
  have hT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=
    HT.congr' ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono
      (fun r hr=>setIndicator_complement_mean hE x hr))
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hT

lemma superlevel_mean_large_radius_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (hu:Integrable u volume)
    (x:BVSpace d) {r t:ℝ} (hr:0<r) (ht:0<t):
    realBallMean (setIndicator {y|t<u y}) x r ≤ (∫ y,‖u y‖)/(t*(volume (ball x r)).toReal):=by
  let E:Set (BVSpace d):={y|t<u y}
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hPt(y:BVSpace d):setIndicator E y≤‖u y‖/t:=by
    unfold setIndicator E
    by_cases hy:t<u y
    · rw [indicator_of_mem (show y∈{z|t<u z} from hy)]
      exact (le_div_iff₀ ht).mpr (by rw [one_mul,Real.norm_eq_abs];exact hy.le.trans (le_abs_self _))
    · rw [indicator_of_notMem (show y∉{z|t<u z} from hy)]
      exact div_nonneg (norm_nonneg _) ht.le
  have hU:∫ y,setIndicator E y ∂μ ≤ (∫ y,‖u y‖)/t:=by
    calc
      _ ≤ ∫ y,‖u y‖/t ∂μ:=integral_mono hI (hu.norm.integrableOn.div_const _) hPt
      _ = (∫ y,‖u y‖ ∂μ)/t:=integral_div _ _
      _ ≤ _:=div_le_div_of_nonneg_right (setIntegral_le_integral hu.norm (Eventually.of_forall fun _=>norm_nonneg _)) ht.le
  unfold realBallMean
  change V⁻¹*(∫ y,setIndicator E y ∂μ)≤(∫ y,‖u y‖)/(t*V)
  exact (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hV.le)).trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring)

/-- The set where an integrable BV function has strong approximate +∞
value has zero codimension-one Hausdorff measure. High level sets of
vanishing actual perimeter force a half-density ball of vanishing radius;
the varying-measure Vitali budget then vanishes. -/
theorem actualBV_plusInfinity_hausdorff_null {n:ℕ} {u:BVSpace (n+1)→ℝ} (hm:Measurable u)
    (hu:Integrable u volume) (G:PolarGradient univ u):
    μH[(n:ℝ)] (approxPlusInfinity u)=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0<r k:=by unfold r;positivity
  let V(k:ℕ):ℝ:=(volume (ball (0:BVSpace (n+1)) (r k))).toReal
  have hV(k:ℕ):0<V k:=ENNReal.toReal_pos (measure_ball_pos volume _ (hr k)).ne' measure_ball_lt_top.ne
  let R(k:ℕ):ℝ:=1+4*(∫ x,‖u x‖)/V k
  have hR(k:ℕ):0<R k:=by unfold R;positivity
  choose t ht H hH using (fun k:ℕ=>actualBV_high_level_small_perimeter hu.locallyIntegrable G (R k) (hr k))
  let E(k:ℕ):Set (BVSpace (n+1)):={y|t k<u y}
  have hE(k:ℕ):MeasurableSet (E k):=measurableSet_lt measurable_const hm
  have he(k:ℕ):superlevelIndicator u (t k)=setIndicator (E k):=by
    funext y
    unfold superlevelIndicator E setIndicator
    by_cases h:t k<u y <;> simp [h]
  let P(k:ℕ):PolarGradient univ (setIndicator (E k)):=he k ▸ H k
  have hPm(k:ℕ):(P k).mass univ≤ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k):=by
    change (he k ▸ H k : PolarGradient univ (setIndicator (E k))).mass univ≤_
    generalize he k = h
    cases h
    exact hH k
  have hMt:Tendsto (fun k=>(P k).mass univ) atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k)) ?_ (fun _=>zero_le _) hPm
    have HT:Tendsto (fun k=>6*((n+1:ℕ):ℝ)*r k) atTop (𝓝 0):=by
      simpa [r] using (tendsto_const_nhds (x:=6*((n+1:ℕ):ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
  let c:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)*(unitVolume (n+1)).toReal/(2^(n+1)*2^n))
  have hVol:0<(unitVolume (n+1)).toReal:=ENNReal.toReal_pos (unitVolume_pos (n+1)).ne' (unitVolume_ne_top (n+1))
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  apply hausdorff_null_of_vanishing_density_budget (fun k=>(P k).mass) hMt (fun k=>2*r k)
    (fun k=>mul_pos (by norm_num) (hr k))
    (by simpa [r] using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    (approxPlusInfinity u) hc ENNReal.ofReal_ne_top n
  intro k x hx
  let p:=realBallMean (setIndicator (E k)) x
  have hp:Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
    apply indicator_mean_tends_one (hE k)
    rw [←he]
    exact hx (t k)
  have hpR:p (r k)≤1/4:=by
    have h1:=superlevel_mean_large_radius_bound hm hu x (hr k) ((hR k).trans (ht k))
    rw [volume_ball_scale x (hr k),←volume_ball_scale (0:BVSpace (n+1)) (hr k)] at h1
    change p (r k)≤(∫ y,‖u y‖)/(t k*V k) at h1
    refine h1.trans ((div_le_iff₀ (mul_pos ((hR k).trans (ht k)) (hV k))).mpr ?_)
    have Ht:=ht k
    unfold R at Ht
    have HH:=mul_lt_mul_of_pos_right Ht (hV k)
    rw [add_mul,one_mul,div_mul_cancel₀ _ (hV k).ne'] at HH
    nlinarith [hV k]
  have hEv:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0<s ∧ s<r k ∧ 1/2<p s:=by
    exact (show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).and
      ((show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s<r k from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr k))).and (hp.eventually (Ioi_mem_nhds (by norm_num))))
  obtain ⟨s,hs,hsR,hps⟩:=hEv.exists
  have hpC:ContinuousOn p (Icc s (r k)):=
    (realBallMean_radius_continuousOn (setIndicator_localIntegrable (hE k)) x).mono (fun y hy=>hs.trans_le hy.1)
  obtain ⟨a,ha,hpa⟩:=intermediate_value_Icc' hsR.le hpC
    (show (1/2:ℝ)∈Icc (p (r k)) (p s) from ⟨by linarith, hps.le⟩)
  have ha0:0<a:=hs.trans_le ha.1
  have haR:a≤r k:=ha.2
  refine ⟨2*a,mul_pos (by norm_num) ha0,mul_le_mul_of_nonneg_left haR (by norm_num),?_⟩
  have hm: (1/4:ℝ)≤p a*(1-p a):=by rw [hpa];norm_num
  exact setIndicator_density_midpoint (hE k) (P k) x ha0 (by norm_num) hm

end
end R136
