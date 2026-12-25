import R136.BVIndicatorApprox
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def ballMeanOscillation {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):ℝ:=
  realBallMean (fun y=>|u y-realBallMean u x r|) x r

lemma ballMeanOscillation_nonneg {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):
    0≤ballMeanOscillation u x r:=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _=>abs_nonneg _)

/-- A nonvanishing mean oscillation forces positive codimension-one
variation density via the actual local BV Poincare inequality. -/
lemma ballMeanOscillation_density {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x:BVSpace (n+1)) {r δ:ℝ} (hr:0<r) (hδ:0<δ)
    (hmid:δ≤ballMeanOscillation u x r):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+2)*2^n))*(ENNReal.ofReal (2*r))^n≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let O:=ballMeanOscillation u x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  let B:ℝ:=(volume (ball x r)).toReal
  have hB:0<B:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have hBV:B=r^(n+1)*V:=by
    unfold B V
    rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hI:IntegrableOn (fun y=>|u y-realBallMean u x r|) (ball x r) volume:=
    ((localIntegrable_ball hu x r).sub (locallyIntegrable_const _ |>.integrableOn_isCompact (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall)).abs
  have hO:(∫ y in ball x r,|u y-realBallMean u x r|)=O*B:=by
    unfold O ballMeanOscillation realBallMean
    change (∫ y in ball x r,|u y-realBallMean u x r|)=B⁻¹*(∫ y in ball x r,|u y-realBallMean u x r|)*B
    field_simp [hB.ne']
  have H:=bv_poincare_ball hu G x hr (show r<2*r by linarith)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),hO] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (mul_nonneg (ballMeanOscillation_nonneg u x r) hB.le),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,hBV] at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ hr
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ r^(n+1)*V by positivity)
    rw [pow_succ] at Hreal HH
    rw [show (2:ℝ)^(n+2)=2^(n+1)*2 by rw [pow_succ]]
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+2)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+2)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

theorem actualBV_mean_oscillation_diffuse_ae {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (ν:Measure (BVSpace (n+1)))
    (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+2)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0<c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  have hA(k:ℕ):μH[(n:ℝ)] (A k)<⊤:=(codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne')
  have hN:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
  have hAE:∀ᵐ x ∂ν,x∉⋃k,A k:=by
    rw [ae_iff]
    have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
    rw [ee]
    exact hN
  filter_upwards [hAE] with x hx
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (ballMeanOscillation_nonneg u x r))
  · intro b hb
    obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
    have hk'' : a k < b:=hk'
    have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
    change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0<r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤G.mass (ball x r)) at hxk
    push_neg at hxk
    obtain ⟨ε,hε,hNo⟩:=hxk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
    have hmid:ballMeanOscillation u x r<a k:=by
      by_contra hn
      have hn':a k≤ballMeanOscillation u x r:=le_of_not_gt hn
      have H:=ballMeanOscillation_density hu G x hr (show 0<a k by unfold a;positivity) hn'
      exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0<r from hr)) (by linarith [show r<ε/2 from hrε]))) H
    exact hmid.trans hk''

end
end R136
