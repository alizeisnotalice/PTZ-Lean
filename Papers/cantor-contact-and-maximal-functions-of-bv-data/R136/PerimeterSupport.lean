import R136.PerimeterPolarFlux
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma setIndicator_complement {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):
    setIndicator Eᶜ x=1-setIndicator E x:=by
  unfold setIndicator
  by_cases hx:x∈E <;> simp [hx]

def complementPerimeterPolar {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):PolarGradient univ (setIndicator Eᶜ):=
  let H:=negativePolar (subtractConstantPolar (setIndicator_localIntegrable hE) G 1)
  let he: (fun x=> -(setIndicator E x-1))=setIndicator Eᶜ:=by
    funext x
    rw [setIndicator_complement]
    ring
  polarGradient_ae_congr H (Eventually.of_forall fun x=>congrFun he x)

lemma complementPerimeterPolar_mass {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):(complementPerimeterPolar hE G).mass=G.mass:=rfl
lemma complementPerimeterPolar_field {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):(complementPerimeterPolar hE G).polar=fun y=>-G.polar y:=rfl

/-- A true nonzero perimeter ball must contain positive Lebesgue measure of
both phases. This uses actual distributional locality at constant values. -/
theorem perimeter_support_both_phases {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r:ℝ} (hr:0<r) (hG:0<G.mass (ball x r)):
    0<perimeterVolume E x r:=by
  have hV:volume (E∩ball x r)≠⊤:=((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  apply ENNReal.toReal_pos ?_ hV
  intro hZero
  have hS:∀ y∈ball x r,strongApproxValue (setIndicator E) y 0:=by
    intro y hy
    obtain ⟨ε,hε,hSub⟩:=Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hy)
    unfold strongApproxValue
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    symm
    simp_rw [sub_zero]
    have hSub':ball y s∩E⊆E∩ball x r:=fun z hz=>⟨hz.2,hSub (ball_subset_ball hs.2.le hz.1)⟩
    have hEs:volume (ball y s∩E)=0:=measure_mono_null hSub' hZero
    have hh:∀z,|setIndicator E z|=setIndicator E z:=fun z=>abs_of_nonneg (setIndicator_bounds E z).1
    simp_rw [hh]
    rw [indicator_posAvg_density hE y s,hEs,ENNReal.zero_div]
  exact hG.ne' (actualBV_mass_zero_strongLevel (setIndicator_localIntegrable hE) G measurableSet_ball hS)

lemma perimeter_support_complement_positive {d:ℕ} [Nonempty (Fin d)]
    {E:Set (BVSpace d)} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x:BVSpace d) {r:ℝ} (hr:0<r) (hG:0<G.mass (ball x r)):
    0<perimeterVolume Eᶜ x r:=
  perimeter_support_both_phases hE.compl (complementPerimeterPolar hE G) x hr hG

lemma perimeterVolume_le_ball {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d) (r:ℝ):
    perimeterVolume E x r≤(volume (ball x r)).toReal:=
  ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)

lemma perimeterVolume_tendsto_zero {d:ℕ} [Nonempty (Fin d)] (E:Set (BVSpace d)) (x:BVSpace d):
    Tendsto (perimeterVolume E x) (𝓝[>] 0) (𝓝 0):=by
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have H:Tendsto (fun r:ℝ=>r^d*(unitVolume d).toReal) (𝓝[>] 0) (𝓝 0):=by
    have HC:Continuous (fun r:ℝ=>r^d*(unitVolume d).toReal):=by fun_prop
    have H':ContinuousWithinAt (fun r:ℝ=>r^d*(unitVolume d).toReal) (Ioi 0) 0:=HC.continuousAt.continuousWithinAt
    simpa [zero_pow hd.ne'] using H'.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    (Eventually.of_forall fun r=>perimeterVolume_nonneg E x r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have HH:=perimeterVolume_le_ball E x r
  rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (show 0≤r from hr.le) _)] at HH
  exact HH

lemma perimeterVolume_radius_continuousOn {d:ℕ} [Nonempty (Fin d)] {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (x:BVSpace d):ContinuousOn (perimeterVolume E x) (Ioi 0):=by
  have H:=realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x
  have hV:ContinuousOn (fun r:ℝ=>(volume (ball x r)).toReal) (Ioi 0):=by
    intro r hr
    have HC:ContinuousAt ENNReal.toReal (volume (ball x r)):=ENNReal.continuousAt_toReal measure_ball_lt_top.ne
    exact (HC.comp (f:=fun s:ℝ=>volume (ball x s)) (volume_ball_continuousAt x hr)).continuousWithinAt
  apply (H.mul hV).congr
  intro r hr
  have hV':(volume (ball x r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume _ hr).ne',measure_ball_lt_top.ne⟩
  change (volume (E∩ball x r)).toReal=(volume (ball x r)).toReal⁻¹*(∫ y in ball x r,E.indicator (fun _=>(1:ℝ)) y)*(volume (ball x r)).toReal
  rw [integral_indicator hE,integral_const,smul_eq_mul,Measure.real_def,
    Measure.restrict_apply_univ,Measure.restrict_apply hE]
  change (volume (E∩ball x r)).toReal=(volume (ball x r)).toReal⁻¹*((volume (E∩ball x r)).toReal*1)*(volume (ball x r)).toReal
  field_simp [hV']

end
end R136
