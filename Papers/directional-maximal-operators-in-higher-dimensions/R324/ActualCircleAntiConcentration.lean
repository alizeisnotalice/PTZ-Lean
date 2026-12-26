import R324.ActualCircleDensity
namespace R324
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma cos_sublevel_interval {t δ:ℝ}(ht:t∈Ioc (-π) π)(hδ:0≤δ)(h:|Real.cos t|≤δ):
    t∈Icc (π/2-π*δ/2) (π/2+π*δ/2) ∪ Icc (-π/2-π*δ/2) (-π/2+π*δ/2):=by
  have ht1:|t|≤π:=abs_le.mpr ⟨ht.1.le,ht.2⟩
  have ht2:abs (abs t - π/2)≤π/2:=abs_le.mpr ⟨by linarith [abs_nonneg t],by linarith⟩
  have hSin:=Real.mul_abs_le_abs_sin ht2
  rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg,Real.cos_abs] at hSin
  have hh:abs (abs t - π/2)≤π*δ/2:=by
    have h₁:(2/π)*abs (abs t - π/2)≤δ:=hSin.trans h
    have h₂:abs (abs t - π/2)≤δ/(2/π):=(le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h₁)
    rw [div_div_eq_mul_div] at h₂
    linarith
  obtain ⟨h1,h2⟩:=abs_le.mp hh
  by_cases ht0:0≤t
  · left
    rw [abs_of_nonneg ht0] at h1 h2
    exact ⟨by linarith,by linarith⟩
  · right
    rw [abs_of_nonpos (le_of_not_ge ht0)] at h1 h2
    exact ⟨by linarith,by linarith⟩

/-- Normalized Haar small-coordinate estimate with the actual sharp
linear coefficient 1 (Jordan bound). -/
theorem actual_circle_small_real {δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (z:ℂ).re ≤ δ}≤ENNReal.ofReal δ:=by
  let S:Set Circle:={z:Circle| abs (z:ℂ).re ≤ δ}
  have hSm:MeasurableSet S:=measurableSet_le (show Measurable (fun z:Circle=>(z:ℂ).re) from (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable).abs measurable_const
  change circleProb S≤_
  rw [←circleHaar_exp_interval,Measure.map_apply Circle.exp.continuous.measurable hSm,
    Measure.smul_apply,Measure.restrict_apply (Circle.exp.continuous.measurable hSm)]
  let U:=Icc (π/2-π*δ/2) (π/2+π*δ/2)
  let W:=Icc (-π/2-π*δ/2) (-π/2+π*δ/2)
  have hSub:((fun t:ℝ=>Circle.exp t) ⁻¹' S ∩ Ioc (-π) π)⊆U∪W:=by
    intro t ht
    have h:|Real.cos t|≤δ:=by
      have hh:|((Circle.exp t:Circle):ℂ).re|≤δ:=ht.1
      simpa [Circle.coe_exp,Complex.exp_mul_I] using hh
    exact cos_sublevel_interval ht.2 hδ h
  have hUW:volume (U∪W)≤ENNReal.ofReal (2*π*δ):=by
    refine (measure_union_le U W).trans ?_
    unfold U W
    rw [Real.volume_Icc,Real.volume_Icc]
    have h1:π/2+π*δ/2-(π/2-π*δ/2)=π*δ:=by ring
    have h2:-π/2+π*δ/2-(-π/2-π*δ/2)=π*δ:=by ring
    rw [h1,h2,←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hScale:(ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal (2*π*δ)=ENNReal.ofReal δ:=by
    have hE:ENNReal.ofReal (2*π*δ)=ENNReal.ofReal (2*π)*ENNReal.ofReal δ:=ENNReal.ofReal_mul (by positivity)
    rw [hE,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  change (ENNReal.ofReal (2*π))⁻¹*volume ((fun t:ℝ=>Circle.exp t) ⁻¹' S ∩ Ioc (-π) π)≤_
  exact (mul_le_mul_left' ((measure_mono hSub).trans hUW) _).trans_eq hScale

/-- Rotation-invariant small scalar projection of a unit direction. -/
theorem actual_circle_small_dot (w:ℂ)(hw:‖w‖=1){δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (((z:ℂ)*w).re) ≤ δ}≤ENNReal.ofReal δ:=by
  let u:Circle:=⟨w,by change w∈sphere (0:ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hw⟩
  let S:Set Circle:={z:Circle| abs (z:ℂ).re ≤ δ}
  have hS:MeasurableSet S:=measurableSet_le (show Measurable (fun z:Circle=>(z:ℂ).re) from (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable).abs measurable_const
  change circleProb ((fun z:Circle=>z*u) ⁻¹' S)≤_
  have hm:Measurable (fun z:Circle=>z*u):=measurable_id.mul_const u
  rw [←Measure.map_apply hm hS,map_mul_right_eq_self]
  exact actual_circle_small_real hδ
end
end R324
