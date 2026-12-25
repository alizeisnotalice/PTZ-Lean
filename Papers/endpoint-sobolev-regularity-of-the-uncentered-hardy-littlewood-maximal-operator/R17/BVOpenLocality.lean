import R136.BVFullLocality
import R136.BlowupNormalize
import R136.BVActualDiffuse
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Almost-everywhere local constancy implies a true strong approximate
value at every interior point, including points on Lebesgue null sets. -/
lemma strongApproxValue_of_ae_local_constant {d:ℕ}{u:BVSpace d→ℝ}{O:Set (BVSpace d)}
    (hO:IsOpen O){m:ℝ}(he:u=ᵐ[(volume:Measure (BVSpace d)).restrict O]fun _=>m)
    {x:BVSpace d}(hx:x∈O):strongApproxValue u x m:=by
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  unfold strongApproxValue
  apply (tendsto_const_nhds (x:=(0:ℝ≥0∞))).congr'
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  unfold posBallAvg
  have H:u=ᵐ[(volume:Measure (BVSpace d)).restrict (ball x r)]fun _=>m:=
    he.filter_mono (ae_mono (Measure.restrict_mono ((ball_subset_ball hr.2.le).trans hsub) le_rfl))
  have heq:(fun z=>ENNReal.ofReal |u z-m|)=ᵐ[(volume:Measure (BVSpace d)).restrict (ball x r)]fun _=>0:=by
    filter_upwards [H] with y hy
    simp [hy]
  rw [lintegral_congr_ae heq,lintegral_zero];simp [div_eq_mul_inv]

/-- Actual local equality of variation measures when two BV data differ
by a constant almost everywhere on an open set. No continuity at jumps
or Cantor points is required. -/
theorem actualBV_mass_eq_on_open_const_difference {d:ℕ}[Nonempty (Fin d)]
    {u w:BVSpace d→ℝ}(hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u)(H:PolarGradient univ w)
    {O:Set (BVSpace d)}(hO:IsOpen O){m:ℝ}
    (he:(fun x=>u x-w x)=ᵐ[(volume:Measure (BVSpace d)).restrict O]fun _=>m):
    G.mass.restrict O=H.mass.restrict O:=by
  let D:=differencePolar hu hw G H
  let D':=subtractConstantPolar (hu.sub hw) D m
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hzero:=actualBV_mass_zero_strongLevel (datum_sub_const_locallyIntegrable (hu.sub hw) m)
    D' hO.measurableSet (fun x hx=>by
      simpa only [sub_self] using strongApproxValue_sub_const (strongApproxValue_of_ae_local_constant hO he hx) m)
  change vectorDensity μ (differenceDensity G H) O=0 at hzero
  have hF:Measurable (differenceDensity G H):=(pullPolar_measurable G _).sub (pullPolar_measurable H _)
  have hv:pullPolar G μ=ᵐ[μ.restrict O]pullPolar H μ:=by
    filter_upwards [vectorDensity_zero_ae hF hO.measurableSet hzero] with x hx
    exact sub_eq_zero.mp hx
  have hrn:G.mass.rnDeriv μ=ᵐ[μ.restrict O]H.mass.rnDeriv μ:=by
    filter_upwards [hv,ae_restrict_of_ae (pullPolar_norm G μ hG),ae_restrict_of_ae (pullPolar_norm H μ hH),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.mass μ),ae_restrict_of_ae (Measure.rnDeriv_lt_top H.mass μ)] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  rw [←Measure.withDensity_rnDeriv_eq G.mass μ hG,←Measure.withDensity_rnDeriv_eq H.mass μ hH,
    restrict_withDensity hO.measurableSet,restrict_withDensity hO.measurableSet,withDensity_congr_ae hrn]

end
end R17
