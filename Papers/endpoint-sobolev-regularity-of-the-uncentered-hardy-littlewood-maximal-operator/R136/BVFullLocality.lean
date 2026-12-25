import R136.BVLevelLocality
import R136.BVDifferencePolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_sub {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    {x:BVSpace d} {L M:ℝ} (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    strongApproxValue (fun z=>u z-w z) x (L-M):=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r=>posBallAvg (fun z=>ENNReal.ofReal |u z-L|) x r+
      posBallAvg (fun z=>ENNReal.ofReal |w z-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0) from by
      simpa only [add_zero] using hL.add hM) (Eventually.of_forall (fun _=>zero_le _))
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  calc
    _ ≤ (∫⁻ z in ball x r,ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|)/volume (ball x r):=by
      apply mul_le_mul_right'
      apply lintegral_mono
      intro z
      change ENNReal.ofReal |u z-w z-(L-M)| ≤ ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|
      rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),show u z-w z-(L-M)=u z-L-(w z-M) by ring]
      apply ENNReal.ofReal_le_ofReal
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (u z-L) (-(w z-M))
    _=_:=by
      rw [lintegral_add_left' ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal.restrict)]
      exact ENNReal.add_div

/-- Locality of the genuine vector derivative of two BV functions on any
measurable set where their finite strong approximate values agree. -/
theorem actualBV_vectorDensity_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    pullPolar G (G.mass+H.mass)=ᵐ[(G.mass+H.mass).restrict A] pullPolar H (G.mass+H.mass):=by
  have hzero:=actualBV_mass_zero_strongLevel (hu.sub hw) (differencePolar hu hw G H) hA
    (fun x hx=>by
      obtain ⟨L,hL,hM⟩:=hcontact x hx
      simpa only [_root_.sub_self] using strongApproxValue_sub hu hw hL hM)
  change vectorDensity (G.mass+H.mass) (differenceDensity G H) A=0 at hzero
  have hF:Measurable (differenceDensity G H):=
    (pullPolar_measurable G _).sub (pullPolar_measurable H _)
  filter_upwards [vectorDensity_zero_ae hF hA hzero] with x hx
  exact sub_eq_zero.mp hx

theorem actualBV_mass_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    G.mass.restrict A=H.mass.restrict A:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hv:=actualBV_vectorDensity_eq_on_strongContact hu hw G H hA hcontact
  have hrn:G.mass.rnDeriv μ=ᵐ[μ.restrict A]H.mass.rnDeriv μ:=by
    filter_upwards [hv,ae_restrict_of_ae (pullPolar_norm G μ hG),ae_restrict_of_ae (pullPolar_norm H μ hH),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.mass μ),ae_restrict_of_ae (Measure.rnDeriv_lt_top H.mass μ)] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  rw [←Measure.withDensity_rnDeriv_eq G.mass μ hG,←Measure.withDensity_rnDeriv_eq H.mass μ hH,
    restrict_withDensity hA,restrict_withDensity hA,withDensity_congr_ae hrn]

end
end R136
