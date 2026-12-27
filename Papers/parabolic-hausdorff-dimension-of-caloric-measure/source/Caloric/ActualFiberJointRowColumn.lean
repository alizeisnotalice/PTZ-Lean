import Caloric.ActualJointSlicedInterpolation

/-! Exact positive joint transfer through an independently
integrated external parameter and common coordinate/Jacobian
conversion. Row and column bounds are transported directly as
measure/test inequalities; no nonmeasurable selection of the
fiberwise output RN density. The actual renewal prefix and
normalization theorems instantiate the three exact test
identities. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000
variable {W X Y U V:Type*}
  [MeasurableSpace W][MeasurableSpace X][MeasurableSpace Y]
  [MeasurableSpace U][MeasurableSpace V]

/-- A full averaged joint identity, and the matching output
reference identity with the same Jacobian, transport each
actual normalized row measure inequality to the original
output reference. -/
theorem actual_fiber_joint_row
    (μ:Measure W)(ν:Measure Y)(ν':Measure V)
    (R:Measure (Y×X))(S:W→Measure (V×U))(d:ℝ≥0∞)
    (Ymap:W→V→Y)(Xmap:W→U→X)(hY:∀w,Measurable (Ymap w))
    (A:Y→ℝ≥0∞)(a:W→V→ℝ≥0∞)(hA:Measurable A)
    (hAlign:∀w v,A (Ymap w v)=a w v)
    (ha:∀w,Measurable (a w))
    (hJ:∀H:Y×X→ℝ≥0∞,Measurable H→
      (∫⁻z,H z∂R)=d*∫⁻w,∫⁻z,H (Ymap w z.1,Xmap w z.2)∂S w∂μ)
    (hRef:∀H:Y→ℝ≥0∞,Measurable H→
      (∫⁻y,H y∂ν)=d*∫⁻w,∫⁻v,H (Ymap w v)∂ν'∂μ)
    (hRow:∀w,(S w).fst≤ν'.withDensity (a w)):
    R.fst≤ν.withDensity A:=by
  have hTest(H:Y→ℝ≥0∞)(hH:Measurable H):
      (∫⁻y,H y∂R.fst)≤∫⁻y,A y*H y∂ν:=by
    rw [Measure.fst,lintegral_map hH measurable_fst]
    change (∫⁻z,(H∘Prod.fst) z∂R)≤∫⁻y,(A*H) y∂ν
    rw [hJ _ (hH.comp measurable_fst),hRef _ (hA.mul hH)]
    apply mul_le_mul_right
    apply lintegral_mono
    intro w
    let F:V→ℝ≥0∞:=H∘Ymap w
    have hF:Measurable F:=hH.comp (hY w)
    change (∫⁻z,F z.1∂S w)≤∫⁻v,A (Ymap w v)*F v∂ν'
    rw [←lintegral_map hF measurable_fst]
    change (∫⁻v,F v∂(S w).fst)≤_
    simp_rw [hAlign]
    exact (lintegral_mono' (hRow w) le_rfl).trans_eq
      (lintegral_withDensity_eq_lintegral_mul _ (ha w) hF)
  apply Measure.le_iff.mpr
  intro E hE
  let H:=E.indicator (fun _:Y=>(1:ℝ≥0∞))
  have hH:Measurable H:=measurable_const.indicator hE
  have h:=hTest H hH
  change (∫⁻y,H y∂R.fst)≤∫⁻y,(A*H) y∂ν at h
  rw [←lintegral_withDensity_eq_lintegral_mul _ hA hH] at h
  change (∫⁻y,E.indicator (1:Y→ℝ≥0∞) y∂R.fst)≤∫⁻y,E.indicator (1:Y→ℝ≥0∞) y∂ν.withDensity A at h
  rwa [lintegral_indicator_one hE,lintegral_indicator_one hE] at h

/-- Column estimates transported with the identical Jacobian.
Both old and new reference identities use the same d; there is
no additional factor from the old prefix or the finite labels. -/
theorem actual_fiber_joint_column
    (μ:Measure W)(ν:Measure X)(ν':Measure U)
    (R:Measure (Y×X))(S:W→Measure (V×U))(d:ℝ≥0∞)
    (Ymap:W→V→Y)(Xmap:W→U→X)(hX:∀w,Measurable (Xmap w))
    (A:Y→ℝ≥0∞)(a:W→V→ℝ≥0∞)(hA:Measurable A)
    (hAlign:∀w v,A (Ymap w v)=a w v)
    (hJ:∀H:Y×X→ℝ≥0∞,Measurable H→
      (∫⁻z,H z∂R)=d*∫⁻w,∫⁻z,H (Ymap w z.1,Xmap w z.2)∂S w∂μ)
    (hRef:∀H:X→ℝ≥0∞,Measurable H→
      (∫⁻x,H x∂ν)=d*∫⁻w,∫⁻u,H (Xmap w u)∂ν'∂μ)
    {p:ℝ}(K:ℝ≥0∞)
    (hCol:∀w (f:U→ℝ≥0∞),Measurable f→
      (∫⁻z,(a w z.1)^(p-1)*f z.2∂S w)≤K*∫⁻u,f u∂ν')
    (h:X→ℝ≥0∞)(hh:Measurable h)
    (hInt:Measurable (fun w=>∫⁻u,h (Xmap w u)∂ν')):
    (∫⁻z,(A z.1)^(p-1)*h z.2∂R)≤K*∫⁻x,h x∂ν:=by
  have hF:Measurable (fun z:Y×X=>(A z.1)^(p-1)*h z.2):=
    ((hA.comp measurable_fst).pow_const _).mul (hh.comp measurable_snd)
  rw [hJ _ hF,hRef h hh]
  simp_rw [hAlign]
  calc
    _≤d*∫⁻w,K*∫⁻u,h (Xmap w u)∂ν'∂μ:=by
      apply mul_le_mul_right
      apply lintegral_mono
      intro w
      exact hCol w (h∘Xmap w) (hh.comp (hX w))
    _=K*(d*∫⁻w,∫⁻u,h (Xmap w u)∂ν'∂μ):=by
      rw [lintegral_const_mul _ hInt]
      ac_rfl

end Caloric.Actual
