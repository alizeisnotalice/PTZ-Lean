import R248.ActualSphereFluxLimit
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

lemma spherePartial_translate {d:ℕ} {f:Space d→ℝ} {a x:Space d}
    (hf:DifferentiableAt ℝ f (a+x)) (i:Fin d):
    spherePartial (fun y=>f (a+y)) i x=spherePartial f i (a+x) := by
  have h:=hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add a)
  have hh:HasFDerivAt (fun y=>f (a+y)) ((fderiv ℝ f (a+x)).comp (ContinuousLinearMap.id ℝ (Space d))) x:=h
  unfold spherePartial
  rw [hh.fderiv]
  simp

lemma sphereDivergence_translate {d:ℕ} {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a x:Space d):
    sphereDivergence (fun y=>F (a+y)) x=sphereDivergence F (a+x) := by
  unfold sphereDivergence
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_translate (((sphere_coord_proj_contDiff i).comp hF).differentiable le_rfl (a+x)) i

lemma sphere_ball_integral_translate {d:ℕ} (a:Space d) (R:ℝ) (f:Space d→ℝ):
    (∫ x in ball (0:Space d) R,f (a+x))= ∫ x in ball a R,f x := by
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  rw [←integral_add_left_eq_self (fun x=> (ball a R).indicator f x) a]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx:a+x∈ball a R ↔ x∈ball (0:Space d) R := by simp [mem_ball,dist_eq_norm]
  change (ball (0:Space d) R).indicator (fun x=>f (a+x)) x=(ball a R).indicator f (a+x)
  by_cases hh:x∈ball (0:Space d) R
  · rw [indicator_of_mem hh,indicator_of_mem (hx.mpr hh)]
  · rw [indicator_of_notMem hh,indicator_of_notMem (fun h=>hh (hx.mp h))]

theorem sphere_ball_flux_center {d:ℕ} (hd:0<d) {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a:Space d):
    (∫ x in ball a R,sphereDivergence F x)=
      R^(d-1)*(∫ u:UnitSphere d, ⟪(u:Space d),F (a+R • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_integral_translate a R (sphereDivergence F)]
  have hc : ContDiff ℝ 1 (fun y:Space d=>F (a+y)) := hF.comp (contDiff_const.add contDiff_id)
  have h:=sphere_ball_flux hd hR hc
  simp_rw [sphereDivergence_translate hF a] at h
  exact h

/-- Surface fluxes across two genuine nested balls agree whenever divergence
vanishes in their difference. No geometric integration premise is assumed. -/
theorem sphere_nested_flux {d:ℕ} (hd:0<d) {R δ:ℝ} (hR:0<R) (hδ:0<δ)
    {F:Space d→Space d} (hF:ContDiff ℝ 1 F) (a:Space d)
    (hsub:ball a δ⊆ball (0:Space d) R)
    (hzero:∀ x∈ball (0:Space d) R \ ball a δ,sphereDivergence F x=0) :
    R^(d-1)*sphereFluxAngular F R =
      δ^(d-1)*(∫ u:UnitSphere d,⟪(u:Space d),F (a+δ • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_flux hd hR hF,←sphere_ball_flux_center hd hδ hF a]
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hb:x∈ball a δ
  · rw [indicator_of_mem (hsub hb),indicator_of_mem hb]
  · rw [indicator_of_notMem hb]
    by_cases hB:x∈ball (0:Space d) R
    · rw [indicator_of_mem hB,hzero x ⟨hB,hb⟩]
    · exact indicator_of_notMem hB _

#print axioms sphere_nested_flux
end
end R248.Actual
