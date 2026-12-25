import R248.ActualSphereCutoff
import R248.ActualSpherePolarRadial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

lemma sphereDivergence_cont {d:ℕ} {F:Space d→Space d} (hF:ContDiff ℝ 1 F):
    Continuous (sphereDivergence F) := by
  unfold sphereDivergence
  apply continuous_finset_sum
  intro i hi
  have hc : ContDiff ℝ 1 (fun x=>F x i):= (sphere_coord_proj_contDiff i).comp hF
  unfold spherePartial
  exact (hc.continuous_fderiv le_rfl).clm_apply continuous_const
lemma spherePartial_contDiff_one {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 1 f) (i:Fin d):
    Continuous (spherePartial f i) := by
  unfold spherePartial
  exact (hf.continuous_fderiv le_rfl).clm_apply continuous_const

def sphereFluxTerm {d:ℕ} (R ε:ℝ) (F:Space d→Space d) (x:Space d):ℝ :=
  sphereCutSlope R ε x * ⟪x,F x⟫_ℝ

lemma sphereFluxTerm_cont {d:ℕ} (R ε:ℝ) {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxTerm R ε F) :=
  (sphereCutSlope_cont R ε).mul (continuous_id.inner hF)

lemma sphereFluxTerm_integrable {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d} (hF:Continuous F):
    Integrable (sphereFluxTerm R ε F) volume :=
  (sphereFluxTerm_cont R ε hF).integrable_of_hasCompactSupport
    (sphereCutSlope_hasCompactSupport R he).mul_right

/-- Actual whole-space smooth cutoff flux identity, proved by differentiating
true coordinate products and applying the verified whole-space derivative integral. -/
theorem sphere_cut_flux_identity {d:ℕ} (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x,sphereCut R ε x*sphereDivergence F x)= ∫ x,sphereFluxTerm R ε F x := by
  let G (i:Fin d) (x:Space d):ℝ:=sphereCut R ε x*F x i
  have hGc (i:Fin d):ContDiff ℝ 1 (G i) :=
    (sphereCut_contDiff R ε).mul ((sphere_coord_proj_contDiff i).comp hF)
  have hGs (i:Fin d):HasCompactSupport (G i) := (sphereCut_hasCompactSupport R he).mul_right
  have hGi (i:Fin d):Integrable (spherePartial (G i) i) volume :=
    (spherePartial_contDiff_one (hGc i) i).integrable_of_hasCompactSupport ((hGs i).fderiv_apply ℝ (sphereAxis i))
  have hz : (∫ x,∑ i:Fin d,spherePartial (G i) i x)=0 := by
    rw [integral_finset_sum _ (fun i hi=>hGi i)]
    simp_rw [sphere_integral_partial_zero (hGc _) (hGs _)]
    simp
  have hpoint (x:Space d):
      (∑ i:Fin d,spherePartial (G i) i x)=sphereCut R ε x*sphereDivergence F x-sphereFluxTerm R ε F x := by
    unfold G sphereDivergence sphereFluxTerm
    have hp (i:Fin d) : DifferentiableAt ℝ (fun y=>F y i) x:=
      ((sphere_coord_proj_contDiff i).comp hF).differentiable le_rfl x
    simp_rw [spherePartial_mul ((sphereCut_contDiff R ε (n:=1)).differentiable le_rfl x) (hp _),
      sphereCut_partial he,Finset.sum_add_distrib]
    rw [←Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum,PiLp.inner_apply]
    have heq : (∑ i:Fin d,x i*F x i) = ∑ i:Fin d,⟪x i,F x i⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [RCLike.inner_apply]
      simp [mul_comm]
    rw [heq]
    ring

  simp_rw [hpoint] at hz
  rw [integral_sub ((sphereCut_contDiff R ε (n:=1)).continuous.mul (sphereDivergence_cont hF) |>.integrable_of_hasCompactSupport
      (sphereCut_hasCompactSupport R he).mul_right)
    (sphereFluxTerm_integrable R he hF.continuous)] at hz
  exact sub_eq_zero.mp hz

def sphereFluxAngular {d:ℕ} (F:Space d→Space d) (r:ℝ):ℝ:=
  ∫ u:UnitSphere d,⟪(u:Space d),F (r • (u:Space d))⟫_ℝ ∂sphereSurface d

lemma sphereFluxAngular_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F):
    Continuous (sphereFluxAngular F) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let G : ℝ×UnitSphere d→ℝ := fun y=>⟪y.2.1,F (y.1 • y.2.1)⟫_ℝ
  have hG:Continuous G := by
    unfold G
    exact (continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1<r) (by linarith : r<r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_flux_polar {d:ℕ} (hd:0<d) (R:ℝ) {ε:ℝ} (he:0<ε) {F:Space d→Space d}
    (hF:Continuous F):
    (∫ x,sphereFluxTerm R ε F x) =
      ∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε) *
        (r^(d-1)*sphereFluxAngular F r) := by
  rw [sphere_polar_integral_radial_first hd (sphereFluxTerm_integrable R he hF)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0:0<r:=hr
  simp only [sphereFluxTerm,sphereCutSlope,sphereCutArg,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,
    sphere_unit_norm,mul_one,real_inner_smul_left]
  simp_rw [←mul_assoc,integral_const_mul]
  unfold sphereFluxAngular
  ring

#print axioms sphere_cut_flux_identity
#print axioms sphere_flux_polar
end
end R248.Actual
