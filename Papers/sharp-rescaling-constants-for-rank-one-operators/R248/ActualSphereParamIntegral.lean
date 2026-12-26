import R248.ActualSphereFluxIdentity
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereParamIntegral_cont {d:ℕ} {G:ℝ×UnitSphere d→ℝ} (hG:Continuous G):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,G (r,u) ∂sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1<r) (by linarith : r<r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_integrable_cont {d:ℕ} {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphereAngular_scalar_cont {d:ℕ} {F:Space d→ℝ} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,F (a+r • u.1) ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>F (a+p.1 • p.2.1))
    (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))

lemma sphereAngular_vector_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,⟪u.1,F (a+r • u.1)⟫_ℝ ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>⟪p.2.1,F (a+p.1 • p.2.1)⟫_ℝ)
    ((continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))

end
end R248.Actual
