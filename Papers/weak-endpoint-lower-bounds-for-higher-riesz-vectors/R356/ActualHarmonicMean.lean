import R356.ActualHarmonicPolynomial
import R248.ActualSphereParamDeriv
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def sphereMean {d:ℕ} (f:Space d→ℝ) (a:Space d) (r:ℝ):ℝ:=
  ∫ u:UnitSphere d,f (a+r • u.1) ∂sphereProb d

lemma sphereMean_hasDeriv {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (a:Space d) (r:ℝ):
    HasDerivAt (sphereMean f a)
      (∫ u:UnitSphere d,⟪u.1,sphereGradient f (a+r • u.1)⟫_ℝ ∂sphereProb d) r:=by
  have hG:Continuous (sphereGradient f):=(contDiff_iff_contDiffAt.mpr (fun _=>
    sphereGradient_contDiffAt hf.contDiffAt (show 1+1≤(⊤:WithTop ℕ∞) by simp)) : ContDiff ℝ 1 (sphereGradient f)).continuous
  unfold sphereMean
  apply sphereParam_hasDeriv hd (x:=r) (a:=r-1) (b:=r+1)
    (F:=fun t u=>f (a+t • u.1))
    (G:=fun t u=>⟪u.1,sphereGradient f (a+t • u.1)⟫_ℝ) (by linarith) (by linarith)
  · exact (hf.continuous.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))).continuousOn
  · exact ((continuous_subtype_val.comp continuous_snd).inner
      (hG.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))).continuousOn
  · intro s hs u
    have h:=((hasDerivAt_id s).smul_const u.1).const_add a
    have H:=((hf.differentiable (by simp) (a+s • u.1)).hasFDerivAt).comp_hasDerivAt s h
    simpa only [one_smul,sphere_fderiv_inner,real_inner_comm (sphereGradient f _) u.1] using H

lemma gradient_divergence {d:ℕ} (f:Space d→ℝ) (x:Space d):
    sphereDivergence (sphereGradient f) x=sphereLaplacian f x:=by
  unfold sphereDivergence sphereLaplacian
  simp only [sphereGradient_apply]

/-- Actual spherical mean derivative equals the ordinary ball integral of
the Euclidean Laplacian, with its exact radial factor. -/
theorem sphereMean_deriv_flux {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:ContDiff ℝ ⊤ f)
    (a:Space d) {r:ℝ} (hr:0<r):
    (∫ x in ball a r,sphereLaplacian f x)=r^(d-1)*sphereArea d*deriv (sphereMean f a) r:=by
  have hG:ContDiff ℝ 1 (sphereGradient f):=contDiff_iff_contDiffAt.mpr (fun _=>
    sphereGradient_contDiffAt hf.contDiffAt (by simp))
  have h:=sphere_ball_flux_center hd hr hG a
  simp_rw [gradient_divergence] at h
  rw [sphereSurface_integral_eq hd,←(sphereMean_hasDeriv hd hf a r).deriv] at h
  linarith

theorem harmonic_mean_value {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (a:Space d) {r:ℝ} (hr:0≤r):sphereMean f a r=f a:=by
  have hD:∀ t:ℝ,HasDerivAt (sphereMean f a)
      (∫ u:UnitSphere d,⟪u.1,sphereGradient f (a+t • u.1)⟫_ℝ ∂sphereProb d) t:=
    sphereMean_hasDeriv hd hf.1.smooth a
  have hDer:∀ t>0,deriv (sphereMean f a) t=0:=by
    intro t ht
    have h:=sphereMean_deriv_flux hd hf.1.smooth a ht
    simp only [hf.2,integral_zero] at h
    have hpos:0<t^(d-1)*sphereArea d:=mul_pos (pow_pos ht _) (sphereArea_pos hd)
    exact (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
  have hEq:∀ t>0,sphereMean f a t=sphereMean f a 1:=by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
      (fun x _=>(hD x).differentiableAt.differentiableWithinAt) (fun x hx=>hDer x hx) ht (Set.mem_Ioi.mpr (show (0:ℝ)<1 from zero_lt_one))
  have hLim:Tendsto (sphereMean f a ∘ fluxEps) atTop (𝓝 (sphereMean f a 0)):=
    (hD 0).continuousAt.tendsto.comp fluxEps_tendsto
  have h0:sphereMean f a 0=sphereMean f a 1:=
    tendsto_nhds_unique hLim (tendsto_const_nhds.congr (fun n=>(hEq _ (fluxEps_pos n)).symm))
  have hMean:sphereMean f a 0=f a:=by
    unfold sphereMean
    simp [sphereProb_univ hd,Measure.real]
  by_cases he:r=0
  · simpa [he] using hMean
  · exact (hEq r (lt_of_le_of_ne hr (Ne.symm he))).trans (h0.symm.trans hMean)

end
end R356.Actual
