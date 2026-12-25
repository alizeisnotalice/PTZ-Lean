import R248.ActualSphereRadialPower
namespace R248.Actual
open Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereRegPower {d:ℕ} (a:Space d) (p r:ℝ) (x:Space d):ℝ :=
  (1-sphereCut (r/4) (r^2/16) (x-a))*sphereRadialPower a p x

lemma sphereRegPower_eq {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖): sphereRegPower a p r x=sphereRadialPower a p x := by
  unfold sphereRegPower
  have hpow:(r/4)^2+r^2/16≤‖x-a‖^2 := by
    have hh:=(sq_lt_sq₀ (by positivity:0≤r/2) (norm_nonneg (x-a))).mpr hx
    nlinarith [sq_nonneg r]
  rw [sphereCut_zero (by positivity) _ hpow,sub_zero,one_mul]

lemma sphereRegPower_eq_nhds {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereRegPower a p r =ᶠ[𝓝 x] sphereRadialPower a p := by
  have hOp : IsOpen {y:Space d|r/2<‖y-a‖}:=isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [hOp.mem_nhds hx] with y hy
  exact sphereRegPower_eq p hr hy

lemma sphereRegPower_contDiff {d:ℕ} (a:Space d) (p:ℝ) {r:ℝ} (hr:0<r) (n:ℕ∞):
    ContDiff ℝ n (sphereRegPower a p r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx:x=a
  · subst x
    have hEq:sphereRegPower a p r =ᶠ[𝓝 a] (fun _=>0) := by
      filter_upwards [Metric.ball_mem_nhds a (show 0<r/4 by positivity)] with y hy
      unfold sphereRegPower
      have hnorm:‖y-a‖≤r/4:=(by simpa [mem_ball,dist_eq_norm] using hy : ‖y-a‖<r/4).le
      rw [sphereCut_one (by positivity) (by positivity) _ hnorm,sub_self,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hEq
  · unfold sphereRegPower
    have hc : ContDiff ℝ n (fun y:Space d=>sphereCut (r/4) (r^2/16) (y-a)) :=
      (sphereCut_contDiff _ _).comp (contDiff_id.sub contDiff_const)
    exact (contDiffAt_const.sub hc.contDiffAt).mul (sphereRadialPower_contDiffAt hx p _)

lemma spherePartial_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i =ᶠ[𝓝 x] spherePartial g i := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact spherePartial_eventually_eq hy i
lemma sphereLaplacian_nhds_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g):
    sphereLaplacian f x=sphereLaplacian g x := by
  unfold sphereLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_eventually_eq (spherePartial_nhds_eq h i) i

lemma sphereRegPower_gradient {d:ℕ} {a x:Space d} (p:ℝ) {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereGradient (sphereRegPower a p r) x=sphereGradient (sphereRadialPower a p) x := by
  apply PiLp.ext
  intro i
  exact spherePartial_eventually_eq (sphereRegPower_eq_nhds p hr hx) i
lemma sphereRegFundamental_harmonic {d:ℕ} {a x:Space d} {r:ℝ} (hr:0<r)
    (hx:r/2<‖x-a‖):
    sphereLaplacian (sphereRegPower a (2-(d:ℝ)) r) x=0 := by
  rw [sphereLaplacian_nhds_eq (sphereRegPower_eq_nhds _ hr hx)]
  apply sphereFundamental_harmonic_off_pole
  intro he
  rw [he,sub_self,norm_zero] at hx
  linarith

#print axioms sphereRegFundamental_harmonic
end
end R248.Actual
