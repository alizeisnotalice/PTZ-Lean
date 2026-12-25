import R17.SweepPairing
import R17.BallDensity

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvgDerivative_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    {B:ℝ} (hB:0≤B) (hDb:∀y,‖fderiv ℝ g y‖≤B)
    (c u:X d) (r:ℝ) :
    ‖unitAvgDerivative g c r u‖≤B*‖u‖ := by
  rw [unitAvgDerivative_apply hg,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  have hI : IntegrableOn (fun z=>fderiv ℝ g (c+r • z) u) (ball 0 1) volume :=
    ((hg.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun z:X d=>c+r • z) by fun_prop)).clm_apply continuous_const
      |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hm : (∫ z in ball (0:X d) 1,‖fderiv ℝ g (c+r • z) u‖ ∂volume)≤
      ∫ _z in ball (0:X d) 1,B*‖u‖ ∂volume :=
    setIntegral_mono_on hI.norm (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball (fun z _=> ((fderiv ℝ g (c+r • z)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _)))
  have hnorm := (norm_integral_le_integral_norm _).trans hm
  have H := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr
    (show 0≤(volume (ball (0:X d) 1)).toReal from ENNReal.toReal_nonneg))
  rw [setIntegral_const,Measure.real_def,smul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ (unitVolume_real_pos d).ne',one_mul] at H
  exact H

/-- Kernel of one literal directional term in the moving-centre average. -/
def actualMovingTerm (f:X d→ℝ) (c w b:X d) (r ε t:ℝ) (y:X d):ℝ :=
  sweptKernel f (fun s=>ballDensity d r (s-c)) ε (-w-ε • b) y t

/-- This theorem exactly rewrites a true directional swept kernel paired
with a spatial gradient into the actual weighted moving-center derivative
integral, including both orders of integration and the ball normalization.
It is the Fubini bridge necessary for source §3. -/
theorem actualMovingTerm_pair {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) {r t ε:ℝ} (hr:0<r) (ht:0≤t) :
    (∫ y, fderiv ℝ g y u*actualMovingTerm f c w b r ε t y ∂volume) =
      ∫ z,f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g
        (c+l • velocity w b ε z) r u) 0 t volume ∂volume := by
  let H:X d→ℝ:=fun y=>fderiv ℝ g y u
  have hHc:Continuous H := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hH:Integrable H volume:=hHc.integrable_of_hasCompactSupport (hS.fderiv_apply (𝕜:=ℝ) u)
  have hHm:=hHc.measurable
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  let B:ℝ:=(volume (ball (0:X d) r)).toReal⁻¹
  have hκ:Measurable κ := (ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hB:0≤B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hKb:∀y,‖κ y‖≤B := fun y=>(ballDensity_bound d r (y-c)).2
  change (∫ y,H y*sweptKernel f κ ε (-w-ε • b) y t ∂volume)=_
  rw [sweptKernel_pair_swap hf hfm hH hHm hκ hB hKb]
  have heq (l:ℝ) (z:X d):
      (∫ y,H y*κ (y+l • (-w-ε • b)+(ε*l) • z) ∂volume) =
      unitAvgDerivative g (c+l • velocity w b ε z) r u := by
    rw [unitAvgDerivative_ballDensity hg (c+l • velocity w b ε z) u hr]
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    change H y*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=_
    have htEq:y+l • (-w-ε • b)+(ε*l) • z-c=
        y-(c+l • velocity w b ε z):=by
      unfold velocity
      simp only [smul_sub,smul_neg,smul_add,smul_smul]
      rw [mul_comm ε l]
      abel
    rw [htEq]
  simp_rw [heq]
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:ℝ×X d→ℝ:=fun p=>unitAvgDerivative g (c+p.1 • velocity w b ε p.2) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_unitAvgDerivative hg r).comp
      (show Continuous (fun p:ℝ×X d=>c+p.1 • velocity w b ε p.2) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤C*‖u‖:=fun p=>unitAvgDerivative_bound hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=μ) (ν:=volume)
    h1 hf measurable_const hfm hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:ℝ×X d=>f p.2*D p) (μ.prod volume) := by
    simpa only [one_mul] using hi
  change (∫ l,∫ z,f z*D (l,z) ∂volume ∂μ)=_
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ l in Ioc 0 t, f z*unitAvgDerivative g (c+l • velocity w b ε z) r u ∂volume)=
      f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g (c+l • velocity w b ε z) r u) 0 t volume
  rw [intervalIntegral.integral_of_le ht,←integral_const_mul]

end
end R17
