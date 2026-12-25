import R17.GridCancellation
import R17.BandLineEnergy
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma actualGradient_continuous {g:X d→ℝ} (hg:ContDiff ℝ 1 g):
    Continuous (gradient g) := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (X d)).symm.continuous.comp (hg.continuous_fderiv (by norm_num))

lemma actualGradient_compact {g:X d→ℝ} (hg:HasCompactSupport g):
    HasCompactSupport (gradient g) := by
  have H:Function.support (gradient g)⊆Function.support (fderiv ℝ g):=by
    intro y hy
    intro hz
    apply hy
    unfold gradient
    rw [hz,map_zero]
  exact (hg.fderiv (𝕜:=ℝ)).of_isClosed_subset isClosed_closure (closure_mono H)

lemma actualGradient_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g):
    Integrable (gradient g) volume :=
  (actualGradient_continuous hg).integrable_of_hasCompactSupport (actualGradient_compact hgc)

lemma gradient_directional_inner (g:X d→ℝ) (x w:X d):
    (InnerProductSpace.toDual ℝ (X d) w) (gradient g x)=fderiv ℝ g x w := by
  rw [InnerProductSpace.toDual_apply,real_inner_comm,←InnerProductSpace.toDual_apply]
  unfold gradient
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Actual compactly supported gradient fits inside a sufficiently
padded finite box at any prescribed finest positive scale. -/
theorem actualGradient_grid_enclosure {g:X d→ℝ} (hgc:HasCompactSupport g) {s₀:ℝ} (hs:0<s₀):
    ∃M:ℕ,0<M ∧ ∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ) := by
  obtain ⟨R,hR⟩:∃R:ℝ,tsupport (gradient g)⊆closedBall (0:X d) R:=
    (Metric.isBounded_iff_subset_closedBall (0:X d)).mp (actualGradient_compact hgc).isBounded
  obtain ⟨M,hM⟩:=exists_nat_gt (max 1 (R/s₀))
  have hM0:0<M:=by exact_mod_cast (lt_trans (by norm_num:0<(1:ℝ)) ((le_max_left _ _).trans_lt hM))
  refine ⟨M,hM0,?_⟩
  intro y hy i
  have hn:‖y‖≤R:=by simpa using hR (subset_tsupport _ hy)
  have h1:|y i|≤‖y‖:=PiLp.norm_apply_le y i
  have h2:R<s₀*(M:ℝ):=by
    have H: R/s₀<(M:ℝ):=(le_max_right _ _).trans_lt hM
    exact (div_lt_iff₀ hs).mp H |>.trans_eq (mul_comm _ _)
  exact h1.trans (hn.trans h2.le)

lemma scalar_directional_integrable {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) (w:X d):
    Integrable (fun y=>fderiv ℝ g y w) volume:=
  ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hgc.fderiv_apply (𝕜:=ℝ) w)

/-- Literal scalar directional mass of one tensor hat equals the
projection of its actual Bochner vector moment, so the residual sign
is dictated by the genuine grid unit direction. -/
theorem gridScalar_directional_mass {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s:ℝ} (hs:0<s) (p:Fin d→ℤ) (w:X d):
    (∫y,tensorHat s p y*fderiv ℝ g y w ∂volume)=
      (InnerProductSpace.toDual ℝ (X d) w) (gridVector s p (gradient g)) := by
  unfold gridVector
  rw [←ContinuousLinearMap.integral_comp_comm _ (tensorHat_smul_integrable (actualGradient_integrable hg hgc) hs p)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change tensorHat s p y*fderiv ℝ g y w=(InnerProductSpace.toDual ℝ (X d) w) (tensorHat s p y • gradient g y)
  rw [map_smul,smul_eq_mul,gradient_directional_inner]

lemma grid_directional_field_bound (g:X d→ℝ) (w:X d) (hw:‖w‖=1) (y:X d):
    |fderiv ℝ g y w|≤‖gradient g y‖ := by
  rw [←Real.norm_eq_abs,gradient_norm_eq]
  have H:‖fderiv ℝ g y w‖≤‖fderiv ℝ g y‖*‖w‖:=(fderiv ℝ g y).le_opNorm w
  rwa [hw,mul_one] at H

/-- The true gradient's scalar projection inherits the support enclosure
without any assumption on its sign. -/
lemma scalar_directional_box {g:X d→ℝ} {s₀:ℝ} {M:ℕ}
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (w:X d):
    ∀y,fderiv ℝ g y w≠0→ ∀i,|y i|≤ s₀*(M:ℝ) := by
  intro y hy
  apply hbox y
  intro h
  apply hy
  rw [←gradient_directional_inner,h,map_zero]

/-- Actual source directional residual nonnegativity: the local
vector moment is a nonnegative mass times its unit direction, and
the scalar zero-mass cancellation preserves the projected integral. -/
theorem directional_residual_nonnegative {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M:ℕ)
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (e w:X d) (k:ℕ) (p:LatticeIndex d M)
    (hdir:0≤@inner ℝ _ _ w (gridDirection e (physicalScale s₀ k) p.1 (gradient g))):
    let hm:=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    let hI:=scalar_directional_integrable hg hgc w
    ∀y,0≤(cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hm hI hs M) k p).val y := by
  let hm:Measurable (fun y=>fderiv ℝ g y w):=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:=scalar_directional_integrable hg hgc w
  refine cancellationResidual_sign _ _ _ _ _ ?_
  simp_rw [gridScalar_raw_identity hm hI hs M (scalar_directional_box hbox w) k p]
  rw [gridScalar_directional_mass hg hgc (physicalScale_pos hs k)]
  have H:=gridDirection_vector e (physicalScale s₀ k) p.1 (gradient g)
  rw [←H,map_smul,smul_eq_mul,InnerProductSpace.toDual_apply]
  exact mul_nonneg (gridMass_nonneg _ _ _) hdir

end
end R17
