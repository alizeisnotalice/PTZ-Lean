import R17.BallBandGradient
import R17.ProductIBP

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Every literal average vanishes if its samples miss the support. -/
theorem unitAvg_eq_zero_of_far {g:X d→ℝ} {R r:ℝ} (c:X d)
    (hS:tsupport g⊆closedBall 0 R) (hr:0≤r) (hc:R+r<‖c‖) :
    unitAvg g c r=0 := by
  unfold unitAvg R136.ballAvg
  have h : ∀ u∈ball (0:X d) 1,g (c+r • u)=0 := by
    intro u hu
    have hn:‖u‖<1:=by simpa using hu
    by_contra hnon
    have H:=hS (subset_tsupport g hnon)
    have H' : ‖c+r • u‖≤R:=by simpa using H
    have htri : ‖c‖≤‖c+r • u‖+‖r • u‖:=by simpa using norm_sub_le (c+r • u) (r • u)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    nlinarith [mul_le_mul_of_nonneg_left hn.le hr]
  rw [setIntegral_eq_zero_of_forall_eq_zero h,zero_div]

/-- True compact support of the continuum-centre, compact bounded-radius
signed ball band of a compactly supported input. -/
theorem signedBand_compactSupport {g:X d→ℝ} (hg:Continuous g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤Rmax) (hsub:J⊆Icc 0 Rmax):
    HasCompactSupport (signedBand J α g) := by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let T:=R+(1+α)*Rmax
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) T)
  intro x hx
  by_contra! hnot
  have hxR : T<‖x‖:=by
    apply lt_of_not_ge
    intro H;exact hnot (by simpa using H)
  have hzero : ∀ p∈bandParam J α,bandValue g x p=0 := by
    intro p hp
    have hr := (hsub hp.1).1
    have hrmax := (hsub hp.1).2
    have hb : ‖p.2‖≤α:=by simpa using hp.2
    have htri : ‖x‖≤‖x-p.1 • p.2‖+‖p.1 • p.2‖ := by
      simpa using norm_add_le (x-p.1 • p.2) (p.1 • p.2)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    have H: R+p.1<‖x-p.1 • p.2‖ := by
      dsimp [T] at hxR
      nlinarith [mul_le_mul_of_nonneg_left hb hr,
        mul_le_mul_of_nonneg_left hrmax hα]
    exact unitAvg_eq_zero_of_far _ hR hr H
  have he : (bandValue g x '' bandParam (d:=d) J α)={0} := by
    ext a
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact mem_singleton_iff.mpr (hzero p hp)
    · intro ha
      obtain ⟨p,hp⟩:=bandParam_nonempty (d:=d) hJn hα
      exact ⟨p,hp,(hzero p hp).trans (mem_singleton_iff.mp ha).symm⟩
  apply hx
  rw [signedBand,he,csSup_singleton]

/-- A single finite radius band really is locally and globally integrable
with integrable directional derivatives, before the uniform multiscale
variation estimate. -/
theorem actual_band_and_derivative_integrable {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤Rmax) (hsub:J⊆Icc 0 Rmax) (w:X d):
    Integrable (signedBand J α g) volume ∧
      Integrable (fun x=>fderiv ℝ (signedBand J α g) x w) volume := by
  have hG:=signedBand_lipschitz hg hJ hJn hα
  have hGc:=signedBand_compactSupport hg.continuous hS hJn hα hRmax hsub
  refine ⟨hG.continuous.integrable_of_hasCompactSupport hGc,?_⟩
  exact integrable_of_compact_support_bounded
    (measurable_fderiv_apply_const ℝ (signedBand J α g) w).aestronglyMeasurable
    (hGc.fderiv_apply (𝕜:=ℝ) w)
    (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hG w)

end
end R17
