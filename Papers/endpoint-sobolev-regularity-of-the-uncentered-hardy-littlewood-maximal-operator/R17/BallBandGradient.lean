import R17.BallBands

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {d : ℕ} [Nonempty (Fin d)]

/-- The actual gradient of a finite-radius band at a nonzero gradient point is
the inward supporting normal of EVERY actual maximizing ball of centers. -/
theorem band_maximizer_normal {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) {α : ℝ} (hα : 0<α)
    {x p : X d} (hgrad : HasGradientAt (signedBand J α g) p x) (hpn : p≠0)
    {par : ℝ × X d} (hp : par∈bandParam J α) (hr : 0<par.1)
    (hm : signedBand J α g x=bandValue g x par) :
    x-(x-par.1 • par.2)=(-(par.1*α/‖p‖)) • p := by
  let c := x-par.1 • par.2
  let ρ := par.1*α
  have hc : x-c=par.1 • par.2 := by dsimp [c]; abel
  have hb : ‖x-c‖≤ρ := by
    rw [hc,norm_smul, Real.norm_of_nonneg hr.le]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have ht := hp.2
    simpa [bandParam,mem_closedBall,dist_zero_right] using ht
  have hx : x∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hb
  have hmin : ∀ y∈closedBall c ρ, signedBand J α g x≤signedBand J α g y :=
    band_maximizer_body_min g hg hJ hp hr hm
  have hsup : ∀ z : X d, ‖z‖≤ρ → 0≤@inner ℝ _ _ p (z-(x-c)) := by
    intro z hz
    have hy : c+z∈closedBall c ρ := by simpa [mem_closedBall,dist_eq_norm] using hz
    have H := gradient_body_support hx hy (convex_closedBall c ρ) hmin hgrad
    have he : c+z-x=z-(x-c) := by abel
    rw [←he]
    exact H
  exact ball_support_point (mul_pos hr hα) hpn hb hsup

/-- Geometric no-rise part of the one-sided ordering in Lemma 3.1:
at a later actual maximizing point and a negative directional derivative,
move the earlier point into the same ball of admissibility. -/
theorem band_order_backward {g : X d→ℝ} (hg : Continuous g)
    {J : Set ℝ} (hJ : IsCompact J) (hJn : J.Nonempty)
    (rmin : ℝ) (hrmin : 0<rmin) (hsub : J⊆Set.Ici rmin)
    {α : ℝ} (hα : 0<α)
    {x p w : X d} (hgrad : HasGradientAt (signedBand J α g) p x)
    (hp : p≠0) (hw : ‖w‖=1) {η t : ℝ} (hη : 0≤η) (ht : 0≤t)
    (ht' : t≤2*rmin*α*η)
    (hn : @inner ℝ _ _ p w≤ -η*‖p‖) :
    signedBand J α g x≤signedBand J α g (x-t • w) := by
  obtain ⟨par,hpar,hm⟩ := band_exists_maximizer g hg hJ hJn hα.le x
  have ha : rmin≤par.1:=hsub hpar.1
  have hr : 0<par.1:=hrmin.trans_le ha
  have ht'' : t≤2*(par.1*α)*η := by
    have hmul : 2*rmin*α*η≤2*par.1*α*η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hα.le) hη
    linarith
  have hnrm := band_maximizer_normal hg hJ hα hgrad hp hpar hr hm
  have hback := ball_backward_segment (ρ:=par.1*α) (η:=η) (t:=t)
    (mul_pos hr hα) hη ht ht'' hp hw hn
  have hmem : x-t • w∈closedBall (x-par.1 • par.2) (par.1*α) := by
    rw [mem_closedBall,dist_eq_norm]
    have he : x-t • w-(x-par.1 • par.2)=x-(x-par.1 • par.2)-t • w := by abel
    rw [he,hnrm]
    exact hback
  exact band_maximizer_body_min g hg hJ hpar hr hm _ hmem

/-- Differentiability a.e. for the actual (continuum-parameter) signed band. -/
theorem signedBand_ae_differentiable {g : X d→ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {J : Set ℝ} (hJ : IsCompact J)
    (hJn : J.Nonempty) {α : ℝ} (hα : 0≤α) :
    ∀ᵐ x ∂(volume : Measure (X d)), DifferentiableAt ℝ (signedBand J α g) x :=
  (signedBand_lipschitz hg hJ hJn hα).ae_differentiableAt

/-- Equality of gradients for an actual active component of a maximum,
as used in §5's maximizing-component argument. -/
theorem equal_gradient_of_touching {G H : X d→ℝ} {x p q : X d}
    (hG : HasGradientAt G p x) (hH : HasGradientAt H q x)
    (h : ∀ y,G y≥H y) (hx : G x=H x) : p=q := by
  have hm : IsLocalMin (fun y=>G y-H y) x := by
    apply IsMinOn.isLocalMin (s:=Set.univ)
    · apply isMinOn_iff.mpr
      intro y _
      dsimp
      rw [hx,sub_self]
      exact sub_nonneg.mpr (h y)
    · exact univ_mem
  have hder := hm.hasFDerivAt_eq_zero (hG.hasFDerivAt.sub hH.hasFDerivAt)
  have hh : InnerProductSpace.toDual ℝ (X d) p =
      InnerProductSpace.toDual ℝ (X d) q := sub_eq_zero.mp hder
  exact (InnerProductSpace.toDual ℝ (X d)).injective hh

end
end R17
