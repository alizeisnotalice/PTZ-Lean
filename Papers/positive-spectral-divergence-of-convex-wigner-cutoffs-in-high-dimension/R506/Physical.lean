import R506.Frames
import R506.Expansion
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d : ℕ}
local notation "V" => Phase d

def J (z : V) : V := (WithLp.equiv 2 _).symm (Sum.elim (fun i => -z (.inr i)) (fun i => z (.inl i)))

theorem split_norm_sq (z : V) :
    ‖z‖^2 = ‖posProj z‖^2 + ‖freqProj z‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; rfl

theorem J_norm (z : V) : ‖J z‖ = ‖z‖ := by
  have hs : ‖J z‖^2 = ‖z‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
    change (∑ i : Fin d, ‖-z (.inr i)‖^2) + _ = _
    simp only [norm_neg]; rw [add_comm]; rfl
  nlinarith [norm_nonneg (J z),norm_nonneg z]

theorem J_inner (z y : V) : ⟪J z,y⟫_ℝ =
    ⟪posProj z,freqProj y⟫_ℝ - ⟪freqProj z,posProj y⟫_ℝ := by
  simp only [PiLp.inner_apply,Fintype.sum_sum_type, RCLike.inner_apply, conj_trivial]
  change (∑ i : Fin d, y (.inl i) * (-z (.inr i))) + (∑ i : Fin d, y (.inr i) * z (.inl i)) = _
  simp only [mul_neg,Finset.sum_neg_distrib]
  change -(∑ i : Fin d, y (.inl i) * z (.inr i)) + (∑ i : Fin d, y (.inr i) * z (.inl i)) =
    (∑ i : Fin d, y (.inr i) * z (.inl i)) - (∑ i : Fin d, y (.inl i) * z (.inr i))
  ring

theorem J_orthogonal (z : V) : ⟪z,J z⟫_ℝ = 0 := by
  rw [real_inner_comm,J_inner,real_inner_comm (posProj z) (freqProj z),sub_self]

theorem center_fringe_physical (m z : V) (n : ℤ) (hnear : ‖z-m‖≤1)
    (hph : |⟪(2:ℝ) • J m,z⟫_ℝ - ((n:ℝ)+1/2)| ≤ 1/6) :
    (wigner (packet 0 0) (packet ((2:ℝ) • posProj m) ((2:ℝ) • freqProj m))
      (posProj z) (freqProj z)).re ≤ -(peak d * Real.exp (-2*Real.pi)/2) := by
  apply central_fringe _ _ _ _ n
  · simp only [smul_smul]; norm_num
    change ‖posProj (z-m)‖^2 + ‖freqProj (z-m)‖^2 ≤ _
    rw [← split_norm_sq]; nlinarith [norm_nonneg (z-m)]
  · rw [real_inner_smul_left, J_inner] at hph
    simp only [real_inner_smul_left]; simpa only [mul_sub] using hph
end PTZ.R506
