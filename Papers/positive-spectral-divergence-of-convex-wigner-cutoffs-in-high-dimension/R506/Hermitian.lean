import R506.Targets
open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PTZ.R506
variable {d:ℕ}
local notation "X" => Spatial d

theorem wigner_hermitian (f g:X→ℂ) (x ξ:X) :
    conj (wigner f g x ξ)=wigner g f x ξ := by
  let K (f g:X→ℂ) (y:X) :=
    Complex.exp (((-2*Real.pi*⟪y,ξ⟫_ℝ:ℝ):ℂ)*Complex.I) *
      f (x+(1/2:ℝ) • y) * conj (g (x-(1/2:ℝ) • y))
  have h (y:X) : conj (K f g y)=K g f (-y) := by
    dsimp only [K]
    rw [map_mul,map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
    simp only [inner_neg_left,smul_neg,sub_neg_eq_add,←sub_eq_add_neg,Complex.conj_conj]
    push_cast; ring_nf
  change conj (∫ y:X, K f g y) = ∫ y:X, K g f y
  rw [←integral_conj]
  simp_rw [h]
  exact integral_neg_eq_self _ _

theorem signedCutoff_eq_complex_integral (E:Set (Phase d)) (f:X→ℂ) :
    (signedCutoff E f:ℂ) = ∫ z in E, wigner f f (posProj z) (freqProj z) := by
  unfold signedCutoff
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with z
  exact Complex.conj_eq_iff_re.mp (wigner_hermitian f f _ _)
end PTZ.R506
