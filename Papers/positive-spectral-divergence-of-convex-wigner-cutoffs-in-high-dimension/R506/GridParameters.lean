import R506.SphereGrid
import R506.CapRate
noncomputable section
namespace PTZ.R506

def gridN (k:ℕ) (R:ℝ) := ⌊R/(1000*((k:ℝ)+1))⌋₊
abbrev GIndex (k:ℕ) (R:ℝ) := Fin k → Fin (gridN k R)

theorem gridN_size (k:ℕ) {R:ℝ} (hR:0≤R) :
    (gridN k R : ℝ)*((k:ℝ)+1) ≤ R/1000 := by
  have hf := Nat.floor_le (by positivity : 0 ≤ R/(1000*((k:ℝ)+1)))
  have hl := (le_div_iff₀ (show 0<1000*((k:ℝ)+1) by positivity)).mp hf
  unfold gridN; linarith

theorem gridN_count (k:ℕ) {R:ℝ} (hR : 2000*((k:ℝ)+1) ≤ R) :
    (R/(2000*((k:ℝ)+1)))^k ≤ (Fintype.card (GIndex k R):ℝ) := by
  have ht : 2 ≤ R/(1000*((k:ℝ)+1)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  convert grid_count_lower k ht using 2; field_simp; ring_nf; simp

theorem grid_norm_le {k N:ℕ} {s:ℝ} (hs:0≤s) (off:Fin k→ℝ) (ho:∀ i,0≤off i ∧ off i≤1)
    (a:Fin k → Fin N) : ‖grid s off a‖ ≤ ((k:ℝ)+1)*(s*N) := by
  have hu := grid_norm_sq hs off ho a
  have h1 : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [sq_nonneg (k:ℝ)]
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (s*N))
  have h3 : 0 ≤ ((k:ℝ)+1)*(s*N) := by positivity
  nlinarith only [hu,h2,h3,norm_nonneg (grid s off a)]

theorem grid_global_norm {k:ℕ} {R:ℝ} (hR:0≤R) (a:GIndex k R) :
    ‖grid 4 (fun _=>0) a‖ ≤ R := by
  have h1 := grid_norm_le (show (0:ℝ)≤4 by norm_num) (fun _:Fin k=>0) (by intros; norm_num) a
  linarith [gridN_size k hR]

theorem grid_local_norm {k:ℕ} {R:ℝ} (hR:0<R) (off:Fin k→ℝ) (ho:∀ i,0≤off i ∧ off i≤1)
    (a:GIndex k R) : ‖grid (1/(2*R)) off a‖ ≤ 1/1000 := by
  have hh := grid_norm_le (show 0≤1/(2*R) by positivity) off ho a
  apply hh.trans
  rw [show ((k:ℝ)+1)*(1/(2*R)*(gridN k R:ℝ)) = ((gridN k R:ℝ)*((k:ℝ)+1))/(2*R) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [gridN_size k hR.le]

theorem thin_cap_radius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : ℝ} (hR:0<R) {u z:V} (hu:‖u‖=1) (hz:z ∈ cap R (hscale R) u) :
    ‖z-R • u‖ < 1/(50*R) := by
  have hs := cap_sq_dist hR hu hz
  have hh : hscale R = 1/(10000*R^3) := by
    unfold hscale; rw [show (-3:ℤ) = -(↑(3:ℕ):ℤ) by decide,zpow_neg,zpow_natCast]
    field_simp
  rw [hh] at hs
  have hh2 : 2*R*(1/(10000*R^3)) ≤ (1/(50*R))^2 := by
    apply (le_of_eq (show 2*R*(1/(10000*R^3)) = (1/(50*R))^2 / 2 by field_simp; ring)).trans
    nlinarith [sq_nonneg (1/(50*R))]
  have hp : 0 < 1/(50*R) := by positivity
  nlinarith [norm_nonneg (z-R • u)]
end PTZ.R506
