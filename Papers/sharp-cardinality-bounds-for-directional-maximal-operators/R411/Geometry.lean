import Mathlib
import R411.Exponents

/-!
# R411.Geometry

Geometric ingredients for R411:
- Chart normalization `v(y) = (1, y)` with `y ∈ [-1, 1]^d` (Section 2).
- Chan's globally coordinated partition tree interface (Section 2, eq. (2.2)).
- Sine-angle / facet-switch bound `sin ∠(v(y), w(y)) ≤ min(1, ‖y - z(y)‖)` (Section 4, eq. (4.1)).
- High-cone geometry and hyperplane crossing distance (Section 4, eq. (4.2)).
- Radial lower-bound vector estimates (Section 6).
- Simplex barycentric same-sign orthant inequality (Section 7).
-/

namespace R411

noncomputable section

/-- Inner product on `Fin m → ℝ`. -/
def dotP {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i * y i

/-- Squared Euclidean norm on `Fin m → ℝ`. -/
def normSq {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  dotP x x

/-- Euclidean norm on `Fin m → ℝ`. -/
def eucNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (normSq x)

theorem normSq_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ normSq x := by
  unfold normSq dotP
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem eucNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNorm_sq {m : ℕ} (x : Fin m → ℝ) : (eucNorm x) ^ 2 = normSq x :=
  Real.sq_sqrt (normSq_nonneg x)

theorem dotP_comm {m : ℕ} (x y : Fin m → ℝ) : dotP x y = dotP y x := by
  unfold dotP
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cauchy_schwarz_dotP {m : ℕ} (x y : Fin m → ℝ) :
    (dotP x y) ^ 2 ≤ normSq x * normSq y := by
  unfold dotP normSq
  simpa only [sq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)

theorem abs_dotP_le {m : ℕ} (x y : Fin m → ℝ) :
    |dotP x y| ≤ eucNorm x * eucNorm y := by
  have h := cauchy_schwarz_dotP x y
  rw [← eucNorm_sq x, ← eucNorm_sq y, ← mul_pow] at h
  have hrhs : 0 ≤ eucNorm x * eucNorm y := mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  exact abs_le_of_sq_le_sq h hrhs

theorem normSq_sub {m : ℕ} (x y : Fin m → ℝ) :
    normSq (fun i => x i - y i) = normSq x - 2 * dotP x y + normSq y := by
  unfold normSq dotP
  have h : ∀ i : Fin m, (x i - y i) * (x i - y i) = x i * x i - 2 * (x i * y i) + y i * y i := by
    intro i; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ### Chart normalization (Section 2) -/

/-- Lift a chart point `y ∈ ℝ^d` to the direction vector `v(y) = (1, y) ∈ ℝ^{d+1}`. -/
def chartVec {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons 1 y

theorem chartVec_zero {d : ℕ} (y : Fin d → ℝ) : chartVec y 0 = 1 := rfl

theorem chartVec_succ {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : chartVec y i.succ = y i := rfl

theorem normSq_chartVec {d : ℕ} (y : Fin d → ℝ) :
    normSq (chartVec y) = 1 + normSq y := by
  unfold normSq dotP
  rw [Fin.sum_univ_succ]
  simp [chartVec]

theorem one_le_eucNorm_chartVec {d : ℕ} (y : Fin d → ℝ) :
    1 ≤ eucNorm (chartVec y) := by
  unfold eucNorm
  rw [normSq_chartVec]
  exact Real.le_sqrt_of_sq_le (by linarith [normSq_nonneg y])

theorem dotP_chartVec {d : ℕ} (a : ℝ) (ζ y : Fin d → ℝ) :
    dotP (Fin.cons a ζ) (chartVec y) = a + dotP ζ y := by
  unfold dotP
  rw [Fin.sum_univ_succ]
  simp [chartVec]

/-- Every nonzero vector `v ∈ ℝ^n` has a coordinate of maximal absolute value,
so normalizing by it puts all remaining coordinates in `[-1, 1]`. -/
theorem exists_max_abs_coord {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∃ i, v i ≠ 0) :
    ∃ k : Fin n, v k ≠ 0 ∧ ∀ i : Fin n, |v i / v k| ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  obtain ⟨i₀, hi₀⟩ := hv
  have hk_ne : v k ≠ 0 := by
    intro h0
    have hle : |v i₀| ≤ |v k| := hk_max i₀ (Finset.mem_univ _)
    rw [h0, abs_zero] at hle
    exact hi₀ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  refine ⟨k, hk_ne, fun i => ?_⟩
  rw [abs_div, div_le_one (abs_pos.mpr hk_ne)]
  exact hk_max i (Finset.mem_univ _)

/-- Points in `[-2, 2]^d` have Euclidean norm squared at most `4d`. -/
theorem normSq_le_of_mem_cube {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2) :
    normSq y ≤ 4 * (d : ℝ) := by
  unfold normSq dotP
  have h : ∀ i : Fin d, y i * y i ≤ 4 := by
    intro i
    have hi : (y i) ^ 2 ≤ 4 := by nlinarith [hy i, sq_abs (y i), abs_nonneg (y i)]
    simpa only [sq] using hi
  calc
    ∑ i : Fin d, y i * y i ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ = 4 * (d : ℝ) := by simp [mul_comm]

/-! ### Sine-angle / facet-switch bound (Section 4, equation (4.1)) -/

/-- Squared sine of the angle between two nonzero vectors `v, w ∈ ℝ^m`. -/
def sinSqAngle {m : ℕ} (v w : Fin m → ℝ) : ℝ :=
  1 - (dotP v w) ^ 2 / (normSq v * normSq w)

theorem sinSqAngle_nonneg {m : ℕ} (v w : Fin m → ℝ) :
    0 ≤ sinSqAngle v w := by
  unfold sinSqAngle
  by_cases h0 : normSq v * normSq w = 0
  · simp [h0]
  · have hpos : 0 < normSq v * normSq w :=
      lt_of_le_of_ne (mul_nonneg (normSq_nonneg v) (normSq_nonneg w)) (Ne.symm h0)
    have hcs := cauchy_schwarz_dotP v w
    have hle : (dotP v w) ^ 2 / (normSq v * normSq w) ≤ 1 := (div_le_one hpos).mpr hcs
    linarith

theorem sinSqAngle_le_one {m : ℕ} (v w : Fin m → ℝ) :
    sinSqAngle v w ≤ 1 := by
  unfold sinSqAngle
  have hnn : 0 ≤ (dotP v w) ^ 2 / (normSq v * normSq w) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (normSq_nonneg v) (normSq_nonneg w))
  linarith

/-- Equation (4.1): for `v(y) = (1, y)` and `w(y) = (1, z)`,
`sin² ∠(v(y), w(y)) ≤ min(1, ‖y - z‖²)`. -/
theorem sinSqAngle_chartVec_le {d : ℕ} (y z : Fin d → ℝ) :
    sinSqAngle (chartVec y) (chartVec z) ≤ min 1 (normSq (fun i => y i - z i)) := by
  refine le_min (sinSqAngle_le_one _ _) ?_
  unfold sinSqAngle
  have hv_pos : 0 < normSq (chartVec y) := by rw [normSq_chartVec]; linarith [normSq_nonneg y]
  have hw_ge : 1 ≤ normSq (chartVec z) := by rw [normSq_chartVec]; linarith [normSq_nonneg z]
  have hw_pos : 0 < normSq (chartVec z) := by linarith
  have hden_pos : 0 < normSq (chartVec y) * normSq (chartVec z) := mul_pos hv_pos hw_pos
  rw [show 1 - (dotP (chartVec y) (chartVec z)) ^ 2 / (normSq (chartVec y) * normSq (chartVec z))
        = (normSq (chartVec y) * normSq (chartVec z) - (dotP (chartVec y) (chartVec z)) ^ 2) /
            (normSq (chartVec y) * normSq (chartVec z)) by field_simp [hden_pos.ne']]
  rw [div_le_iff₀ hden_pos]
  have hdot : dotP (chartVec y) (chartVec z) = 1 + dotP y z := by
    unfold dotP; rw [Fin.sum_univ_succ]; simp [chartVec]
  have hlagrange :
      normSq (chartVec y) * normSq (chartVec z) - (dotP (chartVec y) (chartVec z)) ^ 2
      = normSq (fun i => y i - z i) + (normSq y * normSq z - (dotP y z) ^ 2) := by
    rw [normSq_chartVec y, normSq_chartVec z, hdot, normSq_sub y z]
    ring
  rw [hlagrange]
  have hdiff_id :
      normSq y * normSq z - (dotP y z) ^ 2
      = normSq y * normSq (fun i => y i - z i) - (dotP y (fun i => y i - z i)) ^ 2 := by
    have hdot_sub : dotP y (fun i => y i - z i) = normSq y - dotP y z := by
      change (∑ i : Fin d, y i * (y i - z i)) = (∑ i : Fin d, y i * y i) - (∑ i : Fin d, y i * z i)
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [normSq_sub y z, hdot_sub]
    ring
  have hsub_le :
      normSq y * normSq z - (dotP y z) ^ 2 ≤ normSq y * normSq (fun i => y i - z i) := by
    rw [hdiff_id]
    linarith [sq_nonneg (dotP y (fun i => y i - z i))]
  calc
    normSq (fun i => y i - z i) + (normSq y * normSq z - (dotP y z) ^ 2)
        ≤ normSq (fun i => y i - z i) + normSq y * normSq (fun i => y i - z i) := by linarith
    _ = normSq (chartVec y) * normSq (fun i => y i - z i) := by rw [normSq_chartVec]; ring
    _ = normSq (chartVec y) * 1 * normSq (fun i => y i - z i) := by ring
    _ ≤ normSq (chartVec y) * normSq (chartVec z) * normSq (fun i => y i - z i) := by
          have hnn := normSq_nonneg (fun i => y i - z i)
          gcongr
    _ = normSq (fun i => y i - z i) * (normSq (chartVec y) * normSq (chartVec z)) := by ring

/-! ### High-cone geometry (Section 4, equation (4.2)) -/

/-- Radius constant `R = √(1 + 4d)` for `y ∈ [-2, 2]^d`. -/
def coneR (d : ℕ) : ℝ :=
  Real.sqrt (1 + 4 * (d : ℝ))

/-- High-cone opening constant `ε = (8 R²)⁻¹`. -/
def coneEps (d : ℕ) : ℝ :=
  (8 * (coneR d) ^ 2)⁻¹

theorem one_le_coneR (d : ℕ) : 1 ≤ coneR d := by
  unfold coneR
  exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem coneR_sq (d : ℕ) : (coneR d) ^ 2 = 1 + 4 * (d : ℝ) := by
  unfold coneR
  exact Real.sq_sqrt (by positivity)

theorem coneEps_pos (d : ℕ) : 0 < coneEps d := by
  unfold coneEps
  have := one_le_coneR d
  positivity

theorem eucNorm_chartVec_le_coneR {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2) :
    eucNorm (chartVec y) ≤ coneR d := by
  unfold eucNorm coneR
  rw [normSq_chartVec]
  exact Real.sqrt_le_sqrt (by linarith [normSq_le_of_mem_cube hy])

/-- High-cone predicate (equation (4.2)): `|ξ · v(y)| ≤ ε δ |v(y)| |ξ|`. -/
def inHighCone {d : ℕ} (y : Fin d → ℝ) (δ : ℝ) (ξ : Fin (d + 1) → ℝ) : Prop :=
  |dotP ξ (chartVec y)| ≤ coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ

/-- Key geometric lemma of Section 4:
for `y ∈ [-2, 2]^d`, `0 < δ ≤ 1`, and a unit vector `ξ = (a, ζ)` in the high cone,
the spatial frequency component satisfies `‖ζ‖ ≥ 1 / (4R)`. -/
theorem highCone_spatial_lower_bound {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {a : ℝ} {ζ : Fin d → ℝ}
    (hunit : a ^ 2 + normSq ζ = 1)
    (hcone : inHighCone y δ (Fin.cons a ζ)) :
    1 / (4 * coneR d) ≤ eucNorm ζ := by
  have hR_ge : 1 ≤ coneR d := one_le_coneR d
  have hR_pos : 0 < coneR d := by linarith
  by_contra hlt
  push_neg at hlt
  have hnorm_ξ : eucNorm (Fin.cons a ζ) = 1 := by
    unfold eucNorm normSq dotP
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : a * a + ∑ i : Fin d, ζ i * ζ i = a ^ 2 + normSq ζ := by unfold normSq dotP; ring
    rw [this, hunit, Real.sqrt_one]
  have hupper : |a + dotP ζ y| ≤ 1 / (8 * coneR d) := by
    have hc := hcone
    unfold inHighCone at hc
    rw [dotP_chartVec, hnorm_ξ, mul_one] at hc
    have hv_le : eucNorm (chartVec y) ≤ coneR d := eucNorm_chartVec_le_coneR hy
    calc
      |a + dotP ζ y| ≤ coneEps d * δ * eucNorm (chartVec y) := hc
      _ ≤ coneEps d * 1 * coneR d := by
            have h1 : coneEps d * δ ≤ coneEps d * 1 :=
              mul_le_mul_of_nonneg_left hδ_le (coneEps_pos d).le
            exact mul_le_mul h1 hv_le (eucNorm_nonneg _) (mul_nonneg (coneEps_pos d).le zero_le_one)
      _ = 1 / (8 * coneR d) := by
            unfold coneEps
            field_simp [hR_pos.ne']
            ring
  have hζ_sq : normSq ζ < 1 / 16 := by
    rw [← eucNorm_sq ζ]
    have h1 : eucNorm ζ < 1 / 4 := by
      calc eucNorm ζ < 1 / (4 * coneR d) := hlt
        _ ≤ 1 / (4 * 1) := by gcongr
        _ = 1 / 4 := by norm_num
    nlinarith [eucNorm_nonneg ζ]
  have ha_ge : 3 / 4 < |a| := by
    have ha_sq : (3 / 4 : ℝ) ^ 2 < a ^ 2 := by linarith
    nlinarith [sq_abs a, abs_nonneg a]
  have hζy_le : |dotP ζ y| ≤ 1 / 4 := by
    have hy_norm : eucNorm y ≤ coneR d := by
      unfold eucNorm coneR
      exact Real.sqrt_le_sqrt (by linarith [normSq_le_of_mem_cube hy])
    calc
      |dotP ζ y| ≤ eucNorm ζ * eucNorm y := abs_dotP_le ζ y
      _ ≤ (1 / (4 * coneR d)) * coneR d := by
            exact mul_le_mul hlt.le hy_norm (eucNorm_nonneg y) (by positivity)
      _ = 1 / 4 := by field_simp [hR_pos.ne']; ring
  have hlower : 1 / 2 < |a + dotP ζ y| := by
    have htri : |a| - |dotP ζ y| ≤ |a + dotP ζ y| := by
      have := abs_sub_abs_le_abs_sub a (-dotP ζ y)
      simpa using this
    linarith
  have hfrac : 1 / (8 * coneR d) ≤ 1 / 8 := by
    gcongr; linarith
  linarith

/-- Hyperplane crossing distance bound (Section 4):
if `ξ = (a, ζ)` lies in the high cone with `‖ζ‖ ≥ 1 / (4R)`, then the distance
`|a + ζ · y| / ‖ζ‖` from `y` to `{z : a + ζ · z = 0}` is at most `δ / 2 ≤ s / 2`. -/
theorem highCone_hyperplane_dist_le {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2)
    {s δ : ℝ} (hδ_le_s : δ ≤ s) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {a : ℝ} {ζ : Fin d → ℝ}
    (hunit : a ^ 2 + normSq ζ = 1)
    (hcone : inHighCone y δ (Fin.cons a ζ)) :
    |a + dotP ζ y| / eucNorm ζ ≤ s / 2 := by
  have hR_pos : 0 < coneR d := lt_of_lt_of_le zero_lt_one (one_le_coneR d)
  have hζ_lb : 1 / (4 * coneR d) ≤ eucNorm ζ :=
    highCone_spatial_lower_bound hy hδ_pos hδ_le hunit hcone
  have hnorm_ξ : eucNorm (Fin.cons a ζ) = 1 := by
    unfold eucNorm normSq dotP
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : a * a + ∑ i : Fin d, ζ i * ζ i = a ^ 2 + normSq ζ := by unfold normSq dotP; ring
    rw [this, hunit, Real.sqrt_one]
  have hce_nn : 0 ≤ coneEps d * δ := mul_nonneg (coneEps_pos d).le hδ_pos.le
  have hnum : |a + dotP ζ y| ≤ coneEps d * δ * coneR d := by
    have hc := hcone
    unfold inHighCone at hc
    rw [dotP_chartVec, hnorm_ξ, mul_one] at hc
    calc
      |a + dotP ζ y| ≤ coneEps d * δ * eucNorm (chartVec y) := hc
      _ ≤ coneEps d * δ * coneR d :=
            mul_le_mul_of_nonneg_left (eucNorm_chartVec_le_coneR hy) hce_nn
  calc
    |a + dotP ζ y| / eucNorm ζ
        ≤ (coneEps d * δ * coneR d) / (1 / (4 * coneR d)) := by
          exact div_le_div₀ (mul_nonneg hce_nn hR_pos.le) hnum (by positivity) hζ_lb
    _ = 4 * (coneR d) ^ 2 * coneEps d * δ := by field_simp [hR_pos.ne']; ring
    _ = δ / 2 := by
          unfold coneEps
          have hR2 : (coneR d) ^ 2 ≠ 0 := by positivity
          field_simp [hR2]
          ring
    _ ≤ s / 2 := by linarith

/-! ### Simplex same-sign orthant inequality (Section 7) -/

/-- If `λ_i ≥ 0`, `∑ λ_i = 1`, and all `η_i` have the same strict sign, then
`s = ∑ λ_i η_i` is nonzero and `λ_i |η_i| ≤ |s|` for every `i`. -/
theorem simplex_coord_le_abs_sum {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0)) :
    (∀ i, lam i * |η i| ≤ |∑ j : Fin n, lam j * η j|) := by
  intro i
  rcases hsign with hpos | hneg
  · have hterm_nn : ∀ j, 0 ≤ lam j * η j := fun j => mul_nonneg (hlam_nn j) (hpos j).le
    have hsum_nn : 0 ≤ ∑ j : Fin n, lam j * η j := Finset.sum_nonneg (fun j _ => hterm_nn j)
    rw [abs_of_pos (hpos i), abs_of_nonneg hsum_nn]
    exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
  · have hterm_np : ∀ j, 0 ≤ lam j * (-η j) := fun j => mul_nonneg (hlam_nn j) (by linarith [hneg j])
    have hsum_np : ∑ j : Fin n, lam j * η j ≤ 0 := by
      have : 0 ≤ ∑ j : Fin n, lam j * (-η j) := Finset.sum_nonneg (fun j _ => hterm_np j)
      simp_rw [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    rw [abs_of_neg (hneg i), abs_of_nonpos hsum_np]
    have hsingle := Finset.single_le_sum (fun j _ => hterm_np j) (Finset.mem_univ i)
    simpa only [mul_neg, Finset.sum_neg_distrib] using hsingle

theorem simplex_sum_ne_zero {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0)) :
    (∑ j : Fin n, lam j * η j) ≠ 0 := by
  have hex : ∃ i, 0 < lam i := by
    by_contra h
    push_neg at h
    have : ∑ i : Fin n, lam i = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hlam_nn i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  rcases hsign with hpos | hneg
  · have hsingle : lam i₀ * η i₀ ≤ ∑ j : Fin n, lam j * η j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hlam_nn j) (hpos j).le) (Finset.mem_univ i₀)
    have : 0 < lam i₀ * η i₀ := mul_pos hi₀ (hpos i₀)
    linarith
  · have hterm_nn : ∀ j : Fin n, 0 ≤ lam j * (-η j) :=
      fun j => mul_nonneg (hlam_nn j) (neg_pos.mpr (hneg j)).le
    have hsingle : lam i₀ * (-η i₀) ≤ ∑ j : Fin n, lam j * (-η j) :=
      Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i₀)
    simp_rw [mul_neg, Finset.sum_neg_distrib] at hsingle
    have : 0 < lam i₀ * (-η i₀) := mul_pos hi₀ (neg_pos.mpr (hneg i₀))
    linarith

/-! ### Radial lower-bound geometry (Section 6) -/

/-- Exact triangle inequality from Section 6:
if `‖x‖ ≤ 1/2`, `‖v - x/‖x‖‖ ≤ δ`, and `|t - ‖x‖| ≤ δ`, then `‖x - t v‖ ≤ (3/2) δ`. -/
theorem radial_lower_dist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {t δ : ℝ}
    (hx_pos : 0 < ‖x‖) (hx_le : ‖x‖ ≤ 1 / 2)
    (hv_near : ‖v - (‖x‖)⁻¹ • x‖ ≤ δ)
    (ht_near : |t - ‖x‖| ≤ δ)
    (hv_unit : ‖v‖ = 1) :
    ‖x - t • v‖ ≤ (3 / 2) * δ := by
  have h1 : x - t • v = (x - ‖x‖ • v) + (‖x‖ - t) • v := by
    rw [sub_smul]; abel
  have h2 : x - ‖x‖ • v = (-‖x‖) • (v - (‖x‖)⁻¹ • x) := by
    rw [smul_sub, neg_smul, smul_smul]
    simp [hx_pos.ne']
    abel
  have hn1 : ‖(-‖x‖) • (v - (‖x‖)⁻¹ • x)‖ = ‖x‖ * ‖v - (‖x‖)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hx_pos]
  have hn2 : ‖(‖x‖ - t) • v‖ = |t - ‖x‖| := by
    rw [norm_smul, Real.norm_eq_abs, hv_unit, mul_one, abs_sub_comm]
  calc
    ‖x - t • v‖
        = ‖(x - ‖x‖ • v) + (‖x‖ - t) • v‖ := by rw [h1]
    _ ≤ ‖x - ‖x‖ • v‖ + ‖(‖x‖ - t) • v‖ := norm_add_le _ _
    _ = ‖x‖ * ‖v - (‖x‖)⁻¹ • x‖ + |t - ‖x‖| := by rw [h2, hn1, hn2]
    _ ≤ (1 / 2) * δ + δ := by
          exact add_le_add (mul_le_mul hx_le hv_near (norm_nonneg _) (by norm_num)) ht_near
    _ = (3 / 2) * δ := by ring

/-- Lower-bound exponent algebra (Section 6):
for `δ = C * N^{-1/(n-1)}`, `δ^{1 - n/p} = C^{1 - n/p} * N^{e_{n,p}}`. -/
theorem radial_lower_exponent {n : ℕ} (hn : 2 ≤ n) {C N p : ℝ} (hC : 0 < C) (hN : 0 < N) :
    (C * N ^ (-(1 : ℝ) / ((n : ℝ) - 1))) ^ (1 - (n : ℝ) / p)
      = C ^ (1 - (n : ℝ) / p) * N ^ (en n p) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
  congr 2
  unfold en
  field_simp [hne]

/-! ### Chan's globally coordinated partition tree structure (Section 2, eq. (2.2)) -/

/-- Axiomatized structure capturing the exact stated properties of Chan's
optimal partition tree (Chan 2012, Theorems 3.1–3.2, equation (2.2) in R411).
Used explicitly as a hypothesis rather than a global axiom. -/
structure ChanTreeData (d : ℕ) (q : ℕ) where
  /-- Constant branching factor `b = b(d) ≥ 2`. -/
  branch : ℕ
  branch_ge_two : 2 ≤ branch
  /-- Top level index `J` with `b^J ≤ q < b^{J+1}`. -/
  topLevel : ℕ
  topLevel_le : (branch : ℝ) ^ topLevel ≤ (q : ℝ)
  topLevel_lt : (q : ℝ) < (branch : ℝ) ^ (topLevel + 1)
  /-- Global crossing count constant `C_d`. -/
  crossingConst : ℝ
  crossingConst_pos : 0 < crossingConst
  /-- Global crossing budget at level `t = b^j`:
  `ℓ(t) ≤ C_d * (t^{α(d)} + t^{β(d)} * log(2 + q))`. -/
  crossingBound : ℕ → ℝ
  crossingBound_nonneg : ∀ j, 0 ≤ crossingBound j
  crossingBound_le : ∀ j ≤ topLevel,
    crossingBound j ≤
      crossingConst *
        (((branch : ℝ) ^ j) ^ (α d) + ((branch : ℝ) ^ j) ^ (β d) * Real.log (2 + (q : ℝ)))

end

end R411
