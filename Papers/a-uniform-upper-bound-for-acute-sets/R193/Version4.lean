import R193.Chebyshev
import R193.ModelLaw
import R193.HigherDegree
import R193.Affine
import R193.Main
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace R193

open Real MeasureTheory Set Filter Topology

/-! ### Section 2: Tail transform `L_θ` and its inverse relation with `S_θ` -/

/-- The Section 2 tail transform:
`L_θ(v) = (1 - v^θ) / θ` for `θ > 0`, and `L_0(v) = -log v` for `θ = 0`. -/
noncomputable def tailTransform (θ v : ℝ) : ℝ :=
  if θ = 0 then -Real.log v else (1 - v ^ θ) / θ

lemma tailTransform_zero (v : ℝ) : tailTransform 0 v = -Real.log v := by
  simp [tailTransform]

lemma tailTransform_pos {θ : ℝ} (hθ : θ ≠ 0) (v : ℝ) :
    tailTransform θ v = (1 - v ^ θ) / θ := by
  simp [tailTransform, hθ]

/-- `L_0` and `expSurv` are exact inverses between `(0, 1]` and `[0, ∞)`. -/
theorem expSurv_tailTransform_zero {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    expSurv (tailTransform 0 v) = v := by
  rw [tailTransform_zero]
  have hnn : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos (le_of_lt hv0) hv1)
  rw [expSurv_eq hnn, neg_neg, Real.exp_log hv0]

theorem tailTransform_zero_expSurv {t : ℝ} (ht : 0 ≤ t) :
    tailTransform 0 (expSurv t) = t := by
  rw [tailTransform_zero, expSurv_eq ht, Real.log_exp, neg_neg]

/-- `L_{1/n}` and `simplexSurv n` are exact inverses between `(0, 1]` and `[0, n]`. -/
theorem simplexSurv_tailTransform {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    simplexSurv n (tailTransform (1 / (n : ℝ)) v) = v := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (1 / (n : ℝ)) ≠ 0 := by positivity
  rw [tailTransform_pos hne]
  have hdiv : (1 - v ^ (1 / (n : ℝ))) / (1 / (n : ℝ)) = (n : ℝ) * (1 - v ^ (1 / (n : ℝ))) := by
    field_simp
    ring
  rw [hdiv]
  have hpow_le : v ^ (1 / (n : ℝ)) ≤ 1 := Real.rpow_le_one (le_of_lt hv0) hv1 (by positivity)
  have hpow_nn : 0 ≤ v ^ (1 / (n : ℝ)) := Real.rpow_nonneg (le_of_lt hv0) _
  have ht_nn : 0 ≤ (n : ℝ) * (1 - v ^ (1 / (n : ℝ))) := by nlinarith
  rw [simplexSurv_eq ht_nn]
  have harg : 1 - (n : ℝ) * (1 - v ^ (1 / (n : ℝ))) / (n : ℝ) = v ^ (1 / (n : ℝ)) := by
    field_simp
  rw [harg, max_eq_right hpow_nn, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hv0)]
  have hmul : 1 / (n : ℝ) * (n : ℝ) = 1 := by field_simp
  rw [hmul, Real.rpow_one]

theorem tailTransform_simplexSurv {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht0 : 0 ≤ t) (htn : t ≤ (n : ℝ)) :
    tailTransform (1 / (n : ℝ)) (simplexSurv n t) = t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hne : (1 / (n : ℝ)) ≠ 0 := by positivity
  rw [tailTransform_pos hne, simplexSurv_eq ht0]
  have hsub_nn : 0 ≤ 1 - t / (n : ℝ) := by
    have : t / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr htn
    linarith
  rw [max_eq_right hsub_nn, ← Real.rpow_natCast, ← Real.rpow_mul hsub_nn]
  have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
  rw [hmul, Real.rpow_one]
  field_simp

/-- Degree monotonicity of Chebyshev polynomials on `[1, ∞)`: `j ≤ k → T_j(a) ≤ T_k(a)`. -/
theorem chebT_le_of_le {j k : ℕ} (hjk : j ≤ k) {a : ℝ} (ha : 1 ≤ a) :
    (chebT j).eval a ≤ (chebT k).eval a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction m with
  | zero => simp
  | succ m ih =>
    exact (ih (Nat.le_add_right j m)).trans (chebT_one_le_and_le_succ ha (j + m)).2

/-- Trigonometric identity `T_k(cos θ) = cos (k * θ)` for all `k : ℕ`. -/
lemma chebT_eval_cos (θ : ℝ) : ∀ k : ℕ, (chebT k).eval (Real.cos θ) = Real.cos ((k : ℝ) * θ)
  | 0 => by simp [chebT_zero]
  | 1 => by simp [chebT_one]
  | k + 2 => by
    have hrec : (chebT (k + 2)).eval (Real.cos θ) =
        2 * Real.cos θ * (chebT (k + 1)).eval (Real.cos θ) - (chebT k).eval (Real.cos θ) := by
      rw [chebT_add_two]; simp
    rw [hrec, chebT_eval_cos θ (k + 1), chebT_eval_cos θ k]
    push_cast
    have h1 := Real.cos_add (((k : ℝ) + 1) * θ) θ
    have h2 := Real.cos_sub (((k : ℝ) + 1) * θ) θ
    have ha : ((k : ℝ) + 1) * θ + θ = ((k : ℝ) + 2) * θ := by ring
    have hs : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
    rw [ha] at h1
    rw [hs] at h2
    linarith

/-- Classical bound `|T_k(x)| ≤ 1` for `|x| ≤ 1` (Section 2, line 102). -/
theorem chebT_abs_le_one (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(chebT k).eval x| ≤ 1 := by
  rw [abs_le] at hx
  set θ : ℝ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  rw [← hcos, chebT_eval_cos θ k]
  exact Real.abs_cos_le_one ((k : ℝ) * θ)

/-- The Section 2 envelope equals `max 1 |T_k(2w/t - 1)|` for all `t > 0`, `w ≥ 0` (lines 102–104). -/
theorem envelope_eq_max_abs {k : ℕ} {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    envelope k t w = max 1 |(chebT k).eval (2 * w / t - 1)| := by
  unfold envelope
  split_ifs with h
  · have hwt0 : 0 ≤ w / t := div_nonneg hw (le_of_lt ht)
    have hwt1 : w / t ≤ 1 := (div_le_one ht).mpr h
    have habs : |2 * w / t - 1| ≤ 1 := by
      have heq : 2 * w / t = 2 * (w / t) := by ring
      rw [heq, abs_le]
      constructor <;> linarith
    exact (max_eq_left (chebT_abs_le_one k habs)).symm
  · push_neg at h
    have ha : 1 ≤ 2 * w / t - 1 := by
      have h1 : 1 ≤ w / t := (one_le_div ht).mpr (le_of_lt h)
      have heq : 2 * w / t = 2 * (w / t) := by ring
      linarith
    have hge1 : 1 ≤ (chebT k).eval (2 * w / t - 1) := chebT_ge_one ha
    rw [abs_of_nonneg (by linarith : 0 ≤ (chebT k).eval (2 * w / t - 1))]
    exact (max_eq_right hge1).symm

/-- Exact threshold-set equivalence for the Section 2 envelope (lines 99–101):
for `k ≥ 1`, `t > 0`, `a ≥ 1`, and `b = T_k(a)`,
`b < F_t(w) ↔ (1 + a) * t / 2 < w` for every `w ≥ 0`. -/
theorem envelope_gt_iff {k : ℕ} (hk : 1 ≤ k) {t a w : ℝ}
    (ht : 0 < t) (ha : 1 ≤ a) :
    (chebT k).eval a < envelope k t w ↔ (1 + a) * t / 2 < w := by
  have hb_ge1 : 1 ≤ (chebT k).eval a := chebT_ge_one ha
  unfold envelope
  split_ifs with h
  · constructor
    · intro hlt; linarith
    · intro hw
      have : t ≤ (1 + a) * t / 2 := by nlinarith
      linarith
  · push_neg at h
    have hw_a : 1 ≤ 2 * w / t - 1 := by
      have h1 : 1 ≤ w / t := (one_le_div ht).mpr (le_of_lt h)
      have heq : 2 * w / t = 2 * (w / t) := by ring
      linarith
    have hsm := (chebT_strictMonoOn hk).lt_iff_lt ha hw_a
    rw [hsm]
    have hmul : a < 2 * w / t - 1 ↔ (1 + a) * t / 2 < w := by
      constructor
      · intro hlt
        have : a + 1 < 2 * w / t := by linarith
        have := (lt_div_iff₀ ht).mp this
        linarith
      · intro hlt
        have : (a + 1) * t < 2 * w := by linarith
        have := (lt_div_iff₀ ht).mpr this
        linarith
    exact hmul

/-! ### Section 4: Conditional survival identities & monotonicity of `D(b)` -/

/-- Memorylessness of the exponential law (`θ = 0`, lines 146–151). -/
theorem expSurv_cond_eq {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) :
    expSurv (t + y) / expSurv t = expSurv y := by
  rw [expSurv_eq (add_nonneg ht hy), expSurv_eq ht, expSurv_eq hy]
  have : Real.exp (-(t + y)) = Real.exp (-t) * Real.exp (-y) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  have hne : Real.exp (-t) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp

/-- Conditional survival identity for the simplex law (`θ = 1 / n`, lines 146–150):
for `0 ≤ t < n` and `y ≥ 0`, `S(t + (1 - t/n) y) / S(t) = S(y)`. -/
theorem simplexSurv_cond_eq {n : ℕ} (hn : 1 ≤ n) {t y : ℝ}
    (ht0 : 0 ≤ t) (htn : t < (n : ℝ)) (hy : 0 ≤ y) :
    simplexSurv n (t + (1 - (1 / (n : ℝ)) * t) * y) / simplexSurv n t = simplexSurv n y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : 0 < 1 - t / (n : ℝ) := by
    have : t / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr htn
    linarith
  have hfac_eq : 1 - (1 / (n : ℝ)) * t = 1 - t / (n : ℝ) := by ring
  rw [hfac_eq]
  have harg_nn : 0 ≤ t + (1 - t / (n : ℝ)) * y := by positivity
  rw [simplexSurv_eq harg_nn, simplexSurv_eq ht0, simplexSurv_eq hy]
  rw [max_eq_right (le_of_lt hfac_pos)]
  have hlin : 1 - (t + (1 - t / (n : ℝ)) * y) / (n : ℝ) =
      (1 - t / (n : ℝ)) * (1 - y / (n : ℝ)) := by
    field_simp; ring
  rw [hlin]
  have hmax : max 0 ((1 - t / (n : ℝ)) * (1 - y / (n : ℝ))) =
      (1 - t / (n : ℝ)) * max 0 (1 - y / (n : ℝ)) := by
    rw [mul_max_of_nonneg _ _ (le_of_lt hfac_pos), mul_zero]
  rw [hmax, mul_pow]
  have hne : (1 - t / (n : ℝ)) ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hfac_pos)
  exact mul_div_cancel_left₀ _ hne

/-- Explicit `c(b)` and `D(b) = b - c(b)` for the exponential model (`θ = 0`). -/
noncomputable def c_exp (b : ℝ) : ℝ :=
  Real.exp (-1 / b) / (1 - Real.exp (-1 / b))

noncomputable def D_exp (b : ℝ) : ℝ :=
  b - c_exp b

theorem hasDerivAt_D_exp {b : ℝ} (hb : 0 < b) :
    HasDerivAt D_exp (1 - Real.exp (-1 / b) / (b ^ 2 * (1 - Real.exp (-1 / b)) ^ 2)) b := by
  set S : ℝ := Real.exp (-1 / b)
  have hS_lt1 : S < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show (-1 : ℝ) / b = -(1 / b) by ring]; linarith [div_pos one_pos hb])
  have h1S_ne : 1 - S ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hinv : HasDerivAt (fun s : ℝ => -1 / s) (1 / b ^ 2) b := by
    have h := (hasDerivAt_inv hb_ne).const_mul (-1 : ℝ)
    simpa [div_eq_mul_inv] using h
  have hS : HasDerivAt (fun s : ℝ => Real.exp (-1 / s)) (S / b ^ 2) b := by
    have h := (Real.hasDerivAt_exp (-1 / b)).comp b hinv
    convert h using 1
    dsimp only [S]
    ring
  have h1S : HasDerivAt (fun s : ℝ => 1 - Real.exp (-1 / s)) (-(S / b ^ 2)) b := by
    simpa using (hasDerivAt_const b (1 : ℝ)).sub hS
  have hc : HasDerivAt c_exp (S / (b ^ 2 * (1 - S) ^ 2)) b := by
    have h := hS.div h1S h1S_ne
    convert h using 1
    field_simp
    ring
  exact (hasDerivAt_id b).sub hc

theorem D_exp_monotoneOn : MonotoneOn D_exp (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro b hb
    exact (hasDerivAt_D_exp hb).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioi] at hb
    exact (hasDerivAt_D_exp hb).differentiableAt.differentiableWithinAt
  · intro b hb
    rw [interior_Ioi] at hb
    rw [(hasDerivAt_D_exp hb).deriv]
    linarith [dc_db_exp_le_one hb]

/-- `D_exp b ≥ 0` for all `b > 0` (direct check: `e^{-1/b} ≤ 1 - ...` i.e., `b ≥ e^{-1/b}/(1 - e^{-1/b})`). -/
theorem D_exp_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ D_exp b := by
  unfold D_exp c_exp
  have hx : 0 < 1 / b := div_pos one_pos hb
  have hS_lt1 : Real.exp (-1 / b) < 1 := Real.exp_lt_one_iff.mpr (by
    rw [show (-1 : ℝ) / b = -(1 / b) by ring]; linarith)
  have h1S_pos : 0 < 1 - Real.exp (-1 / b) := by linarith
  have hexp_ge : 1 + 1 / b ≤ Real.exp (1 / b) := by
    linarith [Real.add_one_le_exp (1 / b)]
  have hmul : Real.exp (-1 / b) * Real.exp (1 / b) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hle : Real.exp (-1 / b) ≤ b * (1 - Real.exp (-1 / b)) := by
    have h1 : Real.exp (-1 / b) * (1 + 1 / b) ≤ 1 := by
      calc Real.exp (-1 / b) * (1 + 1 / b)
          ≤ Real.exp (-1 / b) * Real.exp (1 / b) := by
              gcongr
        _ = 1 := hmul
    have h2 : Real.exp (-1 / b) * (1 / b) ≤ 1 - Real.exp (-1 / b) := by linarith
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hb)
    have hsimp : b * (Real.exp (-1 / b) * (1 / b)) = Real.exp (-1 / b) := by field_simp
    linarith
  have := (div_le_iff₀ h1S_pos).mpr hle
  linarith

/-- Explicit `c(b)` and `D(b) = b - c(b)` for the simplex model (`0 < θ ≤ 1`). -/
noncomputable def c_simp (θ b : ℝ) : ℝ :=
  let S := (b / (b + θ)) ^ (1 / θ)
  S / (1 - S)

noncomputable def D_simp (θ b : ℝ) : ℝ :=
  b - c_simp θ b

theorem hasDerivAt_D_simp {θ b : ℝ} (hθ0 : 0 < θ) (hb : 0 < b) :
    let S := (b / (b + θ)) ^ (1 / θ)
    HasDerivAt (D_simp θ) (1 - S / (b * (b + θ) * (1 - S) ^ 2)) b := by
  intro S
  have hbt : 0 < b + θ := by linarith
  have hratio_pos : 0 < b / (b + θ) := div_pos hb hbt
  have hratio_lt1 : b / (b + θ) < 1 := (div_lt_one hbt).mpr (by linarith)
  have hS_lt1 : S < 1 := Real.rpow_lt_one (le_of_lt hratio_pos) hratio_lt1 (by positivity)
  have h1S_ne : 1 - S ≠ 0 := by linarith
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hbt_ne : b + θ ≠ 0 := ne_of_gt hbt
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ0
  have hrat : HasDerivAt (fun s : ℝ => s / (s + θ)) (θ / (b + θ) ^ 2) b := by
    have h := (hasDerivAt_id b).div ((hasDerivAt_id b).add_const θ) hbt_ne
    convert h using 1
    field_simp
  have hS : HasDerivAt (fun s : ℝ => (s / (s + θ)) ^ (1 / θ)) (S / (b * (b + θ))) b := by
    have h := hrat.rpow_const (p := 1 / θ) (Or.inl (ne_of_gt hratio_pos))
    convert h using 1
    have hpow_split : (b / (b + θ)) ^ (1 / θ - 1) * (b / (b + θ)) = S := by
      rw [← Real.rpow_add_one (ne_of_gt hratio_pos)]
      congr 1; ring
    have heq : θ / (b + θ) ^ 2 * (1 / θ) * (b / (b + θ)) ^ (1 / θ - 1) =
        ((b / (b + θ)) ^ (1 / θ - 1) * (b / (b + θ))) / (b * (b + θ)) := by
      field_simp
      ring
    rw [heq, hpow_split]
  have h1S : HasDerivAt (fun s : ℝ => 1 - (s / (s + θ)) ^ (1 / θ)) (-(S / (b * (b + θ)))) b := by
    simpa using (hasDerivAt_const b (1 : ℝ)).sub hS
  have hc : HasDerivAt (c_simp θ) (S / (b * (b + θ) * (1 - S) ^ 2)) b := by
    have h := hS.div h1S h1S_ne
    convert h using 1
    field_simp
    ring
  exact (hasDerivAt_id b).sub hc

theorem D_simp_monotoneOn {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    MonotoneOn (D_simp θ) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro b hb
    exact (hasDerivAt_D_simp hθ0 hb).continuousAt.continuousWithinAt
  · intro b hb
    rw [interior_Ioi] at hb
    exact (hasDerivAt_D_simp hθ0 hb).differentiableAt.differentiableWithinAt
  · intro b hb
    rw [interior_Ioi] at hb
    rw [(hasDerivAt_D_simp hθ0 hb).deriv]
    linarith [dc_db_simplex_le_one hθ0 hθ1 hb]

private lemma one_add_mul_le_rpow_ge_one {x p : ℝ} (hx : 0 ≤ x) (hp : 1 ≤ p) :
    1 + p * x ≤ (1 + x) ^ p := by
  let g : ℝ → ℝ := fun z => (1 + z) ^ p - (1 + p * z)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro z hz
      have hz0 : 0 ≤ z := Set.mem_Ici.mp hz
      have hne : 1 + z ≠ 0 := by linarith
      have hd1 := ((hasDerivAt_id z).const_add 1).rpow_const (p := p) (Or.inl hne)
      have hd2 := ((hasDerivAt_id z).const_mul p).const_add 1
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := hz
      have hne : 1 + z ≠ 0 := by linarith
      have hd1 := ((hasDerivAt_id z).const_add 1).rpow_const (p := p) (Or.inl hne)
      have hd2 := ((hasDerivAt_id z).const_mul p).const_add 1
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz0 : 0 < z := hz
      have hne : 1 + z ≠ 0 := by linarith
      have hd1 := ((hasDerivAt_id z).const_add 1).rpow_const (p := p) (Or.inl hne)
      have hd2 := ((hasDerivAt_id z).const_mul p).const_add 1
      have hsub : HasDerivAt g (p * (1 + z) ^ (p - 1) - p) z := by
        convert hd1.sub hd2 using 1
        dsimp only [id]; ring
      rw [hsub.deriv]
      have hge1 : 1 ≤ (1 + z) ^ (p - 1) := Real.one_le_rpow (by linarith) (by linarith)
      nlinarith
  have hle : g 0 ≤ g x := hmono Set.left_mem_Ici hx hx
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

/-- `D_simp θ b ≥ 0` for all `0 < θ ≤ 1`, `b > 0` (via Bernoulli `(1 + θ/b)^(1/θ) ≥ 1 + 1/b`). -/
theorem D_simp_nonneg {θ b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hb : 0 < b) :
    0 ≤ D_simp θ b := by
  unfold D_simp c_simp
  set S : ℝ := (b / (b + θ)) ^ (1 / θ)
  have hbt : 0 < b + θ := by linarith
  have hratio_pos : 0 < b / (b + θ) := div_pos hb hbt
  have hratio_lt1 : b / (b + θ) < 1 := (div_lt_one hbt).mpr (by linarith)
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hratio_pos _
  have hS_lt1 : S < 1 := Real.rpow_lt_one (le_of_lt hratio_pos) hratio_lt1 (by positivity)
  have h1S_pos : 0 < 1 - S := by linarith
  have hS_inv : S⁻¹ = (1 + θ / b) ^ (1 / θ) := by
    change ((b / (b + θ)) ^ (1 / θ))⁻¹ = _
    rw [← Real.inv_rpow (le_of_lt hratio_pos)]
    congr 1
    field_simp
  have hbern : 1 + 1 / b ≤ (1 + θ / b) ^ (1 / θ) := by
    have h1 : 1 ≤ 1 / θ := (one_le_div hθ0).mpr hθ1
    have h := one_add_mul_le_rpow_ge_one (by positivity : 0 ≤ θ / b) h1
    have hmul : (1 / θ) * (θ / b) = 1 / b := by field_simp
    rwa [hmul] at h
  have hS_mul : S * (1 + 1 / b) ≤ 1 := by
    calc S * (1 + 1 / b)
        ≤ S * (1 + θ / b) ^ (1 / θ) := by gcongr
      _ = S * S⁻¹ := by rw [hS_inv]
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hS_pos)
  have hle : S ≤ b * (1 - S) := by
    have h2 : S * (1 / b) ≤ 1 - S := by linarith
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt hb)
    have hsimp : b * (S * (1 / b)) = S := by field_simp
    linarith
  have := (div_le_iff₀ h1S_pos).mpr hle
  linarith

/-! ### Section 1: Uniform interval (`n = 1`), `r = 1` factorial form, and log-concave collapse -/

/-- Exact moment for the uniform interval (`n = 1`, lines 73–75): `m_r = 1 / (1 + r)`. -/
theorem simplexMoment_one {r : ℝ} (hr : 0 < r) :
    simplexMoment 1 r = 1 / (1 + r) := by
  unfold simplexMoment
  simp only [Nat.cast_one, Real.one_rpow, one_mul]
  have hG2 : Real.Gamma (1 + (1 : ℝ)) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  have hGadd : Real.Gamma (1 + (1 : ℝ) + r) = (1 + r) * Real.Gamma (1 + r) := by
    rw [show 1 + (1 : ℝ) + r = (1 + r) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  rw [hG2, mul_one, hGadd]
  have hGpos : Real.Gamma (1 + r) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  field_simp
  ring

/-- As `r ↓ 0`, `m_r^{1/r} = (1 + r)^{-1/r} → e^{-1}` for `n = 1` (line 75). -/
theorem simplexMoment_one_rpow_tendsto :
    Tendsto (fun r : ℝ => (simplexMoment 1 r) ^ (1 / r)) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
  have hd : HasDerivAt (fun r : ℝ => Real.log (1 + r)) 1 0 := by
    have h2 : HasDerivAt (fun r : ℝ => 1 + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h1 : HasDerivAt Real.log 1 (1 + 0) := by
      simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    have h := h1.comp (0 : ℝ) h2
    simpa using h
  have hslope := hd.tendsto_slope_zero_right
  have hlog : Tendsto (fun r : ℝ => -(Real.log (1 + r) / r)) (𝓝[>] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun r : ℝ => Real.log (1 + r) / r) (𝓝[>] 0) (𝓝 1) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r _
      simp only [smul_eq_mul, zero_add, add_zero, Real.log_one, sub_zero]
      ring
    exact h1.neg
  have hexp := (Real.continuous_exp.tendsto (-1)).comp hlog
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  have h1r_pos : 0 < 1 + r := by linarith
  dsimp only [Function.comp_apply]
  rw [simplexMoment_one hr_pos,
      Real.rpow_def_of_pos (div_pos one_pos h1r_pos),
      Real.log_div one_ne_zero (ne_of_gt h1r_pos), Real.log_one, zero_sub]
  congr 1
  ring

/-- On the uniform interval (`n = 1`), constant polynomials strictly dominate for small `r > 0`:
`C_affine r (simplexMoment 1 r) = 1` eventually as `r ↓ 0` (lines 73–76). -/
theorem C_affine_simplex_one_eq_one_eventually :
    ∀ᶠ r in 𝓝[>] 0, C_affine r (simplexMoment 1 r) = 1 := by
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  have hlim : Tendsto (fun r : ℝ => 2 * (simplexMoment 1 r) ^ (1 / r))
      (𝓝[>] 0) (𝓝 (2 * Real.exp (-1))) :=
    simplexMoment_one_rpow_tendsto.const_mul 2
  have hlt : 2 * Real.exp (-1) < 1 := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with r hr
  unfold C_affine
  exact max_eq_left (le_of_lt hr)

/-- At `r = 1`, the log-concave constant is `2^{2 - 1/k} * (k!)^{1/k}` (line 76). -/
theorem C_high_exp_at_one {k : ℕ} (_hk : 1 ≤ k) :
    C_high k 1 (expMoment (k : ℝ)) = 2 ^ (2 - 1 / (k : ℝ)) * (k.factorial : ℝ) ^ (1 / (k : ℝ)) := by
  unfold C_high expMoment
  rw [mul_one, show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]

/-! ### Abstract & Section 1: `2 * Γ(1 + r)^{1/r} ≥ 1` for all `r > 0` -/

private lemma two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let g : ℝ → ℝ := fun z => Real.log z - 2 * (z - 1) / (z + 1)
  have hg1 : g 1 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hz)
      have hd1 := Real.hasDerivAt_log (ne_of_gt hz_pos)
      have hd2 := (((hasDerivAt_id z).sub_const 1).const_mul 2).div
        ((hasDerivAt_id z).add_const 1) (by linarith : z + 1 ≠ 0)
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans zero_lt_one hz
      have hd1 := Real.hasDerivAt_log (ne_of_gt hz_pos)
      have hd2 := (((hasDerivAt_id z).sub_const 1).const_mul 2).div
        ((hasDerivAt_id z).add_const 1) (by linarith : z + 1 ≠ 0)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      have hz_pos : 0 < z := lt_trans zero_lt_one hz
      have hd1 := Real.hasDerivAt_log (ne_of_gt hz_pos)
      have hd2 := (((hasDerivAt_id z).sub_const 1).const_mul 2).div
        ((hasDerivAt_id z).add_const 1) (by linarith : z + 1 ≠ 0)
      have hsub : HasDerivAt g (z⁻¹ - (2 * 1 * (z + 1) - 2 * (z - 1) * 1) / (z + 1) ^ 2) z := by
        simpa [g] using hd1.sub hd2
      rw [hsub.deriv]
      have hne1 : z ≠ 0 := ne_of_gt hz_pos
      have hne2 : z + 1 ≠ 0 := by linarith
      have hcalc : z⁻¹ - (2 * 1 * (z + 1) - 2 * (z - 1) * 1) / (z + 1) ^ 2 =
          (z - 1) ^ 2 / (z * (z + 1) ^ 2) := by
        field_simp
        ring
      rw [hcalc]
      positivity
  have hle : g 1 ≤ g x := hmono Set.left_mem_Ici hx hx
  rw [hg1] at hle
  dsimp only [g] at hle
  linarith

private lemma exp_neg_le_quad {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
  let g : ℝ → ℝ := fun z => 1 - z + z ^ 2 / 2 - Real.exp (-z)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (by fun_prop : Continuous g).continuousOn
    · intro z _
      have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + z) z := by
        have ha := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
        have hb := ((hasDerivAt_pow 2 z).div_const 2)
        convert ha.add hb using 1
        ring
      have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
        have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
        convert h using 1; ring
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro z _
      have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + z) z := by
        have ha := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
        have hb := ((hasDerivAt_pow 2 z).div_const 2)
        convert ha.add hb using 1
        ring
      have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-z)) z := by
        have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
        convert h using 1; ring
      rw [(hd1.sub hd2).deriv]
      linarith [Real.add_one_le_exp (-z)]
  have hle : g 0 ≤ g w := hmono Set.left_mem_Ici hw hw
  rw [hg0] at hle
  dsimp only [g] at hle
  linarith

private lemma log_quad_integral_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    -(29 : ℝ) / 36 ≤ ∫ w in ε..1, Real.log w * (1 - w + w ^ 2 / 2) := by
  let F : ℝ → ℝ := fun w =>
    w * Real.log w - w - (w ^ 2 / 2 * Real.log w - w ^ 2 / 4) +
    (w ^ 3 / 6 * Real.log w - w ^ 3 / 18)
  have hderiv : ∀ w ∈ Set.uIcc ε 1,
      HasDerivAt F (Real.log w * (1 - w + w ^ 2 / 2)) w := by
    intro w hw
    rw [Set.uIcc_of_le (le_of_lt hε1)] at hw
    have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
    have hlog := Real.hasDerivAt_log (ne_of_gt hw_pos)
    have ht1 : HasDerivAt (fun z : ℝ => z * Real.log z - z) (Real.log w) w := by
      convert ((hasDerivAt_id w).mul hlog).sub (hasDerivAt_id w) using 1
      have : w ≠ 0 := ne_of_gt hw_pos
      field_simp
    have ht2 : HasDerivAt (fun z : ℝ => z ^ 2 / 2 * Real.log z - z ^ 2 / 4) (w * Real.log w) w := by
      have hp := (hasDerivAt_pow 2 w).div_const 2
      have hq := (hasDerivAt_pow 2 w).div_const 4
      convert (hp.mul hlog).sub hq using 1
      have : w ≠ 0 := ne_of_gt hw_pos
      field_simp; ring
    have ht3 : HasDerivAt (fun z : ℝ => z ^ 3 / 6 * Real.log z - z ^ 3 / 18)
        (w ^ 2 / 2 * Real.log w) w := by
      have hp := (hasDerivAt_pow 3 w).div_const 6
      have hq := (hasDerivAt_pow 3 w).div_const 18
      convert (hp.mul hlog).sub hq using 1
      have : w ≠ 0 := ne_of_gt hw_pos
      field_simp; ring
    convert (ht1.sub ht2).add ht3 using 1
    ring
  have hcont : ContinuousOn (fun w : ℝ => Real.log w * (1 - w + w ^ 2 / 2)) (Set.uIcc ε 1) := by
    intro w hw
    rw [Set.uIcc_of_le (le_of_lt hε1)] at hw
    have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
    exact ((Real.continuousAt_log (ne_of_gt hw_pos)).mul (by fun_prop)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hF1 : F 1 = -(29 : ℝ) / 36 := by
    simp only [F, Real.log_one]; norm_num
  have hFε_le : F ε ≤ 0 := by
    simp only [F]
    have hlog_neg : Real.log ε ≤ 0 := Real.log_nonpos (le_of_lt hε0) (le_of_lt hε1)
    have hpos_coeff : 0 ≤ ε - ε ^ 2 / 2 + ε ^ 3 / 6 := by nlinarith
    have hneg_const : 0 ≤ ε - ε ^ 2 / 4 + ε ^ 3 / 18 := by nlinarith
    nlinarith
  rw [hF1, sub_eq_add_neg]
  exact le_add_of_nonneg_right (neg_nonneg.mpr hFε_le)

set_option maxHeartbeats 400000 in
private lemma exp_const_pos :
    0 < Real.log 2 * (1 - Real.exp (-5)) - 29 / 36 +
        Real.log (5 / 4) * (Real.exp (-(5 / 4)) - Real.exp (-(3 / 2))) +
        Real.log (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
        Real.log 2 * (Real.exp (-2) - Real.exp (-5)) := by
  have he_lo : (2.7 : ℝ) < Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, Nat.factorial] at h
    norm_num at h
    linarith
  have he_hi : Real.exp 1 < 2.75 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    simp only [abs_one, one_pow, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, Nat.factorial] at hb
    rw [abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  have hlog54 : (2 : ℝ) / 9 ≤ Real.log (5 / 4) := by
    have := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 5 / 4 by norm_num)
    norm_num at this; exact this
  have hlog32 : (2 : ℝ) / 5 ≤ Real.log (3 / 2) := by
    have := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    norm_num at this; exact this
  have hlog2 : (24 : ℝ) / 35 ≤ Real.log 2 := by
    have h43 : (2 : ℝ) / 7 ≤ Real.log (4 / 3) := by
      have := two_mul_sub_div_add_le_log (show (1 : ℝ) ≤ 4 / 3 by norm_num)
      norm_num at this; exact this
    have hmul : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have he2_lo : (0.132 : ℝ) < Real.exp (-2) := by
    have : Real.exp 2 < 2.75 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have := Real.exp_pos 1; nlinarith
    have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hinv, show (0.132 : ℝ) = (1 / 0.132)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.exp_pos 2) (by norm_num at this ⊢; linarith)
  have he2_hi : Real.exp (-2) < 0.138 := by
    have : 2.7 ^ 2 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hinv, show (0.138 : ℝ) = (1 / 0.138)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) (by norm_num at this ⊢; linarith)
  have he5_hi : Real.exp (-5) < 0.007 := by
    have h3 : 2.7 ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have h2 : 2.7 ^ 2 < Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    have h5 : 2.7 ^ 5 < Real.exp 5 := by
      rw [show (5 : ℝ) = 3 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have h2 : 2.7 ^ 2 < Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    have hinv : Real.exp (-5) = (Real.exp 5)⁻¹ := Real.exp_neg 5
    rw [hinv, show (0.007 : ℝ) = (1 / 0.007)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) (by norm_num at h5 ⊢; linarith)
  have he32_lo : (0.219 : ℝ) < Real.exp (-(3 / 2)) := by
    have h3 : Real.exp 3 < 2.75 ^ 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have hp := Real.exp_pos 1
      have h2 : Real.exp 1 * Real.exp 1 < 2.75 ^ 2 := by nlinarith
      nlinarith
    have hsq : (Real.exp (-(3 / 2))) ^ 2 = Real.exp (-3) := by
      rw [sq, ← Real.exp_add]; norm_num
    have he3 : (0.219 : ℝ) ^ 2 < Real.exp (-3) := by
      rw [Real.exp_neg, show (0.219 : ℝ) ^ 2 = ((0.219 : ℝ)⁻¹ ^ 2)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.exp_pos 3) (by norm_num at h3 ⊢; linarith)
    nlinarith [Real.exp_pos (-(3 / 2))]
  have he32_hi : Real.exp (-(3 / 2)) < 0.226 := by
    have h3 : 2.7 ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      have h2 : 2.7 ^ 2 < Real.exp 1 * Real.exp 1 := by nlinarith
      nlinarith
    have hsq : (Real.exp (-(3 / 2))) ^ 2 = Real.exp (-3) := by
      rw [sq, ← Real.exp_add]; norm_num
    have he3 : Real.exp (-3) < (0.226 : ℝ) ^ 2 := by
      rw [Real.exp_neg, show (0.226 : ℝ) ^ 2 = ((0.226 : ℝ)⁻¹ ^ 2)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by norm_num at h3 ⊢; linarith)
    nlinarith [Real.exp_pos (-(3 / 2))]
  have he54_lo : (0.282 : ℝ) < Real.exp (-(5 / 4)) := by
    have h5 : Real.exp 5 < 2.75 ^ 5 := by
      rw [show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num,
          Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      have hp := Real.exp_pos 1
      have h2 : Real.exp 1 * Real.exp 1 < 2.75 ^ 2 := by nlinarith
      have h3 : Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.75 ^ 3 := by nlinarith
      have h4 : Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 < 2.75 ^ 4 := by nlinarith
      nlinarith
    have h4 : (Real.exp (-(5 / 4))) ^ 4 = Real.exp (-5) := by
      have : (Real.exp (-(5 / 4))) ^ 4 =
          (Real.exp (-(5 / 4)) * Real.exp (-(5 / 4))) *
          (Real.exp (-(5 / 4)) * Real.exp (-(5 / 4))) := by ring
      rw [this, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have he5 : (0.282 : ℝ) ^ 4 < Real.exp (-5) := by
      rw [Real.exp_neg, show (0.282 : ℝ) ^ 4 = ((0.282 : ℝ)⁻¹ ^ 4)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.exp_pos 5) (by norm_num at h5 ⊢; linarith)
    by_contra h
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_not_gt h) 4
    linarith
  have ht1 : (24 : ℝ) / 35 * (1 + 0.132 - 2 * 0.007) ≤
      Real.log 2 * (1 + Real.exp (-2) - 2 * Real.exp (-5)) := by
    have ha : (0 : ℝ) ≤ 1 + 0.132 - 2 * 0.007 := by norm_num
    have hb : 1 + 0.132 - 2 * 0.007 ≤ 1 + Real.exp (-2) - 2 * Real.exp (-5) := by linarith
    exact mul_le_mul hlog2 hb ha (le_trans (by norm_num) hlog2)
  have ht2 : (2 : ℝ) / 9 * (0.282 - 0.226) ≤
      Real.log (5 / 4) * (Real.exp (-(5 / 4)) - Real.exp (-(3 / 2))) := by
    have ha : (0 : ℝ) ≤ 0.282 - 0.226 := by norm_num
    have hb : 0.282 - 0.226 ≤ Real.exp (-(5 / 4)) - Real.exp (-(3 / 2)) := by linarith
    exact mul_le_mul hlog54 hb ha (le_trans (by norm_num) hlog54)
  have ht3 : (2 : ℝ) / 5 * (0.219 - 0.138) ≤
      Real.log (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) := by
    have ha : (0 : ℝ) ≤ 0.219 - 0.138 := by norm_num
    have hb : 0.219 - 0.138 ≤ Real.exp (-(3 / 2)) - Real.exp (-2) := by linarith
    exact mul_le_mul hlog32 hb ha (le_trans (by norm_num) hlog32)
  have hsum : (24 : ℝ) / 35 * (1 + 0.132 - 2 * 0.007) - 29 / 36 +
      (2 : ℝ) / 9 * (0.282 - 0.226) + (2 : ℝ) / 5 * (0.219 - 0.138) > 0 := by
    norm_num
  linarith

private lemma intervalIntegral_exp_neg (a b : ℝ) :
    ∫ w in a..b, Real.exp (-w) = Real.exp (-a) - Real.exp (-b) := by
  have hd : ∀ w ∈ Set.uIcc a b, HasDerivAt (fun z : ℝ => -Real.exp (-z)) (Real.exp (-w)) w := by
    intro w _
    have h := ((Real.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).neg
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun w : ℝ => Real.exp (-w))).intervalIntegrable a b)]
  ring

/-- Abstract & Section 1 key bound for the log-concave class:
`2 * Γ(1 + r)^{1/r} ≥ 1` for every `r > 0`, so `max(1, 2 * Γ(1 + r)^{1/r}) = 2 * Γ(1 + r)^{1/r}`. -/
theorem two_mul_expMoment_rpow_ge_one {r : ℝ} (hr : 0 < r) :
    1 ≤ 2 * (expMoment r) ^ (1 / r) := by
  set c : ℝ := Real.log 2 * (1 - Real.exp (-5)) - 29 / 36 +
    Real.log (5 / 4) * (Real.exp (-(5 / 4)) - Real.exp (-(3 / 2))) +
    Real.log (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
    Real.log 2 * (Real.exp (-2) - Real.exp (-5))
  have hc_pos : 0 < c := exp_const_pos
  have hmain : ∀ ε : ℝ, 0 < ε → ε < 1 →
      1 - ε + r * (c - ε * Real.log 2) ≤ (2 : ℝ) ^ r * expMoment r := by
    intro ε hε0 hε1
    have hG_int : IntegrableOn (fun w : ℝ => w ^ r * Real.exp (-w)) (Set.Ioi 0) volume := by
      have := Real.GammaIntegral_convergent (by linarith : 0 < 1 + r)
      refine this.congr_fun (fun w _ => ?_) measurableSet_Ioi
      rw [show 1 + r - 1 = r by ring, mul_comm]
    have h2r_eq : (2 : ℝ) ^ r * expMoment r =
        ∫ w in Set.Ioi (0 : ℝ), (2 * w) ^ r * Real.exp (-w) := by
      rw [← expMoment_eq_integral (by linarith : -1 < r), ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      unfold expPdf
      rw [Real.mul_rpow (by norm_num) (le_of_lt hw)]
      ring
    rw [h2r_eq]
    have hint_2r : IntegrableOn (fun w : ℝ => (2 * w) ^ r * Real.exp (-w)) (Set.Ioi 0) volume := by
      refine IntegrableOn.congr_fun (hG_int.const_mul ((2 : ℝ) ^ r)) (fun w hw => ?_) measurableSet_Ioi
      rw [Real.mul_rpow (by norm_num) (le_of_lt hw)]
      ring
    -- Split (0, ∞) = (0, ε] ∪ (ε, 5] ∪ (5, ∞)
    have hsplit1 : ∫ w in Set.Ioi (0 : ℝ), (2 * w) ^ r * Real.exp (-w) =
        (∫ w in Set.Ioc (0 : ℝ) 5, (2 * w) ^ r * Real.exp (-w)) +
        (∫ w in Set.Ioi (5 : ℝ), (2 * w) ^ r * Real.exp (-w)) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
            (hint_2r.mono_set Set.Ioc_subset_Ioi_self)
            (hint_2r.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
      rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hsplit1]
    -- Tail bound on (5, ∞): (2w)^r ≥ 1, so integral ≥ exp(-5)
    have htail : Real.exp (-5) ≤ ∫ w in Set.Ioi (5 : ℝ), (2 * w) ^ r * Real.exp (-w) := by
      have hexp_tail : ∫ w in Set.Ioi (5 : ℝ), Real.exp (-w) = Real.exp (-5) := by
        have h := integral_exp_neg_Ioi (5 : ℝ)
        simpa using h
      rw [← hexp_tail]
      refine setIntegral_mono_on
        (integrableOn_exp_neg_Ioi (5 : ℝ))
        (hint_2r.mono_set (Set.Ioi_subset_Ioi (by norm_num)))
        measurableSet_Ioi fun w hw => ?_
      have h2w : 1 ≤ 2 * w := by linarith [Set.mem_Ioi.mp hw]
      have hpow : 1 ≤ (2 * w) ^ r := Real.one_le_rpow h2w (le_of_lt hr)
      nlinarith [Real.exp_pos (-w)]
    -- Drop (0, ε] (nonnegative integrand)
    have hdrop_eps : ∫ w in ε..5, (2 * w) ^ r * Real.exp (-w) ≤
        ∫ w in Set.Ioc (0 : ℝ) 5, (2 * w) ^ r * Real.exp (-w) := by
      rw [intervalIntegral.integral_of_le (by linarith : ε ≤ 5)]
      refine setIntegral_mono_set (hint_2r.mono_set Set.Ioc_subset_Ioi_self) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        exact mul_nonneg (Real.rpow_nonneg (by linarith [hw.1]) r) (le_of_lt (Real.exp_pos _))
      · exact Eventually.of_forall (Set.Ioc_subset_Ioc_left (le_of_lt hε0))
    -- Pointwise lower bound on [ε, 5]: (2w)^r ≥ 1 + r*(log 2 + log w)
    have hpw : ∀ w ∈ Set.Icc ε 5,
        (1 + r * (Real.log 2 + Real.log w)) * Real.exp (-w) ≤
        (2 * w) ^ r * Real.exp (-w) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
      have h1 : 1 + r * (Real.log 2 + Real.log w) ≤ (2 * w) ^ r := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * w),
            Real.log_mul (by norm_num) (ne_of_gt hw_pos)]
        have := Real.add_one_le_exp ((Real.log 2 + Real.log w) * r)
        linarith
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
    have hcont_lb : ContinuousOn (fun w : ℝ => (1 + r * (Real.log 2 + Real.log w)) * Real.exp (-w))
        (Set.Icc ε 5) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
      exact ((continuousAt_const.add (continuousAt_const.mul
        (continuousAt_const.add (Real.continuousAt_log (ne_of_gt hw_pos))))).mul
        (by fun_prop)).continuousWithinAt
    have hcont_rhs : ContinuousOn (fun w : ℝ => (2 * w) ^ r * Real.exp (-w)) (Set.Icc ε 5) := by
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
      exact (((continuousAt_const.mul continuousAt_id).rpow continuousAt_const
        (Or.inl (by linarith : 2 * w ≠ 0))).mul (by fun_prop)).continuousWithinAt
    have hmono_int : ∫ w in ε..5, (1 + r * (Real.log 2 + Real.log w)) * Real.exp (-w) ≤
        ∫ w in ε..5, (2 * w) ^ r * Real.exp (-w) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hcont_lb.intervalIntegrable_of_Icc (by linarith))
        (hcont_rhs.intervalIntegrable_of_Icc (by linarith)) hpw
    -- Linearity on [ε, 5]
    have hlin : ∫ w in ε..5, (1 + r * (Real.log 2 + Real.log w)) * Real.exp (-w) =
        (1 + r * Real.log 2) * (Real.exp (-ε) - Real.exp (-5)) +
        r * ∫ w in ε..5, Real.log w * Real.exp (-w) := by
      have hrew : (fun w : ℝ => (1 + r * (Real.log 2 + Real.log w)) * Real.exp (-w)) =
          (fun w : ℝ => (1 + r * Real.log 2) * Real.exp (-w) + r * (Real.log w * Real.exp (-w))) := by
        funext w; ring
      rw [hrew, intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral_exp_neg ε 5]
      · exact (by fun_prop : Continuous (fun w : ℝ => (1 + r * Real.log 2) * Real.exp (-w))).intervalIntegrable ε 5
      · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        intro w hw
        have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
        exact (continuousAt_const.mul ((Real.continuousAt_log (ne_of_gt hw_pos)).mul (by fun_prop))).continuousWithinAt
    -- Lower bound on ∫_ε^5 log w * exp(-w) dw
    have hlog_int_cont : ∀ a b : ℝ, 0 < a → a ≤ b →
        IntervalIntegrable (fun w : ℝ => Real.log w * Real.exp (-w)) volume a b := by
      intro a b ha hab
      refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
      intro w hw
      have hw_pos : 0 < w := lt_of_lt_of_le ha hw.1
      exact ((Real.continuousAt_log (ne_of_gt hw_pos)).mul (by fun_prop)).continuousWithinAt
    have hlog_split : ∫ w in ε..5, Real.log w * Real.exp (-w) =
        (∫ w in ε..1, Real.log w * Real.exp (-w)) +
        (∫ w in (1 : ℝ)..(5 / 4), Real.log w * Real.exp (-w)) +
        (∫ w in (5 / 4 : ℝ)..(3 / 2), Real.log w * Real.exp (-w)) +
        (∫ w in (3 / 2 : ℝ)..2, Real.log w * Real.exp (-w)) +
        (∫ w in (2 : ℝ)..5, Real.log w * Real.exp (-w)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (hlog_int_cont ε 1 hε0 (le_of_lt hε1)) (hlog_int_cont 1 (5 / 4) (by norm_num) (by norm_num)),
          intervalIntegral.integral_add_adjacent_intervals
            (hlog_int_cont ε (5 / 4) hε0 (by linarith)) (hlog_int_cont (5 / 4) (3 / 2) (by norm_num) (by norm_num)),
          intervalIntegral.integral_add_adjacent_intervals
            (hlog_int_cont ε (3 / 2) hε0 (by linarith)) (hlog_int_cont (3 / 2) 2 (by norm_num) (by norm_num)),
          intervalIntegral.integral_add_adjacent_intervals
            (hlog_int_cont ε 2 hε0 (by linarith)) (hlog_int_cont 2 5 (by norm_num) (by norm_num))]
    have hpiece1 : -(29 : ℝ) / 36 ≤ ∫ w in ε..1, Real.log w * Real.exp (-w) := by
      refine le_trans (log_quad_integral_ge hε0 hε1) ?_
      refine intervalIntegral.integral_mono_on (le_of_lt hε1) ?_
        (hlog_int_cont ε 1 hε0 (le_of_lt hε1)) ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hε1) ?_
        intro w hw
        have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
        exact ((Real.continuousAt_log (ne_of_gt hw_pos)).mul (by fun_prop)).continuousWithinAt
      · intro w hw
        have hw_pos : 0 < w := lt_of_lt_of_le hε0 hw.1
        have hlog_np : Real.log w ≤ 0 := Real.log_nonpos (le_of_lt hw_pos) hw.2
        have hexp := exp_neg_le_quad (le_of_lt hw_pos)
        nlinarith
    have hpiece2 : 0 ≤ ∫ w in (1 : ℝ)..(5 / 4), Real.log w * Real.exp (-w) := by
      refine intervalIntegral.integral_nonneg (by norm_num) fun w hw => ?_
      exact mul_nonneg (Real.log_nonneg hw.1) (le_of_lt (Real.exp_pos _))
    have hstep : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
        Real.log a * (Real.exp (-a) - Real.exp (-b)) ≤
        ∫ w in a..b, Real.log w * Real.exp (-w) := by
      intro a b ha hab
      have h1 : Real.log a * (Real.exp (-a) - Real.exp (-b)) =
          ∫ w in a..b, Real.log a * Real.exp (-w) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg a b]
      rw [h1]
      refine intervalIntegral.integral_mono_on hab
        ((by fun_prop : Continuous (fun w : ℝ => Real.log a * Real.exp (-w))).intervalIntegrable a b)
        (hlog_int_cont a b (by linarith) hab) fun w hw => ?_
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (by linarith) hw.1) (le_of_lt (Real.exp_pos _))
    have hpiece3 := hstep (5 / 4) (3 / 2) (by norm_num) (by norm_num)
    have hpiece4 := hstep (3 / 2) 2 (by norm_num) (by norm_num)
    have hpiece5 := hstep 2 5 (by norm_num) (by norm_num)
    have hexp_eps : 1 - ε ≤ Real.exp (-ε) := by
      linarith [Real.add_one_le_exp (-ε)]
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog_tot : -(29 : ℝ) / 36 +
        Real.log (5 / 4) * (Real.exp (-(5 / 4)) - Real.exp (-(3 / 2))) +
        Real.log (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
        Real.log 2 * (Real.exp (-2) - Real.exp (-5)) ≤
        ∫ w in ε..5, Real.log w * Real.exp (-w) := by
      linarith
    have hlin_lb : 1 - ε + r * (c - ε * Real.log 2) ≤
        ((1 + r * Real.log 2) * (Real.exp (-ε) - Real.exp (-5)) +
        r * ∫ w in ε..5, Real.log w * Real.exp (-w)) + Real.exp (-5) := by
      have h1 : (1 + r * Real.log 2) * (1 - ε - Real.exp (-5)) ≤
          (1 + r * Real.log 2) * (Real.exp (-ε) - Real.exp (-5)) := by
        gcongr
      have h2 := mul_le_mul_of_nonneg_left hlog_tot (le_of_lt hr)
      have hid : 1 - ε + r * (c - ε * Real.log 2) =
          ((1 + r * Real.log 2) * (1 - ε - Real.exp (-5)) +
          r * (-(29 : ℝ) / 36 +
            Real.log (5 / 4) * (Real.exp (-(5 / 4)) - Real.exp (-(3 / 2))) +
            Real.log (3 / 2) * (Real.exp (-(3 / 2)) - Real.exp (-2)) +
            Real.log 2 * (Real.exp (-2) - Real.exp (-5)))) + Real.exp (-5) := by
        dsimp only [c]
        ring
      rw [hid]
      exact add_le_add_right (add_le_add h1 h2) _
    have hfin : (1 + r * Real.log 2) * (Real.exp (-ε) - Real.exp (-5)) +
        r * ∫ w in ε..5, Real.log w * Real.exp (-w) ≤
        ∫ w in Set.Ioc (0 : ℝ) 5, (2 * w) ^ r * Real.exp (-w) := by
      rw [← hlin]
      exact hmono_int.trans hdrop_eps
    exact hlin_lb.trans (add_le_add hfin htail)
  -- Let ε ↓ 0 to get 1 ≤ 2^r * Γ(1 + r)
  have hbound : 1 ≤ (2 : ℝ) ^ r * expMoment r := by
    by_contra h
    have hlt : (2 : ℝ) ^ r * expMoment r < 1 := lt_of_not_ge h
    set δ : ℝ := 1 - (2 : ℝ) ^ r * expMoment r
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    set ε : ℝ := min (1 / 2) (δ / (2 * (1 + r * Real.log 2)))
    have hden_pos : 0 < 1 + r * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_small : ε * (1 + r * Real.log 2) ≤ δ / 2 := by
      have h1 : ε ≤ δ / (2 * (1 + r * Real.log 2)) := min_le_right _ _
      calc ε * (1 + r * Real.log 2)
          ≤ (δ / (2 * (1 + r * Real.log 2))) * (1 + r * Real.log 2) := by gcongr
        _ = δ / 2 := by field_simp; ring
    have hm := hmain ε hε0 hε1
    have hrc : 0 < r * c := mul_pos hr hc_pos
    linarith
  have hm_pos : 0 < expMoment r := expMoment_pos hr
  have hroot := Real.rpow_le_rpow zero_le_one hbound (by positivity : 0 ≤ 1 / r)
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (le_of_lt hm_pos),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show r * (1 / r) = 1 by field_simp, Real.rpow_one] at hroot
  exact hroot

/-- In the log-concave class (`θ = 0`), `C_{k,r} = 2^{2 - 1/k} * Γ(kr + 1)^{1/(kr)}`
for EVERY integer `k ≥ 1` and every `r > 0` (Abstract & lines 71–73). -/
theorem C_kr_exp_eq_C_high {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    C_kr k r (expMoment ((k : ℝ) * r)) = C_high k r (expMoment ((k : ℝ) * r)) := by
  by_cases hk2 : 2 ≤ k
  · exact C_kr_of_ge_two hk2 r _
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [C_kr_one]
    unfold C_affine C_high
    simp only [Nat.cast_one, one_mul, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    exact max_eq_right (two_mul_expMoment_rpow_ge_one hr)

end R193
