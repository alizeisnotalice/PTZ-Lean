import R363.Overlap

/-!
# R363 — Section 3: A weighted occupation identity

Defines the admissible box chain `BoxChain d`, the multi-dimensional average `avgFun`,
the maximal function `maximalAvg`, the log-offset `tSum`, the drift rate `kRate`,
the occupation weight `VFun`, and the subset weights `piWeight`.

Proves:
- nonnegativity of `VFun`,
- upper bound `avgFun C l x ≤ Real.exp (-tSum C l)` and divergence `tSum C l → +∞`,
- exact derivative identity for `pFun` (`sigma * a * p`),
- exact exponential tail identity for `E ~ Exp(2)`:
  `∫ v in Ioi 0, (G (z + v) - G z) * (2 * exp (-2v)) = (1/2) * ∫ v in Ioi 0, g (z + v) * (2 * exp (-2v))`,
- exact affine-in-`p_i` identity and Lemma 3.1 (`occ_continuous_ineq`, `occ_band_ineq`).
-/

namespace R363

open MeasureTheory Set Real Filter Topology

noncomputable section

/-- An admissible box and nondecreasing chain of rectangular half-widths in `ℝ^d`. -/
structure BoxChain (d : ℕ) where
  s : Fin d → ℝ
  hs_pos : ∀ i, 0 < s i
  r : Fin d → ℝ → ℝ
  hr_pos : ∀ i l, 0 < r i l
  hr_mono : ∀ i, Monotone (r i)
  hr_cont : ∀ i, Continuous (r i)
  hr_unbounded : ∃ i, Tendsto (r i) atTop atTop
  /-- Nonnegative Borel representative of `(log r_i)'`. -/
  a : Fin d → ℝ → ℝ
  ha_nonneg : ∀ i l, 0 ≤ a i l
  ha_meas : ∀ i, Measurable (a i)

/-- Volume of the box `Q = ∏ i, [-s_i, s_i]`. -/
def boxVol {d : ℕ} (C : BoxChain d) : ℝ :=
  ∏ i : Fin d, (2 * C.s i)

lemma boxVol_pos {d : ℕ} (C : BoxChain d) : 0 < boxVol C :=
  Finset.prod_pos fun i _ => by linarith [C.hs_pos i]

/-- Multi-dimensional centered average `A_l(x) = ∏ i, h_i(l, x_i)`. -/
def avgFun {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, hFun (C.s i) (C.r i l) (x i)

/-- Normalized average product `∏ i, m_i(l, x_i)`. -/
def mProd {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, mFun (C.s i) (C.r i l) (x i)

/-- Log-offset `t(l) = ∑ i, log⁺(r_i(l) / s_i)`. -/
def tSum {d : ℕ} (C : BoxChain d) (l : ℝ) : ℝ :=
  ∑ i : Fin d, tCoord (C.s i) (C.r i l)

/-- Negative log average `T_l(x) = -log A_l(x)` (finite on `{A_l(x) > 0}`). -/
def negLogAvg {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) : ℝ :=
  -Real.log (avgFun C l x)

/-- Centered maximal average `M(x) = ⨆ l : ℝ, A_l(x)`. -/
def maximalAvg {d : ℕ} (C : BoxChain d) (x : Fin d → ℝ) : ℝ :=
  ⨆ l : ℝ, avgFun C l x

/-- Sign factor `σ_i(l) = 1` if `r_i(l) < s_i`, `-1` if `r_i(l) ≥ s_i`. -/
def sigma {d : ℕ} (C : BoxChain d) (i : Fin d) (l : ℝ) : ℝ :=
  if C.r i l < C.s i then 1 else -1

/-- Rate `k(l) = ∑_{r_i(l) ≥ s_i} a_i(l)`. -/
def kRate {d : ℕ} (C : BoxChain d) (l : ℝ) : ℝ :=
  ∑ i : Fin d, if C.r i l < C.s i then 0 else C.a i l

/-- Weighted occupation density `V_l(x) = k(l) + (1/2) * ∑ i, σ_i(l) * a_i(l) * B_i(l, x_i)`. -/
def VFun {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) : ℝ :=
  kRate C l + (1 / 2 : ℝ) * ∑ i : Fin d, sigma C i l * C.a i l * BFun (C.s i) (C.r i l) (x i)

/-- Coordinate contribution to `V_l(x)`. -/
def VCoord {d : ℕ} (C : BoxChain d) (i : Fin d) (l : ℝ) (xi : ℝ) : ℝ :=
  if C.r i l < C.s i then
    C.a i l * BFun (C.s i) (C.r i l) xi / 2
  else
    C.a i l * (1 - BFun (C.s i) (C.r i l) xi / 2)

lemma VFun_eq_sum_VCoord {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    VFun C l x = ∑ i : Fin d, VCoord C i l (x i) := by
  unfold VFun kRate VCoord sigma
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma VCoord_nonneg {d : ℕ} (C : BoxChain d) (i : Fin d) (l : ℝ) (xi : ℝ) :
    0 ≤ VCoord C i l xi := by
  unfold VCoord
  have ha := C.ha_nonneg i l
  have hB0 := BFun_nonneg (C.s i) (C.r i l) xi
  have hB1 := BFun_le_one (C.s i) (C.r i l) xi
  split_ifs
  · exact div_nonneg (mul_nonneg ha hB0) (by norm_num)
  · exact mul_nonneg ha (by linarith)

lemma VFun_nonneg {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    0 ≤ VFun C l x := by
  rw [VFun_eq_sum_VCoord]
  exact Finset.sum_nonneg fun i _ => VCoord_nonneg C i l (x i)

lemma avgFun_nonneg {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    0 ≤ avgFun C l x :=
  Finset.prod_nonneg fun i _ => hFun_nonneg (C.hr_pos i l)

lemma avgFun_le_one {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    avgFun C l x ≤ 1 := by
  unfold avgFun
  calc
    ∏ i : Fin d, hFun (C.s i) (C.r i l) (x i)
        ≤ ∏ _i : Fin d, (1 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hFun_nonneg (C.hr_pos i l))
            (fun i _ => hFun_le_one (C.hs_pos i) (C.hr_pos i l))
    _ = 1 := Finset.prod_const_one

lemma avgFun_bddAbove {d : ℕ} (C : BoxChain d) (x : Fin d → ℝ) :
    BddAbove (Set.range fun l => avgFun C l x) :=
  ⟨1, by rintro _ ⟨l, rfl⟩; exact avgFun_le_one C l x⟩

lemma maximalAvg_le_one {d : ℕ} (C : BoxChain d) (x : Fin d → ℝ) :
    maximalAvg C x ≤ 1 :=
  ciSup_le fun l => avgFun_le_one C l x

lemma avgFun_le_exp_neg_tSum {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    avgFun C l x ≤ Real.exp (-tSum C l) := by
  unfold avgFun tSum
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => hFun_nonneg (C.hr_pos i l)) fun i _ => ?_
  rw [exp_neg_tCoord (C.hs_pos i) (C.hr_pos i l)]
  exact hFun_le_bFun (C.hs_pos i) (C.hr_pos i l)

lemma avgFun_eq_exp_neg_tSum_mul_mProd {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    avgFun C l x = Real.exp (-tSum C l) * mProd C l x := by
  unfold avgFun tSum mProd
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_neg_tCoord (C.hs_pos i) (C.hr_pos i l), hFun_eq_b_mul_m (C.hs_pos i) (C.hr_pos i l)]

lemma avgFun_pos_iff {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ) :
    0 < avgFun C l x ↔ ∀ i, |x i| < C.s i + C.r i l := by
  unfold avgFun
  constructor
  · intro h i
    have hpos : 0 < hFun (C.s i) (C.r i l) (x i) := by
      by_contra hle
      push_neg at hle
      have hzero : hFun (C.s i) (C.r i l) (x i) = 0 :=
        le_antisymm hle (hFun_nonneg (C.hr_pos i l))
      have : ∏ j : Fin d, hFun (C.s j) (C.r j l) (x j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      linarith
    exact (hFun_pos_iff (C.hs_pos i) (C.hr_pos i l)).mp hpos
  · intro hall
    exact Finset.prod_pos fun i _ => (hFun_pos_iff (C.hs_pos i) (C.hr_pos i l)).mpr (hall i)

/-- Once `A_l(x) > 0`, it remains positive for all larger `l' ≥ l`. -/
lemma avgFun_pos_of_le {d : ℕ} (C : BoxChain d) {l l' : ℝ} (hll' : l ≤ l')
    {x : Fin d → ℝ} (hpos : 0 < avgFun C l x) :
    0 < avgFun C l' x := by
  rw [avgFun_pos_iff] at hpos ⊢
  intro i
  exact (hpos i).trans_le (add_le_add_left (C.hr_mono i hll') _)

/-- `t(l) → +∞` as `l → +∞`, because at least one `r_i(l) → +∞`. -/
lemma tendsto_tSum_atTop {d : ℕ} (C : BoxChain d) :
    Tendsto (tSum C) atTop atTop := by
  obtain ⟨i₀, hi₀⟩ := C.hr_unbounded
  have hle : ∀ l, tCoord (C.s i₀) (C.r i₀ l) ≤ tSum C l := fun l => by
    unfold tSum
    exact Finset.single_le_sum (f := fun i => tCoord (C.s i) (C.r i l))
      (fun i _ => le_max_left 0 _) (Finset.mem_univ i₀)
  refine tendsto_atTop_mono hle ?_
  have hdiv : Tendsto (fun l => C.r i₀ l / C.s i₀) atTop atTop :=
    hi₀.atTop_div_const (C.hs_pos i₀)
  have hlog : Tendsto (fun l => Real.log (C.r i₀ l / C.s i₀)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv
  exact tendsto_atTop_mono (fun l => le_max_right 0 _) hlog

/-- For every `x` and `B`, there exists `l` with `A_l(x) < exp (-B)`. -/
lemma exists_negLogAvg_gt {d : ℕ} (C : BoxChain d) (x : Fin d → ℝ) (B : ℝ) :
    ∃ l₀ : ℝ, ∀ l ≥ l₀, ∀ (_ : 0 < avgFun C l x), B < negLogAvg C l x := by
  have ht := (tendsto_tSum_atTop C).eventually_gt_atTop B
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp ht
  refine ⟨l₀, fun l hl hpos => ?_⟩
  have h1 : avgFun C l x ≤ Real.exp (-tSum C l) := avgFun_le_exp_neg_tSum C l x
  have h2 : Real.log (avgFun C l x) ≤ -tSum C l := by
    calc Real.log (avgFun C l x)
        ≤ Real.log (Real.exp (-tSum C l)) := Real.log_le_log hpos h1
      _ = -tSum C l := Real.log_exp _
  unfold negLogAvg
  linarith [hl₀ l hl]

/-- Subset weight `π_J(l) = (∏_{i ∈ J} p_i(l)) * (∏_{i ∉ J} (1 - p_i(l)))`. -/
def piWeight {d : ℕ} (p : Fin d → ℝ) (J : Finset (Fin d)) : ℝ :=
  (∏ i ∈ J, p i) * (∏ i ∈ Jᶜ, (1 - p i))

lemma piWeight_nonneg {d : ℕ} {p : Fin d → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (J : Finset (Fin d)) : 0 ≤ piWeight p J :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hp0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp1 i))

/-- Sum of subset weights is 1. -/
lemma sum_piWeight_eq_one {d : ℕ} (p : Fin d → ℝ) :
    ∑ J : Finset (Fin d), piWeight p J = 1 := by
  have h := Fintype.prod_add (fun i : Fin d => p i) (fun i : Fin d => 1 - p i)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  exact h.symm

/-- Key exponential tail integration-by-parts identity from Section 3:
for continuous compactly supported `g` and `G z = ∫ u in 0..z, g u`,
`∫ v in Ioi 0, (G (z + v) - G z) * (2 * exp (-2v)) = (1/2) * ∫ v in Ioi 0, g (z + v) * (2 * exp (-2v))`. -/
lemma exp_two_ibp {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) (z : ℝ) :
    let G : ℝ → ℝ := fun w => ∫ u in (0 : ℝ)..w, g u
    ∫ v in Ioi (0 : ℝ), (G (z + v) - G z) * (2 * Real.exp (-2 * v)) =
      (1 / 2 : ℝ) * ∫ v in Ioi (0 : ℝ), g (z + v) * (2 * Real.exp (-2 * v)) := by
  intro G
  have hG_diff : ∀ v : ℝ, HasDerivAt (fun v => G (z + v) - G z) (g (z + v)) v := by
    intro v
    have h1 : HasDerivAt G (g (z + v)) (z + v) :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
    have h2 : HasDerivAt (fun v : ℝ => z + v) 1 v := (hasDerivAt_id v).const_add z
    have h3 : HasDerivAt (fun v => G (z + v)) (g (z + v) * 1) v := h1.comp v h2
    simpa [mul_one] using h3.sub_const (G z)
  -- For `w(v) = -exp(-2v)`, `w'(v) = 2 * exp(-2v)`.
  have h_ibp : ∀ R > (0 : ℝ),
      ∫ v in (0 : ℝ)..R, (G (z + v) - G z) * (2 * Real.exp (-2 * v)) =
        (G (z + R) - G z) * (-Real.exp (-2 * R)) +
          ∫ v in (0 : ℝ)..R, g (z + v) * Real.exp (-2 * v) := by
    intro R _
    have hu : ∀ v ∈ uIcc (0 : ℝ) R, HasDerivAt (fun v => G (z + v) - G z) (g (z + v)) v :=
      fun v _ => hG_diff v
    have hv : ∀ v ∈ uIcc (0 : ℝ) R, HasDerivAt (fun v => -Real.exp (-2 * v)) (2 * Real.exp (-2 * v)) v := by
      intro v _
      have h1 : HasDerivAt (fun v : ℝ => -2 * v) (-2) v := by
        simpa using (hasDerivAt_id v).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun v : ℝ => Real.exp (-2 * v)) (Real.exp (-2 * v) * (-2)) v := h1.exp
      convert h2.neg using 1; ring
    have hint_u : IntervalIntegrable (fun v => g (z + v)) volume 0 R :=
      (hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hint_v : IntervalIntegrable (fun v => 2 * Real.exp (-2 * v)) volume 0 R :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hint_u hint_v
    simp only [add_zero, sub_self, zero_mul, sub_zero, mul_neg, neg_neg, intervalIntegral.integral_neg] at hparts
    linarith
  -- Bounds on `g` and `G(z + R) - G(z)` from compact support of `g`
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_cs
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hG_bdd : ∀ R ≥ (0 : ℝ), |G (z + R) - G z| ≤ M * R := by
    intro R hR
    have heq : G (z + R) - G z = ∫ u in z..(z + R), g u := by
      dsimp [G]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 z)
        (hg_cont.intervalIntegrable (μ := volume) z (z + R))
      linarith
    rw [heq]
    calc |∫ u in z..(z + R), g u|
        ≤ ∫ u in z..(z + R), |g u| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _u in z..(z + R), M := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((hg_cont.abs).intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) ?_
          intro u _; exact hM u
      _ = M * R := by simp [intervalIntegral.integral_const, mul_comm]
  -- Boundary term `(G (z + R) - G z) * (-exp (-2R)) → 0` as `R → +∞`
  have hbdry : Tendsto (fun R : ℝ => (G (z + R) - G z) * (-Real.exp (-2 * R))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Tendsto (fun R : ℝ => R ^ 1 * Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h1' : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
        simpa [pow_one] using h1
      have h2 : Tendsto (fun R : ℝ => M * (R * Real.exp (-2 * R))) atTop (𝓝 0) := by
        have h3 : Tendsto (fun R : ℝ => (2 * R) * Real.exp (-(2 * R))) atTop (𝓝 0) :=
          h1'.comp (tendsto_id.const_mul_atTop (by norm_num))
        have h4 : Tendsto (fun R : ℝ => (M / 2) * ((2 * R) * Real.exp (-(2 * R)))) atTop (𝓝 0) := by
          simpa using h3.const_mul (M / 2)
        refine h4.congr fun R => by ring
      exact h2)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc |G (z + R) - G z| * Real.exp (-2 * R)
        ≤ (M * R) * Real.exp (-2 * R) :=
          mul_le_mul_of_nonneg_right (hG_bdd R hR) (Real.exp_pos _).le
      _ = M * (R * Real.exp (-2 * R)) := by ring
  -- Integrability of both sides on `Ioi 0`
  have hexp_int : IntegrableOn (fun v : ℝ => Real.exp (-2 * v)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) (0 : ℝ)
  have hrhs_int : IntegrableOn (fun v : ℝ => g (z + v) * Real.exp (-2 * v)) (Ioi 0) volume := by
    refine (hexp_int.const_mul M).mono' ?_ (ae_of_all _ fun v => ?_)
    · exact ((hg_cont.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  -- Bound `v * exp (-2 * v) ≤ exp (-v)` for all `v ≥ 0` (since `v ≤ exp v`).
  have hlhs_int : IntegrableOn (fun v : ℝ => (G (z + v) - G z) * (2 * Real.exp (-2 * v))) (Ioi 0) volume := by
    have hexp1 : IntegrableOn (fun v : ℝ => Real.exp (-1 * v)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
    refine (hexp1.const_mul (2 * M)).mono' ?_ ?_
    · have hG_cont : Continuous (fun v => G (z + v) - G z) := by
        refine (Continuous.sub ?_ continuous_const)
        exact intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0 |>.comp
          (continuous_const.add continuous_id)
      exact (hG_cont.mul (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := mem_Ioi.mp hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.exp (-2 * v))]
      have hv_exp : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
      calc |G (z + v) - G z| * (2 * Real.exp (-2 * v))
          ≤ (M * v) * (2 * Real.exp (-2 * v)) :=
            mul_le_mul_of_nonneg_right (hG_bdd v hv_pos.le) (by positivity)
        _ = 2 * M * (v * Real.exp (-2 * v)) := by ring
        _ ≤ 2 * M * (Real.exp v * Real.exp (-2 * v)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hv_exp (Real.exp_pos _).le
        _ = 2 * M * Real.exp (-1 * v) := by
            congr 1; rw [← Real.exp_add]; ring_nf
  have hlim_l : Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..R, (G (z + v) - G z) * (2 * Real.exp (-2 * v)))
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), (G (z + v) - G z) * (2 * Real.exp (-2 * v)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hlhs_int tendsto_id
  have hlim_r : Tendsto (fun R : ℝ => ∫ v in (0 : ℝ)..R, g (z + v) * Real.exp (-2 * v))
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), g (z + v) * Real.exp (-2 * v))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hrhs_int tendsto_id
  have hlim_r' : Tendsto (fun R : ℝ => (G (z + R) - G z) * (-Real.exp (-2 * R)) +
      ∫ v in (0 : ℝ)..R, g (z + v) * Real.exp (-2 * v))
      atTop (𝓝 (∫ v in Ioi (0 : ℝ), g (z + v) * Real.exp (-2 * v))) := by
    simpa using hbdry.add hlim_r
  have heq_Ioi : ∫ v in Ioi (0 : ℝ), (G (z + v) - G z) * (2 * Real.exp (-2 * v)) =
      ∫ v in Ioi (0 : ℝ), g (z + v) * Real.exp (-2 * v) := by
    refine tendsto_nhds_unique hlim_l ?_
    exact hlim_r'.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (h_ibp R hR).symm)
  rw [heq_Ioi, ← integral_const_mul]
  congr 1; ext v; ring

/-- The algebraic substitution identity inside the proof of Lemma 3.1:
`k * E[g(T)] + ∑ i, (σ_i a_i p_i) * (1/2) * E[g(Z_i + E_i)] = E[V_l * g(T)]`
where `p_i * E[g(Z_i + E_i)] = E[B_i * g(T)]`. -/
lemma occ_deriv_algebra {d : ℕ} (C : BoxChain d) (l : ℝ)
    (ET : ℝ) (EBg : Fin d → ℝ) (EgZ : Fin d → ℝ)
    (hindep : ∀ i, pFun (C.s i) (C.r i l) * EgZ i = EBg i) :
    kRate C l * ET + ∑ i : Fin d, (sigma C i l * C.a i l * pFun (C.s i) (C.r i l)) * ((1 / 2 : ℝ) * EgZ i) =
      kRate C l * ET + (1 / 2 : ℝ) * ∑ i : Fin d, sigma C i l * C.a i l * EBg i := by
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (sigma C i l * C.a i l * pFun (C.s i) (C.r i l)) * ((1 / 2 : ℝ) * EgZ i)
      = (1 / 2 : ℝ) * (sigma C i l * C.a i l * (pFun (C.s i) (C.r i l) * EgZ i)) := by ring
    _ = (1 / 2 : ℝ) * (sigma C i l * C.a i l * EBg i) := by rw [hindep i]

/-- Hypotheses packaging Lemma 3.1's occupation identity for the band test function
`g(u) = 1_{(L, L+h)}(u) * exp(u - L)` (proved in Section 3 via FTC on the locally AC
function `F(l) = E[G(T)]`, inner regularity, and Tonelli's theorem). -/
structure OccupationBandHyp {d : ℕ} (C : BoxChain d) where
  band_bound : ∀ L h : ℝ, 0 < h →
    ∫⁻ x : Fin d → ℝ,
      ∫⁻ l : ℝ,
        ENNReal.ofReal (if L < negLogAvg C l x ∧ negLogAvg C l x < L + h ∧ 0 < avgFun C l x
          then VFun C l x * Real.exp (negLogAvg C l x - L) * (avgFun C l x / boxVol C)
          else 0)
      ≤ ENNReal.ofReal (Real.exp h - 1)

/-- Band integral computation: `∫_L^{L+h} exp(u - L) du = exp(h) - 1`. -/
lemma integral_band_exp (L h : ℝ) :
    ∫ u in L..(L + h), Real.exp (u - L) = Real.exp h - 1 := by
  have h1 : ∫ u in L..(L + h), Real.exp (u - L) = ∫ u in (0 : ℝ)..h, Real.exp u := by
    have := intervalIntegral.integral_comp_sub_right (f := Real.exp) (a := L) (b := L + h) L
    simpa [add_sub_cancel_left] using this
  rw [h1, integral_exp, Real.exp_zero]

/-- On the band `T_l(x) = -log A_l(x) ∈ (L, L + h)` with `L = -log λ`,
`exp(T_l(x) - L) * A_l(x) = λ`. -/
lemma exp_negLogAvg_mul_avgFun {d : ℕ} (C : BoxChain d) (l : ℝ) (x : Fin d → ℝ)
    {L : ℝ} (hpos : 0 < avgFun C l x) :
    Real.exp (negLogAvg C l x - L) * avgFun C l x = Real.exp (-L) := by
  unfold negLogAvg
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hpos]
  field_simp [hpos.ne']

end

end R363
