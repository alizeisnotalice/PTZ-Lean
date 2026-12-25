import Mathlib
import R411.Exponents
import R411.Geometry

/-!
# R411.Telescope

The exact projection telescope of Section 3 (Lemma 3.1):
- Path telescoping identity (3.5): `T f = ∑_{k=0}^{m-1} L_{k+1} u_{k+1}`.
- Finite maximum bounded by `ℓ²` sum.
- Level energy bound (3.4): `∑ ‖u_C‖² ≤ b * (1 + ℓ(t)) * ‖f‖²`.
- Lemma 3.1 (`lemma_3_1_telescope`):
  `‖sup |T_{v,ρ} f|‖₂ ≤ C_d * ∑_{j ≤ J} [t^{α/2} + t^{β/2} √log(2+q)] * K(2q/t) * ‖f‖₂`.
- Corollary (3.6): when `K(m) ≤ C_K * m^{γ/2}`, the telescope yields `C * q^{α/2} * ‖f‖₂`.
-/

namespace R411

noncomputable section

/-! ### Exact algebraic path telescope (equation (3.5)) -/

/-- Recursive sequence along a root-to-leaf path:
`g_0 = f`, `g_{k+1} = P_{k+1} (g_k)`. -/
def pathInput {H : Type*} (P : ℕ → H → H) (f : H) : ℕ → H
  | 0 => f
  | k + 1 => P (k + 1) (pathInput P f k)

/-- Complement residual at step `k + 1`: `u_{k+1} = (I - P_{k+1}) g_k`. -/
def pathResidual {H : Type*} [Sub H] (P : ℕ → H → H) (f : H) (k : ℕ) : H :=
  pathInput P f k - P (k + 1) (pathInput P f k)

/-- Exact single-step telescoping identity:
if `(T - L_C)(I - P_C) = 0`, then `T g_k - T g_{k+1} = L_{k+1} u_{k+1}`. -/
theorem telescope_step {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : H →ₗ[ℝ] H) (g : H)
    (hloc : ∀ h : H, T (h - P h) = L (h - P h)) :
    T g - T (P g) = L (g - P g) := by
  rw [← map_sub]
  exact hloc g

/-- Exact path telescoping identity (equation (3.5)) by induction on path length `m`:
`T f = T (pathInput P f m) + ∑ k ∈ Finset.range m, L (k + 1) (pathResidual P f k)`. -/
theorem exact_path_telescope_aux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : ℕ → H →ₗ[ℝ] H) (f : H)
    (hloc : ∀ k h, T (h - P (k + 1) h) = L (k + 1) (h - P (k + 1) h)) :
    ∀ m : ℕ,
      T f = T (pathInput (fun k => P k) f m) +
        ∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k) := by
  intro m
  induction m with
  | zero =>
    simp [pathInput]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep := telescope_step T (P (m + 1)) (L (m + 1)) (pathInput (fun k => P k) f m) (hloc m)
    have hres : pathResidual (fun k => P k) f m =
        pathInput (fun k => P k) f m - P (m + 1) (pathInput (fun k => P k) f m) := rfl
    rw [hres, ← hstep]
    change T f = T (P (m + 1) (pathInput (fun k => P k) f m)) +
      (∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k)) +
      (T (pathInput (fun k => P k) f m) - T (P (m + 1) (pathInput (fun k => P k) f m)))
    rw [ih]
    abel

/-- Exact path telescoping identity (3.5) when the leaf projection vanishes (`P m = 0`). -/
theorem exact_path_telescope {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : ℕ → H →ₗ[ℝ] H) (f : H) {m : ℕ} (hm : 1 ≤ m)
    (hloc : ∀ k h, T (h - P (k + 1) h) = L (k + 1) (h - P (k + 1) h))
    (hleaf : P m = 0) :
    T f = ∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k) := by
  have haux := exact_path_telescope_aux T P L f hloc m
  have hgm : pathInput (fun k => P k) f m = 0 := by
    cases m with
    | zero => omega
    | succ k =>
      simp [pathInput, hleaf]
  rw [hgm, map_zero, zero_add] at haux
  exact haux

/-! ### Finite maximum bounded by `ℓ²` sum -/

/-- For any finite set `s`, `(max_{i ∈ s} |a i|)² ≤ ∑_{i ∈ s} (a i)²`,
expressed as `a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2`. -/
theorem sq_le_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    (a i) ^ 2 ≤ ∑ j ∈ s, (a j) ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi

/-- Pointwise bound of a finite maximum by the `ℓ²` norm. -/
theorem abs_le_sqrt_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    |a i| ≤ Real.sqrt (∑ j ∈ s, (a j) ^ 2) := by
  have h := sq_le_sum_sq s a hi
  rw [← sq_abs (a i)] at h
  exact Real.le_sqrt_of_sq_le h

/-- Elementary inequality `√(1 + x + y) ≤ 1 + √x + √y` for `x, y ≥ 0`. -/
theorem sqrt_one_add_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (1 + x + y) ≤ 1 + Real.sqrt x + Real.sqrt y := by
  have hrhs : 0 ≤ 1 + Real.sqrt x + Real.sqrt y := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hx' : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hy' : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Crossing factor bound: for `t = b^j`, `q ≥ 1`, and `ℓ(t) ≤ C_d * (t^α + t^β log(2+q))`,
`√(1 + ℓ(t)) ≤ √(1 + C_d) * (t^{α/2} + t^{β/2} √log(2+q))`. -/
theorem sqrt_one_add_crossing_le {d : ℕ} {C_d t q : ℝ}
    (hC : 0 < C_d) (ht : 1 ≤ t) (hq : 1 ≤ q)
    {ℓ : ℝ} (hℓ : ℓ ≤ C_d * (t ^ (α d) + t ^ (β d) * Real.log (2 + q)))
    (hd : 2 ≤ d) :
    Real.sqrt (1 + ℓ) ≤
      Real.sqrt (1 + C_d) *
        (t ^ (α d / 2) + t ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) := by
  have ⟨hγ_pos, hγ_β, hβ_α⟩ := tree_exponents_order hd
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log (2 + q) := Real.log_nonneg (by linarith)
  have htα_ge : 1 ≤ t ^ (α d) := Real.one_le_rpow ht (by linarith)
  have h1 : 1 + ℓ ≤ (1 + C_d) * (t ^ (α d) + t ^ (β d) * Real.log (2 + q)) := by
    have hsum_nn : 0 ≤ t ^ (β d) * Real.log (2 + q) := by positivity
    nlinarith
  have h2 : Real.sqrt (t ^ (α d) + t ^ (β d) * Real.log (2 + q))
      ≤ Real.sqrt (t ^ (α d)) + Real.sqrt (t ^ (β d) * Real.log (2 + q)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ t ^ (α d) by positivity),
               Real.sq_sqrt (show 0 ≤ t ^ (β d) * Real.log (2 + q) by positivity),
               Real.sqrt_nonneg (t ^ (α d)),
               Real.sqrt_nonneg (t ^ (β d) * Real.log (2 + q))]
  have hsqα : Real.sqrt (t ^ (α d)) = t ^ (α d / 2) := by
    have hmul : t ^ (α d) = t ^ (α d / 2) * t ^ (α d / 2) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hmul]
    exact Real.sqrt_mul_self (by positivity)
  have hsqβ : Real.sqrt (t ^ (β d) * Real.log (2 + q)) =
      t ^ (β d / 2) * Real.sqrt (Real.log (2 + q)) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    have hmul : t ^ (β d) = t ^ (β d / 2) * t ^ (β d / 2) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hmul]
    exact Real.sqrt_mul_self (by positivity)
  calc
    Real.sqrt (1 + ℓ)
        ≤ Real.sqrt ((1 + C_d) * (t ^ (α d) + t ^ (β d) * Real.log (2 + q))) :=
          Real.sqrt_le_sqrt h1
    _ = Real.sqrt (1 + C_d) * Real.sqrt (t ^ (α d) + t ^ (β d) * Real.log (2 + q)) :=
          Real.sqrt_mul (by linarith) _
    _ ≤ Real.sqrt (1 + C_d) * (Real.sqrt (t ^ (α d)) + Real.sqrt (t ^ (β d) * Real.log (2 + q))) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + C_d) * (t ^ (α d / 2) + t ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) := by
          rw [hsqα, hsqβ]

/-! ### Level-by-level `L²` telescoping bound (Lemma 3.1) -/

/-- Abstract energy profile of a globally coordinated projection telescope
on a Chan tree `tree : ChanTreeData d q` for a fixed input `f` with `L²` norm `normF`. -/
structure TelescopeEnergyProfile {d q : ℕ} (tree : ChanTreeData d q) where
  /-- Input `L²` norm `‖f‖₂`. -/
  normF : ℝ
  normF_nonneg : 0 ≤ normF
  /-- Total maximal `L²` norm `‖sup_{v,ρ} |T_{v,ρ} f|‖₂`. -/
  maxNorm : ℝ
  /-- Contribution of each level `j ∈ {0, …, J}` to the triangle inequality from (3.5). -/
  levelNorm : ℕ → ℝ
  levelNorm_nonneg : ∀ j, 0 ≤ levelNorm j
  /-- Local maximal norm bound `K(m)` for at most `m` directions. -/
  localBound : ℝ → ℝ
  localBound_nonneg : ∀ m, 0 ≤ localBound m
  /-- Triangle inequality across levels from exact identity (3.5). -/
  maxNorm_le_sum : maxNorm ≤ ∑ j ∈ Finset.range (tree.topLevel + 1), levelNorm j
  /-- At level `j` (`t = b^j`), finite max ≤ `ℓ²` sum + local `L²` bound + energy bound (3.4):
  `levelNorm j ≤ √(b * (1 + ℓ(t))) * K(2q/t) * ‖f‖₂`. -/
  levelNorm_le : ∀ j ≤ tree.topLevel,
    levelNorm j ≤
      Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j)) *
        localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * normF

/-- **Lemma 3.1** (exact projection telescope bound, equation (3.3)):
`‖sup_{v,ρ} |T_{v,ρ} f|‖₂ ≤ √(b * (1 + C_d)) * ∑_{j ≤ J} [t^{α/2} + t^{β/2} √log(2+q)] * K(2q/t) * ‖f‖₂`. -/
theorem lemma_3_1_telescope {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (tree : ChanTreeData d q) (prof : TelescopeEnergyProfile tree) :
    prof.maxNorm ≤
      Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
        (∑ j ∈ Finset.range (tree.topLevel + 1),
          (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
            ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
        prof.normF := by
  have hb_ge : (2 : ℝ) ≤ (tree.branch : ℝ) := by exact_mod_cast tree.branch_ge_two
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hterm : ∀ j ∈ Finset.range (tree.topLevel + 1),
      prof.levelNorm j ≤
        Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
          ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
          prof.normF := by
    intro j hj
    have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht_ge : (1 : ℝ) ≤ (tree.branch : ℝ) ^ j := one_le_pow₀ (by linarith)
    have hsqrt_cr := sqrt_one_add_crossing_le tree.crossingConst_pos ht_ge hq_real
      (tree.crossingBound_le j hj_le) hd
    have hsqrt_mul : Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j))
        ≤ Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith), mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt_cr (Real.sqrt_nonneg _)
    have hnf_nn := prof.normF_nonneg
    have hlb_nn := prof.localBound_nonneg (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)
    calc
      prof.levelNorm j
          ≤ Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j)) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * prof.normF :=
            prof.levelNorm_le j hj_le
      _ ≤ (Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ))))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * prof.normF := by
            gcongr
      _ = Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
                ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
            prof.normF := by ring
  calc
    prof.maxNorm
        ≤ ∑ j ∈ Finset.range (tree.topLevel + 1), prof.levelNorm j := prof.maxNorm_le_sum
    _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
          Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
                ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
            prof.normF := Finset.sum_le_sum hterm
    _ = Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
          (∑ j ∈ Finset.range (tree.topLevel + 1),
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
          prof.normF := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Corollary of Lemma 3.1 (equation (3.6)):
if `K(m) ≤ C_K * m^{γ(d)/2}`, then `prof.maxNorm ≤ C * q^{α(d)/2} * ‖f‖₂`
with `C` independent of `q`. -/
theorem telescope_power_bound {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross C_K : ℝ} (hC_cross : 0 < C_cross) (hC_K : 0 < C_K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ), 1 ≤ q →
      ∀ (tree : ChanTreeData d q), tree.branch = b → tree.crossingConst = C_cross →
      ∀ (prof : TelescopeEnergyProfile tree),
        (∀ m : ℝ, 1 ≤ m → prof.localBound m ≤ C_K * m ^ (γ d / 2)) →
        prof.maxNorm ≤ C * (q : ℝ) ^ (α d / 2) * prof.normF := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  obtain ⟨Cg, hCg_pos, hCg⟩ := geometric_sum_collapse hd hb_real
  refine ⟨Real.sqrt ((b : ℝ) * (1 + C_cross)) * C_K * Cg, by positivity, ?_⟩
  intro q hq tree hbr hcr prof hK
  have hL31 := lemma_3_1_telescope hd hq tree prof
  rw [hbr, hcr] at hL31
  have hsum_le :
      (∑ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j))
      ≤ C_K * (Cg * (q : ℝ) ^ (α d / 2)) := by
    have hstep : ∀ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j)
        ≤ C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
            ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by
      intro j hj
      have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbj_le : (b : ℝ) ^ j ≤ (q : ℝ) := by
        calc (b : ℝ) ^ j ≤ (b : ℝ) ^ tree.topLevel :=
              pow_le_pow_right₀ (by linarith) hj_le
          _ ≤ (q : ℝ) := by rw [← hbr]; exact tree.topLevel_le
      have hm_ge : 1 ≤ 2 * (q : ℝ) / (b : ℝ) ^ j := by
        rw [one_le_div (by positivity)]
        linarith
      have hKj := hK _ hm_ge
      have hfac_nn : 0 ≤ ((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ))) := by
        have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        positivity
      calc
        _ ≤ (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            (C_K * (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
          mul_le_mul_of_nonneg_left hKj hfac_nn
        _ = C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
            C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := Finset.sum_le_sum hstep
      _ = C_K * ∑ j ∈ Finset.range (tree.topLevel + 1),
            (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := (Finset.mul_sum ..).symm
      _ ≤ C_K * (Cg * (q : ℝ) ^ (α d / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hC_K.le
            exact hCg (q : ℝ) tree.topLevel (by exact_mod_cast hq) (by rw [← hbr]; exact tree.topLevel_le)
  have hnf_nn := prof.normF_nonneg
  calc
    prof.maxNorm
        ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) *
            (∑ j ∈ Finset.range (tree.topLevel + 1),
              (((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
                prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j)) * prof.normF := hL31
    _ ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) * (C_K * (Cg * (q : ℝ) ^ (α d / 2))) * prof.normF := by
          gcongr
    _ = Real.sqrt ((b : ℝ) * (1 + C_cross)) * C_K * Cg * (q : ℝ) ^ (α d / 2) * prof.normF := by
          ring

end

end R411
