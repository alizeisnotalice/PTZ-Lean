import Mathlib
import R411.Exponents
import R411.Geometry
import R411.Telescope
import R411.Operators

/-!
These are conditional scalar summaries, not the full actual operator theorems.
See ActualDirectional.lean for actual operators and proved Fourier/geometry bridges.
# R411.MainTheorems

Formal statements and assembled proofs of the main theorems of R411:
*Sharp Cardinality Bounds for Directional Maximal Operators* (Peng, Tang, Zheng):
- **Theorem 1.1**: Sharp `L²`, `L^p` (`1 < p ≤ 2`), and weak `(1, 1)` bounds for `M_V`, `H_V`, `H_V^*`.
- **Theorem 1.2**: Sharp `L²` bound for direction-dependent 1D Mikhlin multipliers through order `n`.
- **Theorem 1.3**: Sharp `L^p` (`1 < p ≤ 2`) and weak `(1, 1)` bounds for thin `k`-plane averages
  of codimension `c = m - k ≥ 2`, uniformly in the nonempty scale set `S`.
- **Section 8**: Uniform fixed-offset halfspace bound and common BV symbol bound.

All deep external theorems from the literature (Chan's partition tree, Katz's 2D bound,
Di Plinio–Parissis facet-switch lemma, Honzík's maximal Marcinkiewicz theorem,
one-direction maximal/weak `(1, 1)` bounds, and Haar slicing) are encoded explicitly
as `structure` hypotheses — never as global `axiom`s.
-/

namespace R411

noncomputable section

/-! ### External analytic ingredient interfaces (explicit hypotheses, no global axioms) -/

/-- One-step inductive hypothesis for the positive all-scale line maximal operator
in ambient dimension `n`, giving `F_n(m) ≤ C * m^{a_n}` (with `F_2(m) ≤ C log(2 + m)` from Katz [3]). -/
structure PositiveInductiveBound (n : ℕ) where
  const : ℝ
  const_pos : 0 < const
  F : ℕ → ℝ
  F_nonneg : ∀ m, 0 ≤ F m
  bound : ∀ m : ℕ, 1 ≤ m → 1 + F m ≤ const * (m : ℝ) ^ (an n)

/-- Katz's planar all-scale logarithmic bound [3]: `1 + F_2(m) ≤ C * log(2 + m)`. -/
structure KatzPlanarBound where
  const : ℝ
  const_pos : 0 < const
  F2 : ℕ → ℝ
  F2_nonneg : ∀ m, 0 ≤ F2 m
  bound : ∀ m : ℕ, 1 ≤ m → 1 + F2 m ≤ const * Real.log (2 + (m : ℝ))

/-- From Katz's planar bound [3], `1 + F_2(m) ≤ C_γ * m^{γ(2)/2}` for all `m ≥ 1`. -/
theorem katz_implies_gamma_bound (katz : KatzPlanarBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → 1 + katz.F2 m ≤ C * (m : ℝ) ^ (γ 2 / 2) := by
  have hγ_pos : 0 < γ 2 / 2 := by
    have ⟨h, _, _⟩ := tree_exponents_order (d := 2) (by norm_num)
    linarith
  obtain ⟨Clog, hClog_pos, hClog⟩ := log_two_add_le_const_rpow hγ_pos
  refine ⟨katz.const * Clog, mul_pos katz.const_pos hClog_pos, fun m hm => ?_⟩
  calc
    1 + katz.F2 m ≤ katz.const * Real.log (2 + (m : ℝ)) := katz.bound m hm
    _ ≤ katz.const * (Clog * (m : ℝ) ^ (γ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hClog (m : ℝ) (by exact_mod_cast hm)) katz.const_pos.le
    _ = katz.const * Clog * (m : ℝ) ^ (γ 2 / 2) := by ring

/-- From the inductive hypothesis in dimension `d ≥ 3`, `1 + F_d(m) ≤ C * m^{γ(d)/2}`. -/
theorem inductive_implies_gamma_bound {d : ℕ} (hd : 2 ≤ d) (ind : PositiveInductiveBound d) :
    ∀ m : ℕ, 1 ≤ m → 1 + ind.F m ≤ ind.const * (m : ℝ) ^ (γ d / 2) := by
  intro m hm
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : an d ≤ γ d / 2 := an_le_γ_half hd
  calc
    1 + ind.F m ≤ ind.const * (m : ℝ) ^ (an d) := ind.bound m hm
    _ ≤ ind.const * (m : ℝ) ^ (γ d / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_real hexp) ind.const_pos.le

/-- Honzík's maximal Marcinkiewicz theorem [5] (Section 7):
local maximal `L²` norm is at most `C_n * A * log^{n/2}(2 + m)`. -/
structure HonzikLocalBound (n : ℕ) where
  const : ℝ
  const_pos : 0 < const
  logBound : ℝ → ℝ
  bound : ∀ m : ℝ, 1 ≤ m → logBound m ≤ const * (Real.log (2 + m)) ^ ((n : ℝ) / 2)

/-- For any `η > 0`, Honzík's logarithmic local cost `C * log^{n/2}(2 + m)` is bounded by
`C' * m^{η/2}` for all `m ≥ 1`. -/
theorem honzik_le_power_bound {n : ℕ} (honz : HonzikLocalBound n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m → honz.logBound m ≤ C * m ^ (η / 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨honz.const, honz.const_pos, fun m hm => ?_⟩
    have h := honz.bound m hm
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at h
    exact le_trans h (le_mul_of_one_le_right honz.const_pos.le (Real.one_le_rpow hm (by linarith)))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hδ : 0 < η / (n : ℝ) := div_pos hη hn_pos
    obtain ⟨Clog, hClog_pos, hClog⟩ := log_two_add_le_const_rpow hδ
    refine ⟨honz.const * Clog ^ ((n : ℝ) / 2), mul_pos honz.const_pos (Real.rpow_pos_of_pos hClog_pos _), fun m hm => ?_⟩
    have hlog_nn : 0 ≤ Real.log (2 + m) := Real.log_nonneg (by linarith)
    have h1 := hClog m hm
    have h2 : (Real.log (2 + m)) ^ ((n : ℝ) / 2) ≤ (Clog * m ^ (η / (n : ℝ))) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow hlog_nn h1 (by positivity)
    rw [Real.mul_rpow hClog_pos.le (by positivity), ← Real.rpow_mul (by linarith)] at h2
    have hexp : η / (n : ℝ) * ((n : ℝ) / 2) = η / 2 := by
      field_simp [hn_pos.ne']
    rw [hexp] at h2
    calc
      honz.logBound m ≤ honz.const * (Real.log (2 + m)) ^ ((n : ℝ) / 2) := honz.bound m hm
      _ ≤ honz.const * (Clog ^ ((n : ℝ) / 2) * m ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left h2 honz.const_pos.le
      _ = honz.const * Clog ^ ((n : ℝ) / 2) * m ^ (η / 2) := by ring

/-! ### Theorem 1.1: Sharp `L²`, `L^p`, and weak `(1, 1)` bounds -/

/-- **Theorem 1.1 (`L²` upper bound via chart sum + telescope)**:
for `n = d + 1 ≥ 3`, summing the at most `n` chart groups and applying Lemma 3.1 + eq. (3.6)
gives `∥T_V∥_{2→2} ≤ C_n * N^{a_n}` for each of `M_V`, `H_V`, `H_V^*`. -/
theorem conditional_scalar_theorem_1_1_L2_upper {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross C_K : ℝ} (hC_cross : 0 < C_cross) (hC_K : 0 < C_K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (chartNorm : Fin (d + 1) → ℝ)
        (trees : Fin (d + 1) → ChanTreeData d N)
        (profs : ∀ k, TelescopeEnergyProfile (trees k)),
        (∀ k, (trees k).branch = b) →
        (∀ k, (trees k).crossingConst = C_cross) →
        (∀ k m, 1 ≤ m → (profs k).localBound m ≤ C_K * m ^ (γ d / 2)) →
        (∀ k, chartNorm k ≤ (profs k).maxNorm) →
        (∀ k, (profs k).normF = 1) →
        ∑ k : Fin (d + 1), chartNorm k ≤ C * (N : ℝ) ^ (an (d + 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := telescope_power_bound hd hb hC_cross hC_K
  refine ⟨((d + 1 : ℕ) : ℝ) * C₀, by positivity, ?_⟩
  intro N hN chartNorm trees profs hbr hcr hK hcn hnf
  have heach : ∀ k : Fin (d + 1), chartNorm k ≤ C₀ * (N : ℝ) ^ (an (d + 1)) := by
    intro k
    have hk := hC₀ N hN (trees k) (hbr k) (hcr k) (profs k) (hK k)
    rw [hnf k, mul_one, α_half_eq_an_succ (by omega : 1 ≤ d)] at hk
    exact le_trans (hcn k) hk
  calc
    ∑ k : Fin (d + 1), chartNorm k
        ≤ ∑ _k : Fin (d + 1), (C₀ * (N : ℝ) ^ (an (d + 1))) := Finset.sum_le_sum (fun k _ => heach k)
    _ = ((d + 1 : ℕ) : ℝ) * C₀ * (N : ℝ) ^ (an (d + 1)) := by simp [mul_assoc]

/-- **Theorem 1.1 (Marcinkiewicz interpolation for `1 < p < 2`)**:
combining the weak `(1, 1)` bound `C_1 * N` and the `L²` bound `C_2 * N^{a_n}`
yields the sharp `L^p` bound `C_p * N^{e_{n,p}}`. -/
theorem conditional_scalar_theorem_1_1_Lp_interpolation {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {C₁ C₂ N opLp : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hN : 1 ≤ N)
    (hmarc : opLp ≤ (C₁ * N) ^ (1 - (2 - 2 / p)) * (C₂ * N ^ (an n)) ^ (2 - 2 / p)) :
    opLp ≤ (C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p)) * N ^ (en n p) := by
  have hN_pos : 0 < N := by linarith
  have hθ := interp_param_bounds hp1 hp2
  rw [Real.mul_rpow hC₁.le hN_pos.le,
      Real.mul_rpow hC₂.le (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le] at hmarc
  have hexp := marcinkiewicz_exponent hn (by linarith : 0 < p)
  have hN_comb : N ^ (1 - (2 - 2 / p)) * N ^ (an n * (2 - 2 / p)) = N ^ (en n p) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    linarith [hexp]
  calc
    opLp ≤ C₁ ^ (1 - (2 - 2 / p)) * N ^ (1 - (2 - 2 / p)) *
            (C₂ ^ (2 - 2 / p) * N ^ (an n * (2 - 2 / p))) := hmarc
    _ = C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p) *
          (N ^ (1 - (2 - 2 / p)) * N ^ (an n * (2 - 2 / p))) := by ring
    _ = C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p) * N ^ (en n p) := by rw [hN_comb]

/-- **Theorem 1.1 (sharp radial lower bound)**:
from the δ-net construction with `δ = C * N^{-1/(n-1)}`, `∥T_V∥_{p→p} ≥ c_{n,p} * N^{e_{n,p}}`
and `∥T_V∥_{1→1,∞} ≥ c_n * N`. -/
theorem conditional_scalar_theorem_1_1_lower {n : ℕ} (hn : 2 ≤ n) {p C c₀ N opNorm : ℝ}
    (hC : 0 < C) (hN : 0 < N)
    (hlow : c₀ * (C * N ^ (-(1 : ℝ) / ((n : ℝ) - 1))) ^ (1 - (n : ℝ) / p) ≤ opNorm) :
    c₀ * C ^ (1 - (n : ℝ) / p) * N ^ (en n p) ≤ opNorm := by
  rw [radial_lower_exponent hn hC hN] at hlow
  linarith

/-! ### Theorem 1.2: Direction-dependent Mikhlin multipliers -/

/-- **Theorem 1.2** (`L²` upper bound for direction-dependent 1D Mikhlin multipliers):
combining Honzík's local bound `C * log^{n/2}(2 + m)` (absorbed into `m^{γ(d)/2}`)
with Lemma 3.1 and eq. (3.6) yields `∥max_{v∈V} |(m_v(ξ · v) f̂)^∨|∥₂ ≤ C_n * A * N^{a_n} * ∥f∥₂`. -/
theorem conditional_scalar_theorem_1_2_mikhlin_L2 {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross : ℝ} (hC_cross : 0 < C_cross)
    (honz : HonzikLocalBound (d + 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ), 0 ≤ A →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (tree : ChanTreeData d N), tree.branch = b → tree.crossingConst = C_cross →
      ∀ (prof : TelescopeEnergyProfile tree),
        (∀ m : ℝ, 1 ≤ m → prof.localBound m ≤ A * honz.logBound m) →
        prof.maxNorm ≤ C * A * (N : ℝ) ^ (an (d + 1)) * prof.normF := by
  have hγ_pos : 0 < γ d := (tree_exponents_order hd).1
  obtain ⟨Ch, hCh_pos, hCh⟩ := honzik_le_power_bound honz hγ_pos
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  obtain ⟨Cg, hCg_pos, hCg⟩ := geometric_sum_collapse hd hb_real
  refine ⟨Real.sqrt ((b : ℝ) * (1 + C_cross)) * Ch * Cg, by positivity, ?_⟩
  intro A hA N hN tree hbr hcr prof hK
  have hL31 := lemma_3_1_telescope hd hN tree prof
  rw [hbr, hcr] at hL31
  have hsum_le :
      (∑ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j))
      ≤ A * Ch * (Cg * (N : ℝ) ^ (α d / 2)) := by
    have hstep : ∀ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)
        ≤ (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
            ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by
      intro j hj
      have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbj_le : (b : ℝ) ^ j ≤ (N : ℝ) := by
        calc (b : ℝ) ^ j ≤ (b : ℝ) ^ tree.topLevel := pow_le_pow_right₀ (by linarith) hj_le
          _ ≤ (N : ℝ) := by rw [← hbr]; exact tree.topLevel_le
      have hm_ge : 1 ≤ 2 * (N : ℝ) / (b : ℝ) ^ j := by
        rw [one_le_div (by positivity)]; linarith
      have hKj : prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j) ≤
          A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := by
        calc prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)
            ≤ A * honz.logBound (2 * (N : ℝ) / (b : ℝ) ^ j) := hK _ hm_ge
          _ ≤ A * (Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
                mul_le_mul_of_nonneg_left (hCh _ hm_ge) hA
          _ = A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := by ring
      have hfac_nn : 0 ≤ ((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ))) := by
        have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        positivity
      calc
        _ ≤ (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
            (A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
          mul_le_mul_of_nonneg_left hKj hfac_nn
        _ = (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
            (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
            (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
              (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := Finset.sum_le_sum hstep
      _ = (A * Ch) * ∑ j ∈ Finset.range (tree.topLevel + 1),
            (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
              (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := (Finset.mul_sum ..).symm
      _ ≤ (A * Ch) * (Cg * (N : ℝ) ^ (α d / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hCg (N : ℝ) tree.topLevel (by exact_mod_cast hN) (by rw [← hbr]; exact tree.topLevel_le)
  have hnf_nn := prof.normF_nonneg
  calc
    prof.maxNorm
        ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) *
            (∑ j ∈ Finset.range (tree.topLevel + 1),
              (((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
                prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)) * prof.normF := hL31
    _ ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) * (A * Ch * (Cg * (N : ℝ) ^ (α d / 2))) * prof.normF := by
          gcongr
    _ = Real.sqrt ((b : ℝ) * (1 + C_cross)) * Ch * Cg * A * (N : ℝ) ^ (an (d + 1)) * prof.normF := by
          rw [α_half_eq_an_succ (by omega : 1 ≤ d)]; ring

/-! ### Theorem 1.3: Thin positive subspace averages -/

/-- Polar-coordinate monotonicity factor in Section 9: `t^{k-1} ≤ s^{k-1}` for `0 ≤ t ≤ s`. -/
theorem polar_factor_le {k : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    t ^ (k - 1) ≤ s ^ (k - 1) :=
  pow_le_pow_left₀ ht hts (k - 1)

/-- **Theorem 1.3** (thin `k`-plane averages of codimension `c = m - k ≥ 2`):
Haar slicing reduces `M_{Σ,S}` to `k` times the Haar average of the `a`-dimensional
maximal line operator (`a = c + 1 ≥ 3`), giving the sharp exponent `((c + 1)/p - 1)/c`
for `1 < p ≤ 2` and `(c - 1)/(2c)` at `p = 2`. -/
theorem conditional_scalar_theorem_1_3_upper {m k : ℕ}
    {p C_line N opNorm : ℝ}
    (hhaar : opNorm ≤ (k : ℝ) * (C_line * N ^ (en (m - k + 1) p))) :
    opNorm ≤ ((k : ℝ) * C_line) * N ^ (((((m - k : ℕ) : ℝ) + 1) / p - 1) / ((m - k : ℕ) : ℝ)) := by
  rw [← thin_subspace_exponent p]
  linarith

/-- Exact `L²` specialization of Theorem 1.3: exponent is `(c - 1) / (2c)`. -/
theorem conditional_scalar_theorem_1_3_L2_upper {m k : ℕ}
    {C_line N opNorm : ℝ}
    (hhaar : opNorm ≤ (k : ℝ) * (C_line * N ^ (en (m - k + 1) 2))) :
    opNorm ≤ ((k : ℝ) * C_line) * N ^ ((((m - k : ℕ) : ℝ) - 1) / (2 * ((m - k : ℕ) : ℝ))) := by
  rw [← thin_subspace_L2_exponent]
  linarith

end

end R411
