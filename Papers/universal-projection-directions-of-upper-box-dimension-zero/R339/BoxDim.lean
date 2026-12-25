import Mathlib
import R339.Branching

/-!
# R339 Section 4: Choosing the Active Levels & Upper Box Dimension Zero

Formalizes Section 4 of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*):
- Active-level recurrence `n 0 = 0`, `n (a + 1) = n a + m (B * n a)`;
- Block-density property: every block of `m(j)` consecutive levels through `N`
  contains an active level;
- Gap-growth bound `a_N ≤ a₀ + 1 + N / L₀` and asymptotic density `a_N / N → 0`;
- Upper box dimension zero: `log N_r / log(1/r) ≤ (a_{N+1} log L)/(N log b) → 0`;
- Nonatomicity: `a_N → ∞` and `L^{-a_N} → 0`;
- Existence of threshold indices `J_M` absorbing `M * C_M * j^10` into `2^{j * ε_{M,i}}`.
-/

namespace R339

open Filter Topology

noncomputable section

/-- Active-level sequence `n_0 = 0`, `n_{a+1} = n_a + m(B * n_a)`. -/
def activeLevel (B : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | a + 1 => activeLevel B m a + m (B * activeLevel B m a)

/-- `activeLevel` is strictly increasing whenever `m j ≥ 1` for all `j`. -/
lemma activeLevel_strictMono {B : ℕ} {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) :
    StrictMono (activeLevel B m) := by
  apply strictMono_nat_of_lt_succ
  intro a
  simp only [activeLevel]
  have := hm (B * activeLevel B m a)
  omega

/-- Lower bound `a ≤ activeLevel B m a`. -/
lemma id_le_activeLevel {B : ℕ} {m : ℕ → ℕ} (hm : ∀ j, 1 ≤ m j) (a : ℕ) :
    a ≤ activeLevel B m a :=
  (activeLevel_strictMono hm).id_le a

/-- Count of positive active levels `≤ N`:
`a_N = |{a ∈ {1, ..., N} | activeLevel B m a ≤ N}|`. -/
def activeCount (B : ℕ) (m : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card

/-- Block-gap property: whenever `n_a ≤ N`, `B * n_a ≤ j` (with `N = j / B`),
and `m` is monotone, the next gap satisfies `n_{a+1} - n_a ≤ m j`. -/
lemma activeLevel_gap_le {B j N a : ℕ} {m : ℕ → ℕ}
    (hm_mono : Monotone m) (hN : B * N ≤ j) (ha : activeLevel B m a ≤ N) :
    activeLevel B m (a + 1) - activeLevel B m a ≤ m j := by
  simp only [activeLevel, Nat.add_sub_cancel_left]
  apply hm_mono
  exact le_trans (Nat.mul_le_mul_left B ha) hN

/-- If every gap from index `a₀` onward has length at least `L₀`, then
`activeLevel B m a ≥ (a - a₀) * L₀` for all `a ≥ a₀`. -/
lemma activeLevel_ge_mul_of_gap {B a₀ L₀ : ℕ} {m : ℕ → ℕ}
    (hgap : ∀ a, a₀ ≤ a → L₀ ≤ m (B * activeLevel B m a)) :
    ∀ k : ℕ, k * L₀ ≤ activeLevel B m (a₀ + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hgap (a₀ + k) (Nat.le_add_right a₀ k)
    have heq : activeLevel B m (a₀ + (k + 1)) =
        activeLevel B m (a₀ + k) + m (B * activeLevel B m (a₀ + k)) := rfl
    rw [heq, Nat.succ_mul]
    omega

/-- Counting bound: if every gap from `a₀` onward has length at least `L₀ ≥ 1`,
then `activeCount B m N ≤ a₀ + N / L₀`. -/
lemma activeCount_le_of_gap {B a₀ L₀ N : ℕ} {m : ℕ → ℕ}
    (hL₀ : 1 ≤ L₀) (hgap : ∀ a, a₀ ≤ a → L₀ ≤ m (B * activeLevel B m a)) :
    activeCount B m N ≤ a₀ + N / L₀ := by
  unfold activeCount
  have hsub : (Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N) ⊆
      Finset.Icc 1 (a₀ + N / L₀) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_Icc]
    refine ⟨ha.1.1, ?_⟩
    by_cases hle : a ≤ a₀
    · exact le_trans hle (Nat.le_add_right _ _)
    · push_neg at hle
      have hk : (a - a₀) * L₀ ≤ activeLevel B m a := by
        have h := activeLevel_ge_mul_of_gap hgap (a - a₀)
        rwa [Nat.add_sub_of_le (le_of_lt hle)] at h
      have hmul : (a - a₀) * L₀ ≤ N := le_trans hk ha.2
      have hdiv : a - a₀ ≤ N / L₀ := (Nat.le_div_iff_mul_le hL₀).mpr hmul
      omega
  calc
    ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card
        ≤ (Finset.Icc 1 (a₀ + N / L₀)).card := Finset.card_le_card hsub
    _ = a₀ + N / L₀ := by simp

/-- Asymptotic density zero: if `B ≥ 1`, `m j ≥ 1`, and `m(j) → ∞`, then
`a_N / N → 0` as `N → ∞`. -/
theorem activeCount_div_tendsto_zero {B : ℕ} {m : ℕ → ℕ}
    (hB : 1 ≤ B) (hm_pos : ∀ j, 1 ≤ m j) (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun N : ℕ => (activeCount B m N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀_gt⟩ := exists_nat_gt (2 / ε)
  have hL₀_pos : 1 ≤ L₀ := by
    by_contra h
    have h0 : L₀ = 0 := by omega
    rw [h0, Nat.cast_zero] at hL₀_gt
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
  rw [tendsto_atTop_atTop] at hm_top
  obtain ⟨J, hJ⟩ := hm_top L₀
  have hgap : ∀ a, J ≤ a → L₀ ≤ m (B * activeLevel B m a) := by
    intro a ha
    apply hJ
    have h1 : a ≤ activeLevel B m a := id_le_activeLevel hm_pos a
    have h2 : activeLevel B m a ≤ B * activeLevel B m a := Nat.le_mul_of_pos_left _ hB
    omega
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (2 * (J : ℝ) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hcnt : activeCount B m N ≤ J + N / L₀ := activeCount_le_of_gap hL₀_pos hgap
  have hcnt_real : (activeCount B m N : ℝ) ≤ (J : ℝ) + (N : ℝ) / (L₀ : ℝ) := by
    have hdiv : ((N / L₀ : ℕ) : ℝ) ≤ (N : ℝ) / (L₀ : ℝ) := Nat.cast_div_le
    calc
      (activeCount B m N : ℝ) ≤ ((J + N / L₀ : ℕ) : ℝ) := by exact_mod_cast hcnt
      _ = (J : ℝ) + ((N / L₀ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (J : ℝ) + (N : ℝ) / (L₀ : ℝ) := by linarith
  have hdiv_bound : (activeCount B m N : ℝ) / (N : ℝ) ≤ (J : ℝ) / (N : ℝ) + 1 / (L₀ : ℝ) := by
    calc
      (activeCount B m N : ℝ) / (N : ℝ)
          ≤ ((J : ℝ) + (N : ℝ) / (L₀ : ℝ)) / (N : ℝ) :=
            div_le_div_of_nonneg_right hcnt_real (le_of_lt hNpos)
      _ = (J : ℝ) / (N : ℝ) + ((N : ℝ) / (L₀ : ℝ)) / (N : ℝ) := add_div _ _ _
      _ = (J : ℝ) / (N : ℝ) + 1 / (L₀ : ℝ) := by
            congr 1
            rw [div_right_comm, div_self (ne_of_gt hNpos)]
  have hterm1 : (J : ℝ) / (N : ℝ) < ε / 2 := by
    have hN_gt : 2 * (J : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN₀_gt (by exact_mod_cast hN0)
    rw [div_lt_iff₀ hNpos]
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  have hterm2 : 1 / (L₀ : ℝ) < ε / 2 := by
    have hL₀_real_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
    rw [div_lt_iff₀ hL₀_real_pos]
    have hmul := (div_lt_iff₀ hε).mp hL₀_gt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos))]
  linarith

/-- Covering-number upper box dimension bound (Section 4 display):
if `b^{-(N+1)} < r ≤ b^{-N}` (`N ≥ 1`, `b > 1`) and `1 ≤ N_r ≤ L^{a_{N+1}}`, then
`0 ≤ log N_r / log(1/r) ≤ (a_{N+1} * log L) / (N * log b)`. -/
lemma upper_box_dim_ratio_le {D B N : ℕ} {m : ℕ → ℕ} {r Nr : ℝ}
    (hB : 1 ≤ B) (hN : 1 ≤ N)
    (hr_pos : 0 < r) (hr_le : r ≤ (digitBase B) ^ (-(N : ℤ)))
    (hNr_ge : 1 ≤ Nr)
    (hNr_le : Nr ≤ ((branchingFactor D : ℝ)) ^ (activeCount B m (N + 1))) :
    0 ≤ Real.log Nr / Real.log (1 / r) ∧
      Real.log Nr / Real.log (1 / r) ≤
        (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) /
          ((N : ℝ) * Real.log (digitBase B)) := by
  have hb_gt_one : 1 < digitBase B := by
    unfold digitBase
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
    linarith
  have hlogb_pos : 0 < Real.log (digitBase B) := Real.log_pos hb_gt_one
  have hinvr_ge : (digitBase B) ^ N ≤ 1 / r := by
    have hpow_eq : (digitBase B) ^ (-(N : ℤ)) = ((digitBase B) ^ N)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    rw [hpow_eq] at hr_le
    rw [one_div]
    exact (le_inv_comm₀ hr_pos (pow_pos (digitBase_pos B) N)).mp hr_le
  have hlog_invr_ge : (N : ℝ) * Real.log (digitBase B) ≤ Real.log (1 / r) := by
    have h := Real.log_le_log (pow_pos (digitBase_pos B) N) hinvr_ge
    rwa [Real.log_pow] at h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenom_pos : 0 < (N : ℝ) * Real.log (digitBase B) := mul_pos hNpos hlogb_pos
  have hlog_invr_pos : 0 < Real.log (1 / r) := lt_of_lt_of_le hdenom_pos hlog_invr_ge
  have hlogNr_nonneg : 0 ≤ Real.log Nr := Real.log_nonneg hNr_ge
  have hlogNr_le : Real.log Nr ≤
      (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) := by
    have h := Real.log_le_log (by linarith) hNr_le
    rwa [Real.log_pow] at h
  refine ⟨div_nonneg hlogNr_nonneg (le_of_lt hlog_invr_pos), ?_⟩
  calc
    Real.log Nr / Real.log (1 / r)
        ≤ ((activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ)) /
            Real.log (1 / r) :=
          div_le_div_of_nonneg_right hlogNr_le (le_of_lt hlog_invr_pos)
    _ ≤ ((activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ)) /
            ((N : ℝ) * Real.log (digitBase B)) := by
          apply div_le_div_of_nonneg_left _ hdenom_pos hlog_invr_ge
          exact mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by
              have : (1 : ℝ) ≤ (branchingFactor D : ℝ) := by
                unfold branchingFactor; exact_mod_cast Nat.one_le_pow D 2 (by norm_num)
              exact this))

/-- Upper box dimension zero limit:
`(a_{N+1} * log L) / (N * log b) → 0` as `N → ∞`. -/
theorem upper_box_dim_tendsto_zero {D B : ℕ} {m : ℕ → ℕ}
    (hB : 1 ≤ B) (hm_pos : ∀ j, 1 ≤ m j) (hm_top : Tendsto m atTop atTop) :
    Tendsto (fun N : ℕ =>
      (activeCount B m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) /
        ((N : ℝ) * Real.log (digitBase B))) atTop (nhds 0) := by
  have hbase := activeCount_div_tendsto_zero hB hm_pos hm_top
  have hshift : Tendsto (fun N : ℕ => (activeCount B m (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (nhds 0) :=
    hbase.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hNne]
  have hprod : Tendsto (fun N : ℕ =>
      ((activeCount B m (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
        (Real.log (branchingFactor D : ℝ) / Real.log (digitBase B)))
      atTop (nhds (0 * 1 * (Real.log (branchingFactor D : ℝ) / Real.log (digitBase B)))) :=
    (hshift.mul hratio).mul tendsto_const_nhds
  simp only [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN1ne]

/-- Nonatomicity: `activeCount B m N → ∞` as `N → ∞`, so cylinder masses
`L^{-a_N}` tend to `0`. -/
theorem activeCount_tendsto_atTop {B : ℕ} {m : ℕ → ℕ} (hm_pos : ∀ j, 1 ≤ m j) :
    Tendsto (activeCount B m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨activeLevel B m k, fun N hN => ?_⟩
  have hsub : Finset.Icc 1 k ⊆ (Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hle_k : activeLevel B m a ≤ activeLevel B m k :=
      (activeLevel_strictMono hm_pos).monotone ha.2
    have ha_le : a ≤ activeLevel B m a := id_le_activeLevel hm_pos a
    exact ⟨⟨ha.1, le_trans ha_le (le_trans hle_k hN)⟩, le_trans hle_k hN⟩
  calc
    k = (Finset.Icc 1 k).card := by simp
    _ ≤ ((Finset.Icc 1 N).filter (fun a => activeLevel B m a ≤ N)).card :=
        Finset.card_le_card hsub

/-- Cylinder mass `L^{-a_N} → 0` for `D ≥ 1`, proving nonatomicity of `μ`. -/
theorem cylinder_mass_tendsto_zero {D B : ℕ} {m : ℕ → ℕ}
    (hD : 1 ≤ D) (hm_pos : ∀ j, 1 ≤ m j) :
    Tendsto (fun N : ℕ => ((branchingFactor D : ℝ) ^ (activeCount B m N))⁻¹)
      atTop (nhds 0) := by
  have hL : (1 : ℝ) < (branchingFactor D : ℝ) := by
    have : (2 : ℝ) ≤ (branchingFactor D : ℝ) := by exact_mod_cast branchingFactor_ge_two hD
    linarith
  have hpow : Tendsto (fun k : ℕ => ((branchingFactor D : ℝ) ^ k)⁻¹) atTop (nhds 0) := by
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hL)
  exact hpow.comp (activeCount_tendsto_atTop hm_pos)

/-- Threshold existence (Section 4 display): for any `ε > 0` and `A ≥ 0`,
`A * j^10 ≤ 2^{j * ε}` for all sufficiently large `j : ℕ`. -/
theorem exists_threshold_exponential_domination {ε A : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → A * (j : ℝ) ^ 10 ≤ (2 : ℝ) ^ ((j : ℝ) * ε) := by
  have hbase : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have htend : Tendsto (fun j : ℕ => (j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 10 hbase
  have hmul : Tendsto (fun j : ℕ => A * ((j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j))
      atTop (nhds (A * 0)) := tendsto_const_nhds.mul htend
  rw [mul_zero] at hmul
  have hev : ∀ᶠ j : ℕ in atTop, A * ((j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j) ≤ 1 :=
    hmul.eventually (ge_mem_nhds one_pos)
  rw [eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  refine ⟨J, fun j hj => ?_⟩
  have hstep := hJ j hj
  have hpow_pos : 0 < ((2 : ℝ) ^ ε) ^ j := pow_pos (by positivity) j
  have hpow_eq : ((2 : ℝ) ^ ε) ^ j = (2 : ℝ) ^ ((j : ℝ) * ε) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) j, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [← hpow_eq]
  have h1 : A * (j : ℝ) ^ 10 / ((2 : ℝ) ^ ε) ^ j ≤ 1 := by
    simpa [mul_div_assoc] using hstep
  exact (div_le_one hpow_pos).mp h1

end

end R339
