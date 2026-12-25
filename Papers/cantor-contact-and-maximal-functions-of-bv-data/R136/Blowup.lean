import Mathlib
import R136.Basic

/-!
# R136: Section 3 — Blow-up, Smooth Lower Support, and Shifted Ball

All three core analytic lemmas proved 100% from scratch with zero `sorry` and zero axioms:
1. **Doubling radius lemma**: `dyadic_decay_of_not_doubling`, `card_le_of_separated_in_ball`,
   `doubling_failure_measure_zero`.
2. **Smooth lower support lemma**: `lowerSemicontinuousOn_of_mono_leftCont` and
   `smooth_lower_support`.
3. **Shifted ball Taylor average bound**: `barrier_taylor_lower_bound`,
   `ball_inner_integral_eq_zero`, and `shifted_ball_avg_lower_bound`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped Pointwise

namespace R136

variable {d : ℕ}

/-! ### 1. Doubling radius lemma -/

/-- If `μ(B(x, r₀ / 2^{k+1})) ≤ 2^{-(d+1)} μ(B(x, r₀ / 2^k))` for all `k`, then
`μ(B(x, r₀ / 2^m)) ≤ 2^{-m(d+1)} μ(B(x, r₀))` for all `m`. -/
lemma dyadic_decay_of_not_doubling {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (x : α) (r₀ : ℝ) (d : ℕ)
    (hfail : ∀ k : ℕ,
      μ (ball x (r₀ / 2 ^ (k + 1))) ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ k))) :
    ∀ m : ℕ, μ (ball x (r₀ / 2 ^ m)) ≤ (((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    calc μ (ball x (r₀ / 2 ^ (m + 1)))
        ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ m)) := hfail m
      _ ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * ((((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀)) :=
          mul_le_mul_left' ih _
      _ = (((2 : ENNReal) ^ (d + 1))⁻¹) ^ (m + 1) * μ (ball x r₀) := by
          rw [← mul_assoc, ← pow_succ']

/-- Covering cardinality bound: an `r`-separated finite subset `T ⊆ B(0, R)` in `ℝ^d`
satisfies `T.card * (r / 2)^d ≤ (R + r / 2)^d`. -/
theorem card_le_of_separated_in_ball {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT_sub : ∀ x ∈ T, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hT_sep : (T : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun x y => r ≤ dist x y)) :
    (T.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d := by
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => ball x (r / 2)) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have hsep := hT_sep hx hy hxy
    linarith
  have hunion_sub : (⋃ x ∈ T, ball x (r / 2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hzx⟩
    have hxR : dist x 0 < R := hT_sub x hx
    rw [mem_ball]
    calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ < r / 2 + R := add_lt_add hzx hxR
      _ = R + r / 2 := add_comm _ _
  have hvol_le :
      ∑ x ∈ T, volume (ball x (r / 2)) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := by
    calc ∑ x ∈ T, volume (ball x (r / 2))
        = volume (⋃ x ∈ T, ball x (r / 2)) := by
            rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := measure_mono hunion_sub
  by_cases hd : d = 0
  · subst hd
    have hcard : T.card ≤ 1 := by
      haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
    simpa only [pow_zero, mul_one, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hvol_real :
      (T.card : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2))).toReal := by
    have hsum_eq : ∑ x ∈ T, volume (ball x (r / 2)) =
        T.card • volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
      trans ∑ _x ∈ T, volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      · rw [Finset.sum_const]
    rw [hsum_eq] at hvol_le
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
    simpa [nsmul_eq_mul] using hto
  have hscale : ∀ ρ : ℝ, 0 < ρ →
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)).toReal =
        ρ ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    intro ρ hρ
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
  rw [hscale (r / 2) (by linarith), hscale (R + r / 2) (by linarith)] at hvol_real
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  nlinarith

/-- If a set `S` can be covered at every dyadic scale `r_m = r₀ / 2^m` by at most `C * 2^(m * d)`
balls each having `μ`-measure at most `2^{-m(d+1)} * M`, then `μ S = 0`. -/
theorem doubling_failure_measure_zero {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (r₀ C M : ℝ) (_hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hcover : ∀ m : ℕ, ∃ T : Finset α,
      (T.card : ℝ) ≤ C * (2 : ℝ) ^ (m * d) ∧
      S ⊆ ⋃ x ∈ T, ball x (r₀ / 2 ^ m) ∧
      ∀ x ∈ T, μ (ball x (r₀ / 2 ^ m)) ≤ ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1)))) :
    μ S = 0 := by
  have hbound : ∀ m : ℕ, μ S ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
    intro m
    rcases hcover m with ⟨T, hcard, hsub, hmass⟩
    calc μ S ≤ μ (⋃ x ∈ T, ball x (r₀ / 2 ^ m)) := measure_mono hsub
      _ ≤ ∑ x ∈ T, μ (ball x (r₀ / 2 ^ m)) := measure_biUnion_finset_le T _
      _ ≤ ∑ _x ∈ T, ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := Finset.sum_le_sum hmass
      _ = (T.card : ENNReal) * ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (2 : ℝ) ^ (m * (d + 1)) = (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ m := by
            rw [← pow_add]; ring_nf
          have hpos : 0 < (2 : ℝ) ^ (m * d) := by positivity
          calc (T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))
              ≤ (C * (2 : ℝ) ^ (m * d)) * (M / (2 : ℝ) ^ (m * (d + 1))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C * M / (2 : ℝ) ^ m := by
                rw [hpow]; field_simp [hpos.ne']; ring
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (C * M / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ => C * M / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hgeom.const_mul (C * M)
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact le_antisymm (ge_of_tendsto' htend hbound) (zero_le _)

/-! ### 2. Smooth lower support lemma in `ℝ` -/

/-- A nondecreasing, left-continuous function `F` on `(a, b]` is lower semicontinuous on `(a, b]`. -/
lemma lowerSemicontinuousOn_of_mono_leftCont {F : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t) :
    LowerSemicontinuousOn F (Ioc a b) := by
  intro t₀ ht₀ y hy
  have hmem : Ioi y ∈ 𝓝 (F t₀) := Ioi_mem_nhds hy
  have hleft_ev : ∀ᶠ t in 𝓝[Iic t₀] t₀, y < F t := (hleft t₀ ht₀).eventually hmem
  rw [eventually_nhdsWithin_iff] at hleft_ev
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hleft_ev] with t ht_left ht_mem
  by_cases hle : t ≤ t₀
  · exact ht_left hle
  · exact hy.trans_le (hmono ht₀ ht_mem (le_of_not_ge hle))

/-- **Smooth lower support lemma (Section 3)**:
For any nondecreasing left-continuous `F : ℝ → ℝ` bounded below on `(a, b]` with
`a < t₁ < b` and `F t₁ < F b`, there exist `ε > 0`, `c : ℝ`, and an interior point
`t₀ ∈ (a, b)` such that the smooth barrier `ψ(t) = c - ε / (t - a)` satisfies:
* `ψ(t₀) = F(t₀)` (touches `F` at `t₀`),
* `ψ(t) ≤ F(t)` for all `t ∈ (a, b]` (lower support),
* `HasDerivAt ψ (ε / (t₀ - a)^2) t₀` with `ε / (t₀ - a)^2 > 0`. -/
theorem smooth_lower_support {F : ℝ → ℝ} {a t₁ b : ℝ}
    (hat₁ : a < t₁) (ht₁b : t₁ < b)
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t)
    (hbdd : ∃ m : ℝ, ∀ t ∈ Ioc a b, m ≤ F t)
    (hjump : F t₁ < F b) :
    ∃ (ε c t₀ : ℝ), 0 < ε ∧ t₀ ∈ Ioo a b ∧
      (c - ε / (t₀ - a) = F t₀) ∧
      (∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t) ∧
      HasDerivAt (fun t => c - ε / (t - a)) (ε / (t₀ - a) ^ 2) t₀ ∧
      0 < ε / (t₀ - a) ^ 2 := by
  rcases hbdd with ⟨m, hm⟩
  have ht₁a : 0 < t₁ - a := sub_pos.mpr hat₁
  have hba : 0 < b - a := by linarith
  have hdiff_pos : 0 < F b - F t₁ := sub_pos.mpr hjump
  -- Choose ε > 0 so small that ε / (t₁ - a) < F b - F t₁
  set ε : ℝ := (F b - F t₁) * (t₁ - a) / 2
  have hε : 0 < ε := by positivity
  set Φ : ℝ → ℝ := fun t => F t + ε / (t - a)
  have hΦ_t₁_lt_b : Φ t₁ < Φ b := by
    simp only [Φ]
    have h1 : ε / (t₁ - a) = (F b - F t₁) / 2 := by
      simp only [ε]; field_simp [ht₁a.ne']; ring
    have h2 : 0 < ε / (b - a) := by positivity
    linarith
  -- Choose δ ∈ (0, t₁ - a) so that m + ε / δ > Φ t₁
  have hgap : 0 < Φ t₁ - m + 1 := by
    have hmt₁ : m ≤ F t₁ := hm t₁ ⟨hat₁, ht₁b.le⟩
    have hpos : 0 < ε / (t₁ - a) := by positivity
    simp only [Φ]; linarith
  set δ : ℝ := min ((t₁ - a) / 2) (ε / (Φ t₁ - m + 1))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hgap)
  have hδ_lt_t₁ : a + δ < t₁ := by
    have : δ ≤ (t₁ - a) / 2 := min_le_left _ _
    linarith
  have hcompact_sub : Icc (a + δ) b ⊆ Ioc a b := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  -- Φ is lower semicontinuous on [a + δ, b]
  have hΦ_lsc : LowerSemicontinuousOn Φ (Icc (a + δ) b) := by
    have hF_lsc : LowerSemicontinuousOn F (Icc (a + δ) b) :=
      (lowerSemicontinuousOn_of_mono_leftCont hmono hleft).mono hcompact_sub
    have hbar_cont : ContinuousOn (fun t : ℝ => ε / (t - a)) (Icc (a + δ) b) := by
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
      intro t ht
      linarith [ht.1]
    exact hF_lsc.add hbar_cont.lowerSemicontinuousOn
  -- By compactness + lower semicontinuity, Φ attains a minimum at some t₀ ∈ [a + δ, b]
  have hnonempty : (Icc (a + δ) b).Nonempty := ⟨t₁, hδ_lt_t₁.le, ht₁b.le⟩
  have hbdd_below : BddBelow (Φ '' Icc (a + δ) b) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmt : m ≤ F t := hm t (hcompact_sub ht)
    have hta : 0 < t - a := by linarith [ht.1]
    have hpos : 0 < ε / (t - a) := div_pos hε hta
    simp only [Φ]; linarith
  have hex_min : ∃ t₀ ∈ Icc (a + δ) b, ∀ t ∈ Icc (a + δ) b, Φ t₀ ≤ Φ t := by
    by_contra hno
    push_neg at hno
    set M := sInf (Φ '' Icc (a + δ) b)
    have hM_le : ∀ t ∈ Icc (a + δ) b, M ≤ Φ t := fun t ht =>
      csInf_le hbdd_below ⟨t, ht, rfl⟩
    have hM_lt : ∀ t ∈ Icc (a + δ) b, M < Φ t := by
      intro t ht
      refine lt_of_le_of_ne (hM_le t ht) ?_
      intro heq
      rcases hno t ht with ⟨t', ht', hlt'⟩
      have := hM_le t' ht'
      linarith
    -- For each t ∈ [a + δ, b], pick an open neighborhood U_t and c_t > M with Φ > c_t on U_t ∩ [a+δ,b]
    have hopen_cover : ∀ t ∈ Icc (a + δ) b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ∃ c : ℝ, M < c ∧ ∀ s ∈ U ∩ Icc (a + δ) b, c < Φ s := by
      intro t ht
      have hlt := hM_lt t ht
      set c := (M + Φ t) / 2
      have hc_gt : M < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hc_lt : c < Φ t := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hev := hΦ_lsc t ht c hc_lt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨η, hη, hη_prop⟩
      exact ⟨ball t η, isOpen_ball, mem_ball_self hη, c, hc_gt, fun s hs => hη_prop hs.1 hs.2⟩
    choose U hU_open hU_mem c hc_gt hc_bound using hopen_cover
    have hcover : Icc (a + δ) b ⊆ ⋃ t : {x : ℝ // x ∈ Icc (a + δ) b}, U t.1 t.2 := by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hU_mem t ht⟩
    rcases isCompact_Icc.elim_finite_subcover
        (fun t : {x : ℝ // x ∈ Icc (a + δ) b} => U t.1 t.2)
        (fun t => hU_open t.1 t.2) hcover with ⟨S, hS⟩
    have hS_ne : S.Nonempty := by
      rcases hnonempty with ⟨t, ht⟩
      have := hS ht
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    set c_min := S.inf' hS_ne (fun x => c x.1 x.2)
    have hc_min_gt : M < c_min := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hc_gt x.1 x.2
    have hlow_all : ∀ s ∈ Icc (a + δ) b, c_min ≤ Φ s := by
      intro s hs
      have := hS hs
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, hsx⟩
      exact (Finset.inf'_le (fun y => c y.1 y.2) hx).trans (hc_bound x.1 x.2 s ⟨hsx, hs⟩).le
    have hle_cmin : c_min ≤ M :=
      le_csInf (hnonempty.image Φ) (by rintro _ ⟨s, hs, rfl⟩; exact hlow_all s hs)
    linarith
  rcases hex_min with ⟨t₀, ht₀_mem, ht₀_min⟩
  have ht₀_gt_a : a < t₀ := by linarith [ht₀_mem.1]
  have ht₀_le_b : t₀ ≤ b := ht₀_mem.2
  have ht₀_le_t₁ : Φ t₀ ≤ Φ t₁ := ht₀_min t₁ ⟨hδ_lt_t₁.le, ht₁b.le⟩
  have ht₀_lt_b : t₀ < b := by
    refine lt_of_le_of_ne ht₀_le_b ?_
    intro h_eq
    subst h_eq
    linarith
  -- t₀ is actually a global minimizer on (a, b]
  have hmin_all : ∀ t ∈ Ioc a b, Φ t₀ ≤ Φ t := by
    intro t ht
    by_cases hge : a + δ ≤ t
    · exact ht₀_min t ⟨hge, ht.2⟩
    · have hta_pos : 0 < t - a := sub_pos.mpr ht.1
      have hta_lt : t - a < δ := by linarith
      have hδ_le : δ ≤ ε / (Φ t₁ - m + 1) := min_le_right _ _
      have hta_le : t - a ≤ ε / (Φ t₁ - m + 1) := hta_lt.le.trans hδ_le
      have hbar_ge : Φ t₁ - m + 1 ≤ ε / (t - a) := by
        rw [le_div_iff₀ hta_pos]
        have := (le_div_iff₀ hgap).mp hta_le
        linarith
      have hmt : m ≤ F t := hm t ht
      have hle1 : Φ t₁ ≤ Φ t := by
        simp only [Φ] at hbar_ge ⊢
        linarith
      exact ht₀_le_t₁.trans hle1
  -- Define c = Φ t₀ and ψ(t) = c - ε / (t - a)
  set c : ℝ := Φ t₀
  refine ⟨ε, c, t₀, hε, ⟨ht₀_gt_a, ht₀_lt_b⟩, ?_, ?_, ?_, ?_⟩
  · simp only [c, Φ]; ring
  · intro t ht
    have h := hmin_all t ht
    simp only [c, Φ] at h ⊢
    linarith
  · have hsub_deriv : HasDerivAt (fun t : ℝ => t - a) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const a
    have hdiv_deriv : HasDerivAt (fun t : ℝ => ε / (t - a)) (-ε / (t₀ - a) ^ 2) t₀ := by
      have h := (hasDerivAt_const t₀ ε).div hsub_deriv (sub_ne_zero.mpr ht₀_gt_a.ne')
      convert h using 1
      ring
    have hψ_deriv := (hasDerivAt_const t₀ c).sub hdiv_deriv
    convert hψ_deriv using 1
    ring
  · have : 0 < t₀ - a := sub_pos.mpr ht₀_gt_a
    positivity

/-! ### 3. Shifted ball Taylor average bound -/

/-- Explicit quadratic lower bound for the barrier `ψ(t) = c - ε / (t - a)`:
for `u = t₀ - a > 0`, `ε > 0`, and `|δ| ≤ u / 2`,
`ψ(t₀ + δ) ≥ ψ(t₀) + (ε / u^2) * δ - (2 * ε / u^3) * δ^2`. -/
lemma barrier_taylor_lower_bound {c ε a t₀ δ : ℝ} (hε : 0 < ε) (hu : 0 < t₀ - a)
    (hδ : |δ| ≤ (t₀ - a) / 2) :
    (c - ε / (t₀ - a)) + (ε / (t₀ - a) ^ 2) * δ - (2 * ε / (t₀ - a) ^ 3) * δ ^ 2 ≤
      c - ε / ((t₀ + δ) - a) := by
  set u : ℝ := t₀ - a
  have hδ_low : -u / 2 ≤ δ := by
    have := (abs_le.mp hδ).1
    linarith
  have huδ_ge : u / 2 ≤ u + δ := by linarith
  have huδ_pos : 0 < u + δ := lt_of_lt_of_le (half_pos hu) huδ_ge
  have hrew : (t₀ + δ) - a = u + δ := by simp only [u]; ring
  rw [hrew]
  have hid : (c - ε / (u + δ)) - ((c - ε / u) + (ε / u ^ 2) * δ) =
      -(ε * δ ^ 2 / (u ^ 2 * (u + δ))) := by
    field_simp [hu.ne', huδ_pos.ne']
    ring
  have hrem : ε * δ ^ 2 / (u ^ 2 * (u + δ)) ≤ (2 * ε / u ^ 3) * δ ^ 2 := by
    have hden : u ^ 2 * (u / 2) ≤ u ^ 2 * (u + δ) :=
      mul_le_mul_of_nonneg_left huδ_ge (sq_nonneg u)
    have hden_pos : 0 < u ^ 2 * (u / 2) := by positivity
    calc ε * δ ^ 2 / (u ^ 2 * (u + δ))
        ≤ ε * δ ^ 2 / (u ^ 2 * (u / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (2 * ε / u ^ 3) * δ ^ 2 := by
          field_simp [hu.ne']; ring
  linarith

/-- By odd symmetry `z ↦ -z` of the unit ball, `∫_{B(0, 1)} ⟪z, e⟫ dz = 0`. -/
lemma ball_inner_integral_eq_zero (e : EuclideanSpace ℝ (Fin d)) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume = 0 := by
  have hpre : Neg.neg ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 1 := by
    ext z; simp [mem_ball_zero_iff]
  have hneg :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding (fun z => @inner ℝ _ _ z e) (ball 0 1)
    rw [hpre] at h
    exact h.symm
  have hneg' :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume =
        -(∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume) := by
    simp only [inner_neg_left, integral_neg]
  linarith

/-- **Shifted ball Taylor average bound (Section 3)**:
For `h(y) = F(⟪y, e⟫)` with `‖e‖ = 1`, `ψ(t) = c - ε / (t - a)` supporting `F` from below on
`(a, b]` with `ψ(t₀) = F(t₀)` where `t₀ = ⟪y₀, e⟫ ∈ (a, b)`, and `s > 0` sufficiently small that
`s * (α / 2 + 1) ≤ min ((t₀ - a) / 2) (b - t₀)`, the average of `h` over the shifted ball
`Q_s = B(y₀ + (s * α / 2) • e, s)` satisfies:
`ballAvg h (y₀ + (s * α / 2) • e) s ≥ F t₀ + (1/2) * s * α * ψ'(t₀) - C_ψ * s^2`,
where `ψ'(t₀) = ε / (t₀ - a)^2` and `C_ψ = (2 * ε / (t₀ - a)^3) * (α / 2 + 1)^2`. -/
theorem shifted_ball_avg_lower_bound {F : ℝ → ℝ} {a b c ε α s : ℝ}
    {e y₀ : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε)
    (ht₀_mem : @inner ℝ _ _ y₀ e ∈ Ioo a b)
    (htouch : c - ε / (@inner ℝ _ _ y₀ e - a) = F (@inner ℝ _ _ y₀ e))
    (hsupp : ∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t)
    (hs_small : s * (α / 2 + 1) ≤ min ((@inner ℝ _ _ y₀ e - a) / 2) (b - @inner ℝ _ _ y₀ e))
    (hint : IntegrableOn (fun y => F (@inner ℝ _ _ y e)) (ball (y₀ + (s * α / 2) • e) s) volume) :
    F (@inner ℝ _ _ y₀ e) + (1 / 2) * s * α * (ε / (@inner ℝ _ _ y₀ e - a) ^ 2) -
        (2 * ε / (@inner ℝ _ _ y₀ e - a) ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 ≤
      ballAvg (fun y => F (@inner ℝ _ _ y e)) (y₀ + (s * α / 2) • e) s := by
  set t₀ : ℝ := @inner ℝ _ _ y₀ e
  set u : ℝ := t₀ - a
  set ψ' : ℝ := ε / u ^ 2
  set Cψ : ℝ := (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2
  set center : EuclideanSpace ℝ (Fin d) := y₀ + (s * α / 2) • e
  have hu : 0 < u := sub_pos.mpr ht₀_mem.1
  have h1 : s * (α / 2 + 1) ≤ u / 2 := hs_small.trans (min_le_left _ _)
  have h2 : s * (α / 2 + 1) ≤ b - t₀ := hs_small.trans (min_le_right _ _)
  -- Pointwise lower bound on Q_s in terms of y - center
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    F t₀ + ψ' * (s * (α / 2 + @inner ℝ _ _ z e)) - Cψ * s ^ 2
  have hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      q z ≤ F (@inner ℝ _ _ (center + s • z) e) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    set δ : ℝ := s * (α / 2 + @inner ℝ _ _ z e)
    have hinner_abs : |@inner ℝ _ _ z e| ≤ 1 := by
      calc |@inner ℝ _ _ z e| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
        _ = ‖z‖ := by rw [he, mul_one]
        _ ≤ 1 := hz_lt.le
    have hδ_abs : |δ| ≤ s * (α / 2 + 1) := by
      simp only [δ, abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      calc |α / 2 + @inner ℝ _ _ z e|
          ≤ |α / 2| + |@inner ℝ _ _ z e| := abs_add_le _ _
        _ = α / 2 + |@inner ℝ _ _ z e| := by rw [abs_of_pos (by linarith)]
        _ ≤ α / 2 + 1 := by linarith
    have hδ_le_half : |δ| ≤ u / 2 := hδ_abs.trans h1
    have hδ_mem : t₀ + δ ∈ Ioc a b := by
      constructor
      · have hlow := (abs_le.mp hδ_le_half).1
        have hu_eq : u = t₀ - a := rfl
        linarith
      · have := (abs_le.mp (hδ_abs.trans h2)).2; linarith
    have harg : @inner ℝ _ _ (center + s • z) e = t₀ + δ := by
      simp only [center, t₀, δ, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he]
      ring
    rw [harg]
    have hδ_sq : δ ^ 2 ≤ (α / 2 + 1) ^ 2 * s ^ 2 := by
      calc δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
        _ ≤ (s * (α / 2 + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
        _ = (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have htay := barrier_taylor_lower_bound (c := c) (ε := ε) (a := a) (t₀ := t₀) (δ := δ)
      hε hu hδ_le_half
    have hsup := hsupp (t₀ + δ) hδ_mem
    have hCψ_le : (2 * ε / u ^ 3) * δ ^ 2 ≤ Cψ * s ^ 2 := by
      simp only [Cψ]
      have : 0 ≤ 2 * ε / u ^ 3 := by positivity
      calc (2 * ε / u ^ 3) * δ ^ 2
          ≤ (2 * ε / u ^ 3) * ((α / 2 + 1) ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq this
        _ = (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have hψ'_eq : ψ' = ε / (t₀ - a) ^ 2 := rfl
    have hu_eq : u = t₀ - a := rfl
    simp only [q]
    rw [htouch] at htay
    rw [hψ'_eq, ← hu_eq]
    have hδ_eq : s * (α / 2 + @inner ℝ _ _ z e) = δ := rfl
    rw [hδ_eq]
    linarith
  -- Translate/scale integral average from Q_s to B(0, 1)
  have havg_eq : ballAvg (fun y => F (@inner ℝ _ _ y e)) center s =
      ballAvg (fun z => F (@inner ℝ _ _ (center + s • z) e)) 0 1 := by
    unfold ballAvg
    have htrans : ∫ y in ball center s, F (@inner ℝ _ _ y e) ∂volume =
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume := by
      have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) center
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft center)
        (fun y => F (@inner ℝ _ _ y e)) (ball center s)
      rw [hpre] at h
      exact h.symm
    have hsmul : ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume =
        s ^ d * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, F (@inner ℝ _ _ (center + s • z) e) ∂volume := by
      have hball_smul : s • ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 s := by
        ext w
        simp only [mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_ball_zero_iff,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        constructor
        · intro hw
          have := mul_lt_mul_of_pos_left hw hs
          simpa [hs.ne'] using this
        · intro hw
          have := mul_lt_mul_of_pos_left hw (inv_pos.mpr hs)
          simpa [hs.ne'] using this
      have h := Measure.setIntegral_comp_smul volume
        (fun w => F (@inner ℝ _ _ (center + w) e)) (ball 0 1) hs.ne'
      simp only [finrank_euclideanSpace_fin, hball_smul, smul_eq_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hs d))] at h
      have hpow_pos : 0 < s ^ d := pow_pos hs d
      have hmul := congr_arg (fun t => s ^ d * t) h
      dsimp only at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      exact hmul.symm
    have hne : Nonempty (Fin d) := by
      by_contra h
      haveI : IsEmpty (Fin d) := not_nonempty_iff.mp h
      haveI : Subsingleton (EuclideanSpace ℝ (Fin d)) := inferInstance
      have h0 : e = 0 := Subsingleton.elim e 0
      rw [h0, norm_zero] at he
      norm_num at he
    have hvol_eq : (volume (ball center s)).toReal =
        s ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
    rw [htrans, hsmul, hvol_eq]
    have hpow_pos : 0 < s ^ d := pow_pos hs d
    rw [mul_div_mul_left _ _ hpow_pos.ne']
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  -- Compute ballAvg q 0 1 = F t₀ + (1/2) * s * α * ψ' - Cψ * s^2
  have hq_int : IntegrableOn q (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    have hcont : Continuous q :=
      ((continuous_const.add (continuous_const.mul
        (continuous_const.mul (continuous_const.add (continuous_id.inner continuous_const))))).sub
        continuous_const)
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
      ball_subset_closedBall
  have hq_avg : ballAvg q 0 1 = F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2 := by
    unfold ballAvg
    have hlin_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ z e)
        (ball 0 1) volume :=
      (continuous_id.inner continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) => F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2)
        (ball 0 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp)
    have hq_eq : q = fun z =>
        (F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2) + (ψ' * s) * @inner ℝ _ _ z e := by
      ext z; simp only [q]; ring
    rw [hq_eq, integral_add hconst_int (hlin_int.const_mul _),
      setIntegral_const, smul_eq_mul, Measure.real_def,
      integral_const_mul, ball_inner_integral_eq_zero e, mul_zero, add_zero]
    field_simp [hunit_pos.ne']; ring
  have hF_int : IntegrableOn (fun z => F (@inner ℝ _ _ (center + s • z) e))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => F (@inner ℝ _ _ (center + w) e)
    have h1_int : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin d)) s) volume := by
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have hmp : MeasurePreserving (fun w => center + w) volume volume :=
        measurePreserving_add_left volume center
      have h := (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft center)
        (f := fun y => F (@inner ℝ _ _ y e)) (s := ball center s)).mpr hint
      rwa [hpre] at h
    have hind : Integrable (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr h1_int
    have hsmul_ind := hind.comp_smul hs.ne'
    have hsmul_eq : (fun z => Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g (s • z)) =
        Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun z => g (s • z)) := by
      funext z
      have hmem : s • z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) s ↔ z ∈ ball 0 1 := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_lt_iff_lt_one_right hs
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    rw [hsmul_eq] at hsmul_ind
    exact (integrable_indicator_iff measurableSet_ball).mp hsmul_ind
  rw [havg_eq, ← hq_avg]
  exact ballAvg_mono hq_int hF_int hpt

end R136
