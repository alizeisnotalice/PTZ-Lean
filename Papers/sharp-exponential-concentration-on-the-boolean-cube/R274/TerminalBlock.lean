import R274.RootBlocks

open scoped BigOperators
open Finset Polynomial

namespace R274

private lemma prod_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Product identity `∏_{j=1}^n (1 + 2 / j) = (n + 1)(n + 2) / 2`. -/
lemma prod_one_add_two_div (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + 2 / ((j + 1 : ℕ) : ℝ)) =
      ((n + 1 : ℝ) * (n + 2 : ℝ)) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

/-- Adjacent binomial weight ratios for `W n k = C(n + 1, k)`. -/
lemma W_adj_le_right {n j : ℕ} (hj : j < n + 1) :
    W n j ≤ (n + 1 : ℝ) * W n (j + 1) := by
  unfold W
  have h := Nat.choose_succ_right_eq (n + 1) j
  have hcast : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (Nat.choose (n + 1) j : ℝ) * ((n + 1 - j : ℕ) : ℝ) := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((n + 1 - j : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 - j by omega)
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show j + 1 ≤ n + 1 by omega)
  have hC : 0 ≤ (Nat.choose (n + 1) (j + 1) : ℝ) := Nat.cast_nonneg _
  have hC0 : 0 ≤ (Nat.choose (n + 1) j : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma W_adj_le_left {n j : ℕ} (hj : j < n + 1) :
    W n (j + 1) ≤ (n + 1 : ℝ) * W n j := by
  unfold W
  have h := Nat.choose_succ_right_eq (n + 1) j
  have hcast : (Nat.choose (n + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (Nat.choose (n + 1) j : ℝ) * ((n + 1 - j : ℕ) : ℝ) := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j + 1 by omega)
  have h2 : ((n + 1 - j : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show n + 1 - j ≤ n + 1 by omega)
  have hC : 0 ≤ (Nat.choose (n + 1) (j + 1) : ℝ) := Nat.cast_nonneg _
  have hC0 : 0 ≤ (Nat.choose (n + 1) j : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma W_ratio_dist_le_two {n k q : ℕ} (hk : k ≤ n) (hq : q ≤ n)
    (h1 : (k : ℤ) - (q : ℤ) ≤ 2) (h2 : (q : ℤ) - (k : ℤ) ≤ 2) :
    W n k ≤ ((n : ℝ) + 1) ^ 2 * W n q := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_sq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h1_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hWq : 0 ≤ W n q := le_of_lt (W_pos (by omega))
  by_cases hkq : k = q
  · subst hkq; nlinarith
  · by_cases hlt : k < q
    · by_cases h1' : k + 1 = q
      · have := W_adj_le_right (n := n) (j := k) (by omega)
        rw [h1'] at this
        nlinarith
      · have h2' : k + 2 = q := by omega
        have ha := W_adj_le_right (n := n) (j := k) (by omega)
        have hb := W_adj_le_right (n := n) (j := k + 1) (by omega)
        rw [show k + 1 + 1 = q by omega] at hb
        nlinarith
    · have hgt : q < k := by omega
      by_cases h1' : q + 1 = k
      · have := W_adj_le_left (n := n) (j := q) (by omega)
        rw [h1'] at this
        nlinarith
      · have h2' : q + 2 = k := by omega
        have ha := W_adj_le_left (n := n) (j := q) (by omega)
        have hb := W_adj_le_left (n := n) (j := q + 1) (by omega)
        rw [show q + 1 + 1 = k by omega] at hb
        nlinarith

/-- Equation (7): if `|k - q| ≤ 2` and `q ∉ rootSet r`, then
    `W_k P₁(k)^2 ≤ (n + 2)^10 * W_q P₁(q)^2`. -/
theorem endpoint_dist_le_two_bound {n d : ℕ} {r : Fin d → ℕ}
    (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k q : ℕ} (hk : k ≤ n) (hq : q ≤ n) (hq_not : q ∉ rootSet r)
    (h1 : (k : ℤ) - (q : ℤ) ≤ 2) (h2 : (q : ℤ) - (k : ℤ) ≤ 2) :
    W n k * ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2) ^ 10 * (W n q * ((polyOfRoots (oddRoots r)).eval (q : ℝ)) ^ 2) := by
  let P1 := polyOfRoots (oddRoots r)
  have hq_not_odd : q ∉ oddRoots r := fun h => hq_not (oddRoots_subset_rootSet r h)
  have hP1q_ne : P1.eval (q : ℝ) ≠ 0 := by
    rw [eval_polyOfRoots, Finset.prod_ne_zero_iff]
    intro a ha heq
    have ha_pos : (0 : ℝ) < a := by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have : (q : ℝ) / (a : ℝ) = 1 := by linarith
    have : (q : ℝ) = (a : ℝ) := (div_eq_one_iff_eq (ne_of_gt ha_pos)).mp this
    have : q = a := by exact_mod_cast this
    subst this; exact hq_not_odd ha
  -- Bound |P1(k)| / |P1(q)| ≤ (n + 2)^4
  have hP1_ratio : |P1.eval (k : ℝ)| / |P1.eval (q : ℝ)| ≤ ((n : ℝ) + 2) ^ 4 := by
    simp only [P1, eval_polyOfRoots, Finset.abs_prod, ← Finset.prod_div_distrib]
    have hstep : ∏ a ∈ oddRoots r, (|1 - (k : ℝ) / (a : ℝ)| / |1 - (q : ℝ) / (a : ℝ)|) ≤
        ∏ a ∈ oddRoots r, (1 + 2 / |(q : ℝ) - (a : ℝ)|) := by
      apply Finset.prod_le_prod
      · intro a _; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
      · intro a ha
        have ha_pos : (0 : ℝ) < a := by
          rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
          exact_mod_cast (hr_mem i).1
        have hqa_ne : |(q : ℝ) - (a : ℝ)| ≠ 0 := by
          rw [abs_ne_zero, sub_ne_zero]
          intro heq
          have : q = a := by exact_mod_cast heq
          subst this; exact hq_not_odd ha
        have hqa_pos : 0 < |(q : ℝ) - (a : ℝ)| := lt_of_le_of_ne (abs_nonneg _) hqa_ne.symm
        have he1 : 1 - (k : ℝ) / (a : ℝ) = ((a : ℝ) - (k : ℝ)) / (a : ℝ) := by field_simp
        have he2 : 1 - (q : ℝ) / (a : ℝ) = ((a : ℝ) - (q : ℝ)) / (a : ℝ) := by field_simp
        rw [he1, he2, abs_div, abs_div, abs_of_pos ha_pos,
          abs_sub_comm (a : ℝ) (k : ℝ), abs_sub_comm (a : ℝ) (q : ℝ)]
        have hcancel : |(k : ℝ) - (a : ℝ)| / (a : ℝ) / (|(q : ℝ) - (a : ℝ)| / (a : ℝ)) =
            |(k : ℝ) - (a : ℝ)| / |(q : ℝ) - (a : ℝ)| := by field_simp
        rw [hcancel]
        have htri : |(k : ℝ) - (a : ℝ)| ≤ |(q : ℝ) - (a : ℝ)| + 2 := by
          have hk_q : |(k : ℝ) - (q : ℝ)| ≤ 2 := by
            rw [abs_le]
            constructor
            · have : -(2 : ℝ) ≤ (k : ℝ) - (q : ℝ) := by
                have : (-2 : ℤ) ≤ (k : ℤ) - (q : ℤ) := by omega
                exact_mod_cast this
              linarith
            · have : (k : ℝ) - (q : ℝ) ≤ (2 : ℝ) := by exact_mod_cast h1
              linarith
          calc |(k : ℝ) - (a : ℝ)|
              = |((k : ℝ) - (q : ℝ)) + ((q : ℝ) - (a : ℝ))| := by ring_nf
            _ ≤ |(k : ℝ) - (q : ℝ)| + |(q : ℝ) - (a : ℝ)| := abs_add_le _ _
            _ ≤ 2 + |(q : ℝ) - (a : ℝ)| := by linarith
            _ = |(q : ℝ) - (a : ℝ)| + 2 := by ring
        rw [div_le_iff₀ hqa_pos]
        have : (1 + 2 / |(q : ℝ) - (a : ℝ)|) * |(q : ℝ) - (a : ℝ)| = |(q : ℝ) - (a : ℝ)| + 2 := by
          field_simp
        linarith
    refine le_trans hstep ?_
    -- Split oddRoots r into a < q and q < a
    let sL := (oddRoots r).filter (fun a => a < q)
    let sR := (oddRoots r).filter (fun a => q < a)
    have hpart : oddRoots r = sL ∪ sR := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, sL, sR]
      constructor
      · intro ha
        have hne : a ≠ q := fun h => hq_not_odd (h ▸ ha)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨ha, hlt⟩
        · exact Or.inr ⟨ha, hgt⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hdisj : Disjoint sL sR := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [Finset.mem_filter, sL, sR] at ha1 ha2; omega
    rw [hpart, Finset.prod_union hdisj]
    have hbound_side : ∀ (T : Finset ℕ), (∀ d ∈ T, d < n) →
        ∏ d ∈ T, (1 + 2 / ((d + 1 : ℕ) : ℝ)) ≤ ((n : ℝ) + 2) ^ 2 := by
      intro T hT
      have hsub : T ⊆ Finset.range n := fun d hd => Finset.mem_range.mpr (hT d hd)
      have hle_full : ∏ d ∈ T, (1 + 2 / ((d + 1 : ℕ) : ℝ)) ≤
          ∏ d ∈ Finset.range n, (1 + 2 / ((d + 1 : ℕ) : ℝ)) := by
        rw [← Finset.prod_sdiff hsub]
        have hge1 : 1 ≤ ∏ d ∈ Finset.range n \ T, (1 + 2 / ((d + 1 : ℕ) : ℝ)) := by
          apply prod_ge_one
          intro d _
          have : (0 : ℝ) ≤ 2 / ((d + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hnn : 0 ≤ ∏ d ∈ T, (1 + 2 / ((d + 1 : ℕ) : ℝ)) :=
          Finset.prod_nonneg (fun _ _ => by positivity)
        nlinarith
      refine le_trans hle_full ?_
      rw [prod_one_add_two_div]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    have hL : ∏ a ∈ sL, (1 + 2 / |(q : ℝ) - (a : ℝ)|) ≤ ((n : ℝ) + 2) ^ 2 := by
      let TL := sL.image (fun a => q - a - 1)
      have heq : ∏ a ∈ sL, (1 + 2 / |(q : ℝ) - (a : ℝ)|) =
          ∏ d ∈ TL, (1 + 2 / ((d + 1 : ℕ) : ℝ)) := by
        symm
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl; intro a ha
          have hlt : a < q := (Finset.mem_filter.mp ha).2
          have hsub : q - a - 1 + 1 = q - a := by omega
          rw [hsub, Nat.cast_sub (le_of_lt hlt), abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))]
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          omega
      rw [heq]
      apply hbound_side
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_lt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).1
      omega
    have hR : ∏ a ∈ sR, (1 + 2 / |(q : ℝ) - (a : ℝ)|) ≤ ((n : ℝ) + 2) ^ 2 := by
      let TR := sR.image (fun a => a - q - 1)
      have heq : ∏ a ∈ sR, (1 + 2 / |(q : ℝ) - (a : ℝ)|) =
          ∏ d ∈ TR, (1 + 2 / ((d + 1 : ℕ) : ℝ)) := by
        symm
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl; intro a ha
          have hlt : q < a := (Finset.mem_filter.mp ha).2
          have hsub : a - q - 1 + 1 = a - q := by omega
          rw [hsub, Nat.cast_sub (le_of_lt hlt), abs_sub_comm,
            abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt))]
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          omega
      rw [heq]
      apply hbound_side
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      rcases Finset.mem_filter.mp ha with ⟨haR, ha_gt⟩
      rcases Finset.mem_image.mp haR with ⟨i, _, rfl⟩
      have := (hr_mem i).2
      omega
    have hL_nn : 0 ≤ ∏ a ∈ sL, (1 + 2 / |(q : ℝ) - (a : ℝ)|) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    have hR_nn : 0 ≤ ∏ a ∈ sR, (1 + 2 / |(q : ℝ) - (a : ℝ)|) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    have hmul := mul_le_mul hL hR hR_nn (by positivity)
    linarith [show ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ 4 by ring]
  -- Square P1 ratio and multiply by W ratio
  have hP1q_pos : 0 < |P1.eval (q : ℝ)| := abs_pos.mpr hP1q_ne
  have hP1_mul : |P1.eval (k : ℝ)| ≤ ((n : ℝ) + 2) ^ 4 * |P1.eval (q : ℝ)| :=
    (div_le_iff₀ hP1q_pos).mp hP1_ratio
  have hP1_sq : (P1.eval (k : ℝ)) ^ 2 ≤ ((n : ℝ) + 2) ^ 8 * (P1.eval (q : ℝ)) ^ 2 := by
    have hsq := mul_le_mul hP1_mul hP1_mul (abs_nonneg _) (by positivity)
    rw [← sq, sq_abs] at hsq
    calc (P1.eval (k : ℝ)) ^ 2
        ≤ (((n : ℝ) + 2) ^ 4 * |P1.eval (q : ℝ)|) * (((n : ℝ) + 2) ^ 4 * |P1.eval (q : ℝ)|) := hsq
      _ = ((n : ℝ) + 2) ^ 8 * (|P1.eval (q : ℝ)| ^ 2) := by ring
      _ = ((n : ℝ) + 2) ^ 8 * (P1.eval (q : ℝ)) ^ 2 := by rw [sq_abs]
  have hW := W_ratio_dist_le_two hk hq h1 h2
  have hW_le : W n k ≤ ((n : ℝ) + 2) ^ 2 * W n q := by
    have hWq : 0 ≤ W n q := le_of_lt (W_pos (by omega))
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
    exact le_trans hW (mul_le_mul_of_nonneg_right hsq hWq)
  have hmul := mul_le_mul hW_le hP1_sq (sq_nonneg _) (mul_nonneg (by positivity) (le_of_lt (W_pos (by omega))))
  calc W n k * (P1.eval (k : ℝ)) ^ 2
      ≤ (((n : ℝ) + 2) ^ 2 * W n q) * (((n : ℝ) + 2) ^ 8 * (P1.eval (q : ℝ)) ^ 2) := hmul
    _ = ((n : ℝ) + 2) ^ 10 * (W n q * (P1.eval (q : ℝ)) ^ 2) := by ring

/-- Binomial product identity: `∏_{j=0}^{q-1} (1 + L / (j + 1)) = C(q + L, q)`. -/
lemma prod_one_add_div_eq_choose (L q : ℕ) :
    ∏ j ∈ Finset.range q, (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) = (Nat.choose (q + L) q : ℝ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ih]
    have hchoose := Nat.choose_succ_right_eq (q + 1 + L) q
    have hsub : q + 1 + L - q = L + 1 := by omega
    rw [hsub] at hchoose
    have hsym := Nat.succ_mul_choose_eq (q + L) q
    -- Nat.choose (q + 1 + L) (q + 1) * (q + 1) = Nat.choose (q + L) q * (q + 1 + L)
    have hstep : (Nat.choose (q + 1 + L) (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) =
        (Nat.choose (q + L) q : ℝ) * ((q + 1 + L : ℕ) : ℝ) := by
      have h1 : Nat.choose (q + 1 + L) (q + 1) * (q + 1) = Nat.choose (q + L) q * (q + 1 + L) := by
        have := Nat.succ_mul_choose_eq (q + L) q
        rw [show (q + L).succ = q + 1 + L by omega] at this
        linarith
      exact_mod_cast h1
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : 1 + (L : ℝ) / ((q + 1 : ℕ) : ℝ) = ((q + 1 + L : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [h1]
    rw [mul_div_assoc', div_eq_iff hq1]
    exact hstep.symm

/-- Equation (8) core inequality:
    `∏_{j < q / 2} (1 + L / (2*j + 1))^2 ≤ (q + 1) * C(q + L, q)`. -/
lemma prod_odd_sq_le_choose (L q : ℕ) :
    ∏ j ∈ Finset.range (q / 2), (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 ≤
      ((q : ℝ) + 1) * (Nat.choose (q + L) q : ℝ) := by
  rw [← prod_one_add_div_eq_choose L q]
  let m := q / 2
  -- First, ∏_{j < 2*m} (1 + L/(j+1)) ≤ ∏_{j < q} (1 + L/(j+1))
  have h2m_le : ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      ∏ j ∈ Finset.range q, (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    have hsub : Finset.range (2 * m) ⊆ Finset.range q := Finset.range_mono (by omega)
    rw [← Finset.prod_sdiff hsub]
    have hge1 : 1 ≤ ∏ j ∈ Finset.range q \ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      apply prod_ge_one; intro j _
      have : (0 : ℝ) ≤ (L : ℝ) / ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hnn : 0 ≤ ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    nlinarith
  -- Group range (2*m) into m pairs (2*j, 2*j + 1)
  have hpair : ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range m,
        ((1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ))) := by
    clear h2m_le
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, mul_assoc]
  -- Telescoping product: ∏_{j < m} ((2*j + 3) / (2*j + 1)) = 2*m + 1
  have htel : ∏ j ∈ Finset.range m, (((2 * j + 3 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) =
      (2 * m + 1 : ℝ) := by
    clear h2m_le hpair
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  -- Termwise bound: (1 + L/(2j+1))^2 ≤ ((2j+3)/(2j+1)) * (1 + L/(2j+1)) * (1 + L/(2j+2))
  have hterm : ∀ j : ℕ,
      (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 ≤
        (((2 * j + 3 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) *
        ((1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ))) := by
    intro j
    have h1 : (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ≤
        (((2 * j + 2 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < (2 * j + 1 : ℕ) := by positivity
      have hp2 : (0 : ℝ) < (2 * j + 2 : ℕ) := by positivity
      have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have heq : (((2 * j + 2 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ)) =
          ((2 * j + 2 : ℝ) + (L : ℝ)) / (2 * j + 1 : ℝ) := by
        push_cast; field_simp; ring
      have heq2 : 1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ) =
          ((2 * j + 1 : ℝ) + (L : ℝ)) / (2 * j + 1 : ℝ) := by
        push_cast; field_simp
      rw [heq, heq2, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h2 : (((2 * j + 2 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ≤
        (((2 * j + 3 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast; linarith
    have hpos_a : 0 ≤ 1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hpos_b : 0 ≤ 1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ) := by positivity
    calc (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2
        = (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) *
          ((((2 * j + 2 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hpos_a
      _ ≤ (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) *
          ((((2 * j + 3 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hpos_a
          exact mul_le_mul_of_nonneg_right h2 hpos_b
      _ = (((2 * j + 3 : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) *
          ((1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) * (1 + (L : ℝ) / ((2 * j + 2 : ℕ) : ℝ))) := by ring
  have hprod_le : ∏ j ∈ Finset.range m, (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 ≤
      (2 * m + 1 : ℝ) * ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    rw [hpair, ← htel, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro j _; positivity
    · intro j _; exact hterm j
  have h2m1_le : (2 * m + 1 : ℝ) ≤ (q : ℝ) + 1 := by
    have : 2 * m ≤ q := by omega
    have : (2 * m : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hnn_full : 0 ≤ ∏ j ∈ Finset.range q, (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hnn_2m : 0 ≤ ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  calc ∏ j ∈ Finset.range m, (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2
      ≤ (2 * m + 1 : ℝ) * ∏ j ∈ Finset.range (2 * m), (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) := hprod_le
    _ ≤ ((q : ℝ) + 1) * ∏ j ∈ Finset.range q, (1 + (L : ℝ) / ((j + 1 : ℕ) : ℝ)) :=
        mul_le_mul h2m1_le h2m_le hnn_2m (by positivity)

/-- Parity in a consecutive run `[a, n] ⊆ rootSet r`: any two elements of `[a, n]` with the
    same parity modulo 2 belong to the same half (`oddRoots` or `evenRoots`). -/
lemma run_same_parity {n d : ℕ} {r : Fin d → ℕ} (hr_mono : StrictMono r)
    {a : ℕ} (hrun : ∀ x, a ≤ x → x ≤ n → x ∈ rootSet r)
    {x y : ℕ} (hx : a ≤ x ∧ x ≤ n) (hy : a ≤ y ∧ y ≤ n) (hpar : x % 2 = y % 2) :
    x ∈ oddRoots r ↔ y ∈ oddRoots r := by
  -- Prove by induction on |x - y| / 2 using consecutive_root_parity twice
  have hstep : ∀ z, a ≤ z → z + 2 ≤ n → (z ∈ oddRoots r ↔ z + 2 ∈ oddRoots r) := by
    intro z hz1 hz2
    have h0 := hrun z hz1 (by omega)
    have h1 := hrun (z + 1) (by omega) (by omega)
    have h2 := hrun (z + 2) (by omega) hz2
    constructor
    · intro hodd
      have h1_ev : z + 1 ∈ evenRoots r := (consecutive_root_parity hr_mono h0 h1).2 hodd
      exact (consecutive_root_parity hr_mono h1 h2).1 h1_ev
    · intro hodd2
      by_contra hnot
      have h0_ev : z ∈ evenRoots r := by
        rw [← oddRoots_union_evenRoots r] at h0
        exact (Finset.mem_union.mp h0).resolve_left hnot
      have h1_odd : z + 1 ∈ oddRoots r := (consecutive_root_parity hr_mono h0 h1).1 h0_ev
      have h2_ev : z + 2 ∈ evenRoots r := (consecutive_root_parity hr_mono h1 h2).2 h1_odd
      exact Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono) hodd2 h2_ev
  have hwalk : ∀ m z, a ≤ z → z + 2 * m ≤ n → (z ∈ oddRoots r ↔ z + 2 * m ∈ oddRoots r) := by
    intro m
    induction m with
    | zero => intro z _ _; simp
    | succ m ih =>
      intro z hz1 hz2
      have h1 := ih z hz1 (by omega)
      have h2 := hstep (z + 2 * m) (by omega) (by omega)
      rw [show z + 2 * (m + 1) = z + 2 * m + 2 by omega]
      exact h1.trans h2
  by_cases hle : x ≤ y
  · have hm : y = x + 2 * ((y - x) / 2) := by omega
    rw [hm]; exact hwalk ((y - x) / 2) x hx.1 (by omega)
  · have hm : x = y + 2 * ((x - y) / 2) := by omega
    rw [hm]; exact (hwalk ((x - y) / 2) y hy.1 (by omega)).symm

/-- Inside-run product comparison for a terminal block `[a, n]`:
    for `k ∈ {n - 1, n} ∩ evenRoots r` and `q = a - 1`,
    `∏_{x ∈ sIn} |k - x| ≤ ∏_{x ∈ sIn} |q - x|`. -/
lemma terminal_inside_prod_le {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {a k : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) (hkn : k = n ∨ k + 1 = n)
    (hk_ev : k ∈ evenRoots r)
    (hrun : ∀ x, a ≤ x → x ≤ n → x ∈ rootSet r) :
    let q := a - 1
    let sIn := (oddRoots r).filter (fun x => q < x)
    ∏ x ∈ sIn, |(k : ℝ) - (x : ℝ)| ≤ ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| := by
  intro q sIn
  have hmem_sIn : ∀ x, x ∈ sIn ↔ (a ≤ x ∧ x ≤ n ∧ x ∈ oddRoots r) := by
    intro x
    simp only [sIn, Finset.mem_filter]
    constructor
    · rintro ⟨hx_odd, hqx⟩
      rcases Finset.mem_image.mp (oddRoots_subset_rootSet r hx_odd) with ⟨i, _, rfl⟩
      exact ⟨by omega, (hr_mem i).2, hx_odd⟩
    · rintro ⟨hax, _, hx_odd⟩
      exact ⟨hx_odd, by omega⟩
  have hk_not_odd : k ∉ oddRoots r := fun h =>
    Finset.disjoint_left.mp (disjoint_oddRoots_evenRoots hr_mono) h hk_ev
  -- Every x ∈ sIn has opposite parity to k
  have hx_par : ∀ x ∈ sIn, x % 2 ≠ k % 2 := by
    intro x hx hpar
    have hxm := (hmem_sIn x).mp hx
    have hiff := run_same_parity hr_mono hrun ⟨hxm.1, hxm.2.1⟩ ⟨hak, by omega⟩ hpar
    exact hk_not_odd (hiff.mp hxm.2.2)
  rcases hkn with hkn0 | hkn1
  · -- Case 1: k = n
    rw [hkn0]
    by_cases ha_odd : a ∈ oddRoots r
    · -- sIn = {a, a+2, ..., n-1}, bijection φ(x) = a + (n - 1) - x
      let φ : ℕ → ℕ := fun x => a + n - 1 - x
      have hbij : ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| = ∏ x ∈ sIn, |(q : ℝ) - (φ x : ℝ)| := by
        symm
        apply Finset.prod_bij (fun x _ => φ x)
        · intro x hx
          have hxm := (hmem_sIn x).mp hx
          have hpx := hx_par x hx
          have hpa := hx_par a ((hmem_sIn a).mpr ⟨le_refl _, by omega, ha_odd⟩)
          have hφ_bounds : a ≤ φ x ∧ φ x ≤ n := by dsimp only [φ]; omega
          have hφ_par : (φ x) % 2 = a % 2 := by dsimp only [φ]; omega
          exact (hmem_sIn (φ x)).mpr ⟨hφ_bounds.1, hφ_bounds.2,
            (run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ hφ_bounds hφ_par.symm).mp ha_odd⟩
        · intro x hx y hy h
          have hxm := (hmem_sIn x).mp hx
          have hym := (hmem_sIn y).mp hy
          have hpx := hx_par x hx
          have hpy := hx_par y hy
          dsimp only [φ] at h; omega
        · intro y hy
          have hym := (hmem_sIn y).mp hy
          have hpy := hx_par y hy
          have hpa := hx_par a ((hmem_sIn a).mpr ⟨le_refl _, by omega, ha_odd⟩)
          refine ⟨φ y, ?_, by dsimp only [φ]; omega⟩
          have hφ_bounds : a ≤ φ y ∧ φ y ≤ n := by dsimp only [φ]; omega
          have hφ_par : (φ y) % 2 = a % 2 := by dsimp only [φ]; omega
          exact (hmem_sIn (φ y)).mpr ⟨hφ_bounds.1, hφ_bounds.2,
            (run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ hφ_bounds hφ_par.symm).mp ha_odd⟩
        · intro x _; rfl
      rw [hbij]
      apply Finset.prod_le_prod
      · intro x _; exact abs_nonneg _
      · intro x hx
        have hxm := (hmem_sIn x).mp hx
        have hpx := hx_par x hx
        have h1 : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxm.2.1
        have hqφ : q ≤ φ x := by dsimp only [φ]; omega
        have h2 : (q : ℝ) ≤ (φ x : ℝ) := by exact_mod_cast hqφ
        rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
        have heq : φ x - q = n - x := by dsimp only [φ]; omega
        have : (φ x : ℝ) - (q : ℝ) = (n : ℝ) - (x : ℝ) := by
          rw [← Nat.cast_sub hqφ, ← Nat.cast_sub hxm.2.1, heq]
        linarith
    · -- a ∉ oddRoots r, so sIn = {a+1, a+3, ..., n-1}, bijection φ(x) = a + n - x
      let φ : ℕ → ℕ := fun x => a + n - x
      have hbij : ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| = ∏ x ∈ sIn, |(q : ℝ) - (φ x : ℝ)| := by
        symm
        apply Finset.prod_bij (fun x _ => φ x)
        · intro x hx
          have hxm := (hmem_sIn x).mp hx
          have hpx := hx_par x hx
          have hax : a < x := by
            rcases lt_or_eq_of_le hxm.1 with hlt | rfl
            · exact hlt
            · exact absurd hxm.2.2 ha_odd
          have hφ_bounds : a ≤ φ x ∧ φ x ≤ n := by dsimp only [φ]; omega
          have hpa_eq : a % 2 = n % 2 := by
            by_contra hne
            have hpar : a % 2 = x % 2 := by omega
            have h1 := run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ ⟨hxm.1, hxm.2.1⟩ hpar
            exact ha_odd (h1.mpr hxm.2.2)
          have hφ_par : (φ x) % 2 = x % 2 := by dsimp only [φ]; omega
          exact (hmem_sIn (φ x)).mpr ⟨hφ_bounds.1, hφ_bounds.2,
            (run_same_parity hr_mono hrun ⟨hxm.1, hxm.2.1⟩ hφ_bounds hφ_par.symm).mp hxm.2.2⟩
        · intro x hx y hy h
          have hxm := (hmem_sIn x).mp hx
          have hym := (hmem_sIn y).mp hy
          dsimp only [φ] at h; omega
        · intro y hy
          have hym := (hmem_sIn y).mp hy
          have hpy := hx_par y hy
          have hay : a < y := by
            rcases lt_or_eq_of_le hym.1 with hlt | rfl
            · exact hlt
            · exact absurd hym.2.2 ha_odd
          have hpa_eq : a % 2 = n % 2 := by
            by_contra hne
            have hpar : a % 2 = y % 2 := by omega
            have h1 := run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ ⟨hym.1, hym.2.1⟩ hpar
            exact ha_odd (h1.mpr hym.2.2)
          refine ⟨φ y, ?_, by dsimp only [φ]; omega⟩
          have hφ_bounds : a ≤ φ y ∧ φ y ≤ n := by dsimp only [φ]; omega
          have hφ_par : (φ y) % 2 = y % 2 := by dsimp only [φ]; omega
          exact (hmem_sIn (φ y)).mpr ⟨hφ_bounds.1, hφ_bounds.2,
            (run_same_parity hr_mono hrun ⟨hym.1, hym.2.1⟩ hφ_bounds hφ_par.symm).mp hym.2.2⟩
        · intro x _; rfl
      rw [hbij]
      apply Finset.prod_le_prod
      · intro x _; exact abs_nonneg _
      · intro x hx
        have hxm := (hmem_sIn x).mp hx
        have hax : a < x := by
          rcases lt_or_eq_of_le hxm.1 with hlt | rfl
          · exact hlt
          · exact absurd hxm.2.2 ha_odd
        have h1 : (x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hxm.2.1
        have hqφ : q ≤ φ x := by dsimp only [φ]; omega
        have h2 : (q : ℝ) ≤ (φ x : ℝ) := by exact_mod_cast hqφ
        rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
        have hle : n - x ≤ φ x - q := by dsimp only [φ]; omega
        have : (n : ℝ) - (x : ℝ) ≤ (φ x : ℝ) - (q : ℝ) := by
          rw [← Nat.cast_sub hxm.2.1, ← Nat.cast_sub hqφ]
          exact_mod_cast hle
        exact this
  · -- Case 2: k + 1 = n (so n = k + 1 ∈ oddRoots r)
    have hn_odd : n ∈ oddRoots r := by
      have hk_R := evenRoots_subset_rootSet r hk_ev
      have hn_R := hrun n (by omega) (le_refl n)
      have := (consecutive_root_parity hr_mono hk_R (hkn1.symm ▸ hn_R)).1 hk_ev
      rwa [hkn1] at this
    by_cases ha_odd : a ∈ oddRoots r
    · -- sIn = {a, a+2, ..., k-1, n}, bijection φ(n) = a, φ(x) = a + n - x for x < n
      let φ : ℕ → ℕ := fun x => if x = n then a else a + n - x
      have hpa : a % 2 = n % 2 := by
        have h1 := hx_par a ((hmem_sIn a).mpr ⟨le_refl _, by omega, ha_odd⟩)
        omega
      have hbij : ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| = ∏ x ∈ sIn, |(q : ℝ) - (φ x : ℝ)| := by
        symm
        apply Finset.prod_bij (fun x _ => φ x)
        · intro x hx
          have hxm := (hmem_sIn x).mp hx
          have hpx := hx_par x hx
          by_cases hxn : x = n
          · simp only [φ, hxn, ↓reduceIte]
            exact (hmem_sIn a).mpr ⟨le_refl _, by omega, ha_odd⟩
          · simp only [φ, hxn, ↓reduceIte]
            have hφ_bounds : a ≤ a + n - x ∧ a + n - x ≤ n := by omega
            have hφ_par : (a + n - x) % 2 = a % 2 := by omega
            exact (hmem_sIn _).mpr ⟨hφ_bounds.1, hφ_bounds.2,
              (run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ hφ_bounds hφ_par.symm).mp ha_odd⟩
        · intro x hx y hy h
          have hxm := (hmem_sIn x).mp hx
          have hym := (hmem_sIn y).mp hy
          have hpx := hx_par x hx
          have hpy := hx_par y hy
          by_cases hxn : x = n <;> by_cases hyn : y = n
          · omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
        · intro y hy
          have hym := (hmem_sIn y).mp hy
          have hpy := hx_par y hy
          by_cases hya : y = a
          · refine ⟨n, (hmem_sIn n).mpr ⟨by omega, le_refl _, hn_odd⟩, ?_⟩
            simp [φ, hya]
          · refine ⟨a + n - y, ?_, ?_⟩
            · have hbounds : a ≤ a + n - y ∧ a + n - y ≤ n := by omega
              have hpar : (a + n - y) % 2 = a % 2 := by omega
              exact (hmem_sIn _).mpr ⟨hbounds.1, hbounds.2,
                (run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ hbounds hpar.symm).mp ha_odd⟩
            · have hne : a + n - y ≠ n := by omega
              simp only [φ, hne, ↓reduceIte]; omega
        · intro x _; rfl
      rw [hbij]
      apply Finset.prod_le_prod
      · intro x _; exact abs_nonneg _
      · intro x hx
        have hxm := (hmem_sIn x).mp hx
        have hpx := hx_par x hx
        by_cases hxn : x = n
        · rw [hxn]
          simp only [φ, ↓reduceIte]
          have h1 : (k : ℝ) - (n : ℝ) = -1 := by
            have : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn1.symm
            linarith
          have h2 : (q : ℝ) - (a : ℝ) = -1 := by
            have : (a : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (show a = q + 1 by omega)
            linarith
          rw [h1, h2]
        · simp only [φ, hxn, ↓reduceIte]
          have hxk : x < k := by omega
          have h1 : (x : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hxk
          have h2 : (q : ℝ) ≤ ((a + n - x : ℕ) : ℝ) := by exact_mod_cast (show q ≤ a + n - x by omega)
          rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
          have hle : k - x ≤ (a + n - x) - q := by omega
          rw [← Nat.cast_sub (le_of_lt hxk), ← Nat.cast_sub (show q ≤ a + n - x by omega)]
          exact_mod_cast hle
    · -- a ∉ oddRoots r, so sIn = {a+1, a+3, ..., k-1, n}, bijection φ(n) = a+1, φ(x) = a + 1 + n - x
      let φ : ℕ → ℕ := fun x => if x = n then a + 1 else a + 1 + n - x
      have hpa_eq : a % 2 = k % 2 := by
        by_contra hne
        have hpar_an : a % 2 = n % 2 := by omega
        have h1 := run_same_parity hr_mono hrun ⟨le_refl _, by omega⟩ ⟨by omega, le_refl n⟩ hpar_an
        exact ha_odd (h1.mpr hn_odd)
      have ha1_odd : a + 1 ∈ oddRoots r := by
        have hpar_a1n : (a + 1) % 2 = n % 2 := by omega
        have h1 := run_same_parity hr_mono hrun ⟨by omega, by omega⟩ ⟨by omega, le_refl n⟩ hpar_a1n
        exact h1.mpr hn_odd
      have hbij : ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| = ∏ x ∈ sIn, |(q : ℝ) - (φ x : ℝ)| := by
        symm
        apply Finset.prod_bij (fun x _ => φ x)
        · intro x hx
          have hxm := (hmem_sIn x).mp hx
          have hpx := hx_par x hx
          have hax : a + 1 ≤ x := by
            rcases lt_or_eq_of_le hxm.1 with hlt | rfl
            · omega
            · exact absurd hxm.2.2 ha_odd
          by_cases hxn : x = n
          · simp only [φ, hxn, ↓reduceIte]
            exact (hmem_sIn (a + 1)).mpr ⟨by omega, by omega, ha1_odd⟩
          · simp only [φ, hxn, ↓reduceIte]
            have hφ_bounds : a ≤ a + 1 + n - x ∧ a + 1 + n - x ≤ n := by omega
            have hφ_par : (a + 1 + n - x) % 2 = n % 2 := by omega
            exact (hmem_sIn _).mpr ⟨hφ_bounds.1, hφ_bounds.2,
              (run_same_parity hr_mono hrun ⟨by omega, le_refl n⟩ hφ_bounds hφ_par.symm).mp hn_odd⟩
        · intro x hx y hy h
          have hxm := (hmem_sIn x).mp hx
          have hym := (hmem_sIn y).mp hy
          have hpx := hx_par x hx
          have hpy := hx_par y hy
          have hax : a + 1 ≤ x := by
            have hne : x ≠ a := fun h => ha_odd (h ▸ hxm.2.2); omega
          have hay : a + 1 ≤ y := by
            have hne : y ≠ a := fun h => ha_odd (h ▸ hym.2.2); omega
          by_cases hxn : x = n <;> by_cases hyn : y = n
          · omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
          · simp only [φ, hxn, hyn, ↓reduceIte] at h; omega
        · intro y hy
          have hym := (hmem_sIn y).mp hy
          have hpy := hx_par y hy
          have hay : a + 1 ≤ y := by
            have hne : y ≠ a := fun h => ha_odd (h ▸ hym.2.2); omega
          by_cases hya : y = a + 1
          · refine ⟨n, (hmem_sIn n).mpr ⟨by omega, le_refl _, hn_odd⟩, ?_⟩
            simp [φ, hya]
          · refine ⟨a + 1 + n - y, ?_, ?_⟩
            · have hbounds : a ≤ a + 1 + n - y ∧ a + 1 + n - y ≤ n := by omega
              have hpar : (a + 1 + n - y) % 2 = n % 2 := by omega
              exact (hmem_sIn _).mpr ⟨hbounds.1, hbounds.2,
                (run_same_parity hr_mono hrun ⟨by omega, le_refl n⟩ hbounds hpar.symm).mp hn_odd⟩
            · have hne : a + 1 + n - y ≠ n := by omega
              simp only [φ, hne, ↓reduceIte]; omega
        · intro x _; rfl
      rw [hbij]
      apply Finset.prod_le_prod
      · intro x _; exact abs_nonneg _
      · intro x hx
        have hxm := (hmem_sIn x).mp hx
        have hpx := hx_par x hx
        have hax : a + 1 ≤ x := by
          have hne : x ≠ a := fun h => ha_odd (h ▸ hxm.2.2); omega
        by_cases hxn : x = n
        · rw [hxn]
          simp only [φ, ↓reduceIte]
          have h1 : |(k : ℝ) - (n : ℝ)| = 1 := by
            have : (n : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hkn1.symm
            rw [show (k : ℝ) - (n : ℝ) = -1 by linarith]; norm_num
          have h2 : |(q : ℝ) - ((a + 1 : ℕ) : ℝ)| = 2 := by
            have : ((a + 1 : ℕ) : ℝ) = (q : ℝ) + 2 := by
              have : a + 1 = q + 2 := by omega
              exact_mod_cast this
            rw [show (q : ℝ) - ((a + 1 : ℕ) : ℝ) = -2 by linarith]; norm_num
          linarith
        · simp only [φ, hxn, ↓reduceIte]
          have hxk : x < k := by omega
          have h1 : (x : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hxk
          have h2 : (q : ℝ) ≤ ((a + 1 + n - x : ℕ) : ℝ) := by
            exact_mod_cast (show q ≤ a + 1 + n - x by omega)
          rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
          have hle : k - x ≤ (a + 1 + n - x) - q := by omega
          rw [← Nat.cast_sub (le_of_lt hxk), ← Nat.cast_sub (show q ≤ a + 1 + n - x by omega)]
          exact_mod_cast hle

set_option maxHeartbeats 400000 in
/-- Terminal root-block bound (Section 5, after Eq. 8):
    for a terminal `P₂`-root `k ∈ {n - 1, n}` in `[a, n]` with `q = a - 1 ∉ rootSet r`,
    `W_k P₁(k)^2 ≤ (n + 2)^3 * W_q P₁(q)^2`. -/
theorem terminal_block_bound {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {a k : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) (hkn : k = n ∨ k + 1 = n)
    (hk_ev : k ∈ evenRoots r) (hq_not : a - 1 ∉ rootSet r)
    (hrun : ∀ x, a ≤ x → x ≤ n → x ∈ rootSet r) :
    W n k * ((polyOfRoots (oddRoots r)).eval (k : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2) ^ 3 * (W n (a - 1) * ((polyOfRoots (oddRoots r)).eval ((a - 1 : ℕ) : ℝ)) ^ 2) := by
  let q := a - 1
  let L := n - q
  let P1 := polyOfRoots (oddRoots r)
  have hq_le_n : q ≤ n := by omega
  have hqL : q + L = n := by omega
  have hq_not_odd : q ∉ oddRoots r := fun h => hq_not (oddRoots_subset_rootSet r h)
  have hP1q_ne : P1.eval (q : ℝ) ≠ 0 := by
    rw [eval_polyOfRoots, Finset.prod_ne_zero_iff]
    intro x hx heq
    have hx_pos : (0 : ℝ) < x := by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact_mod_cast (hr_mem i).1
    have : (q : ℝ) / (x : ℝ) = 1 := by linarith
    have : (q : ℝ) = (x : ℝ) := (div_eq_one_iff_eq (ne_of_gt hx_pos)).mp this
    have : q = x := by exact_mod_cast this
    subst this; exact hq_not_odd hx
  -- Split oddRoots r into sIn (q < x) and sOut (x < q)
  let sIn := (oddRoots r).filter (fun x => q < x)
  let sOut := (oddRoots r).filter (fun x => x < q)
  have hpart : oddRoots r = sIn ∪ sOut := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, sIn, sOut]
    constructor
    · intro hx
      have hne : x ≠ q := fun h => hq_not_odd (h ▸ hx)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint sIn sOut := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter, sIn, sOut] at h1 h2; omega
  -- Rewrite |P1(k)| / |P1(q)| as product of distance ratios
  have hratio_eq : |P1.eval (k : ℝ)| / |P1.eval (q : ℝ)| =
      (∏ x ∈ sIn, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|)) *
      (∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|)) := by
    simp only [P1, eval_polyOfRoots, Finset.abs_prod, ← Finset.prod_div_distrib]
    rw [hpart, Finset.prod_union hdisj]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro x hx
    all_goals
      have hx_odd : x ∈ oddRoots r := (Finset.mem_filter.mp hx).1
      have hx_pos : (0 : ℝ) < x := by
        rcases Finset.mem_image.mp hx_odd with ⟨i, _, rfl⟩
        exact_mod_cast (hr_mem i).1
      have h1 : 1 - (k : ℝ) / (x : ℝ) = ((x : ℝ) - (k : ℝ)) / (x : ℝ) := by field_simp
      have h2 : 1 - (q : ℝ) / (x : ℝ) = ((x : ℝ) - (q : ℝ)) / (x : ℝ) := by field_simp
      rw [h1, h2, abs_div, abs_div, abs_of_pos hx_pos,
        abs_sub_comm (x : ℝ) (k : ℝ), abs_sub_comm (x : ℝ) (q : ℝ)]
      field_simp
  -- Inside product ≤ 1
  have hIn_le : ∏ x ∈ sIn, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) ≤ 1 := by
    rw [Finset.prod_div_distrib]
    have hden_pos : 0 < ∏ x ∈ sIn, |(q : ℝ) - (x : ℝ)| := by
      apply Finset.prod_pos; intro x hx
      have hlt : q < x := (Finset.mem_filter.mp hx).2
      exact abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast ne_of_lt hlt))
    rw [div_le_one hden_pos]
    exact terminal_inside_prod_le hr_mono hr_mem ha1 hak hkn hk_ev hrun
  -- External squared product ≤ (q + 1) * C(n, q)
  have hOut_sq : (∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|)) ^ 2 ≤
      ((q : ℝ) + 1) * (Nat.choose n q : ℝ) := by
    -- First bound each factor by 1 + L / (q - x)
    have hstep1 : ∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) ≤
        ∏ x ∈ sOut, (1 + (L : ℝ) / ((q - x : ℕ) : ℝ)) := by
      apply Finset.prod_le_prod
      · intro x _; exact div_nonneg (abs_nonneg _) (abs_nonneg _)
      · intro x hx
        have hlt : x < q := (Finset.mem_filter.mp hx).2
        have hqx_pos : (0 : ℝ) < (q - x : ℕ) := by exact_mod_cast (show 0 < q - x by omega)
        have h1 : |(q : ℝ) - (x : ℝ)| = ((q - x : ℕ) : ℝ) := by
          rw [← Nat.cast_sub (le_of_lt hlt), abs_of_pos hqx_pos]
        have h2 : |(k : ℝ) - (x : ℝ)| ≤ ((q - x : ℕ) : ℝ) + (L : ℝ) := by
          have hxk : x ≤ k := by omega
          rw [← Nat.cast_sub hxk, abs_of_nonneg (Nat.cast_nonneg _)]
          have : k - x ≤ (q - x) + L := by omega
          exact_mod_cast this
        rw [h1, div_le_iff₀ hqx_pos]
        have : (1 + (L : ℝ) / ((q - x : ℕ) : ℝ)) * ((q - x : ℕ) : ℝ) = ((q - x : ℕ) : ℝ) + (L : ℝ) := by
          field_simp
        linarith
    -- Map sOut to distances D = sOut.image (q - ·) ⊆ [1, q - 1] with separation ≥ 2
    let Dist := sOut.image (fun x => q - x)
    have hDist_eq : ∏ x ∈ sOut, (1 + (L : ℝ) / ((q - x : ℕ) : ℝ)) =
        ∏ u ∈ Dist, (1 + (L : ℝ) / (u : ℝ)) := by
      symm
      rw [Finset.prod_image]
      · intro x hx y hy h
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        omega
    -- Compare sorted distances in Dist with 2*j + 1
    let p := Dist.card
    let e := Dist.orderIsoOfFin rfl
    have hDist_ge_odd : ∀ j : Fin p, 2 * j.val + 1 ≤ (e j).val := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        have hmem := (e ⟨0, hj⟩).property
        rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
        have hlt := (Finset.mem_filter.mp hx).2
        simp only [Fin.val_mk]; omega
      | succ j ih =>
        have hprev := ih (by omega)
        have hlt : (e ⟨j, by omega⟩).val < (e ⟨j + 1, hj⟩).val :=
          e.strictMono (by simp [Fin.lt_def])
        rcases Finset.mem_image.mp (e ⟨j, by omega⟩).property with ⟨x, hx, hx_eq⟩
        rcases Finset.mem_image.mp (e ⟨j + 1, hj⟩).property with ⟨y, hy, hy_eq⟩
        rcases Finset.mem_filter.mp hx with ⟨hxR, hx_lt⟩
        rcases Finset.mem_filter.mp hy with ⟨hyR, hy_lt⟩
        have hyx : y < x := by omega
        have hgap := oddRoots_sep hr_mono hyR hxR hyx
        simp only [Fin.val_mk] at hprev ⊢; omega
    have hp_le : p ≤ q / 2 := by
      by_cases hp0 : p = 0
      · omega
      · have hlast := hDist_ge_odd ⟨p - 1, Nat.sub_lt (Nat.pos_of_ne_zero hp0) one_pos⟩
        rcases Finset.mem_image.mp (e ⟨p - 1, Nat.sub_lt (Nat.pos_of_ne_zero hp0) one_pos⟩).property with
          ⟨x, hx, hx_eq⟩
        rcases Finset.mem_filter.mp hx with ⟨hxR, hx_lt⟩
        rcases Finset.mem_image.mp (oddRoots_subset_rootSet r hxR) with ⟨i, _, rfl⟩
        have h1 := (hr_mem i).1
        simp only [Fin.val_mk] at hlast
        omega
    have hDist_le_odd : ∏ u ∈ Dist, (1 + (L : ℝ) / (u : ℝ)) ≤
        ∏ j ∈ Finset.range (q / 2), (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
      have hprod_e : ∏ u ∈ Dist, (1 + (L : ℝ) / (u : ℝ)) =
          ∏ j : Fin p, (1 + (L : ℝ) / (((e j).val : ℝ))) := by
        rw [← Finset.prod_attach Dist (fun u => 1 + (L : ℝ) / (u : ℝ))]
        exact (Equiv.prod_comp e.toEquiv (fun u : Dist => 1 + (L : ℝ) / (u.val : ℝ))).symm
      rw [hprod_e]
      have hcmp : ∏ j : Fin p, (1 + (L : ℝ) / (((e j).val : ℝ))) ≤
          ∏ j ∈ Finset.range p, (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
        rw [← Fin.prod_univ_eq_prod_range (fun j => 1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) p]
        apply Finset.prod_le_prod
        · intro j _; positivity
        · intro j _
          have hge : ((2 * j.val + 1 : ℕ) : ℝ) ≤ ((e j).val : ℝ) := by exact_mod_cast hDist_ge_odd j
          have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) L) (by positivity) hge
          linarith
      refine le_trans hcmp ?_
      have hsub : Finset.range p ⊆ Finset.range (q / 2) := Finset.range_mono hp_le
      rw [← Finset.prod_sdiff hsub]
      have hge1 : 1 ≤ ∏ j ∈ Finset.range (q / 2) \ Finset.range p, (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
        apply prod_ge_one; intro j _
        have : (0 : ℝ) ≤ (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hnn : 0 ≤ ∏ j ∈ Finset.range p, (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) :=
        Finset.prod_nonneg (fun _ _ => by positivity)
      nlinarith
    have hOut_le : ∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) ≤
        ∏ j ∈ Finset.range (q / 2), (1 + (L : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) :=
      le_trans hstep1 (by rw [hDist_eq]; exact hDist_le_odd)
    have hOut_nn : 0 ≤ ∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) :=
      Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsq := mul_le_mul hOut_le hOut_le hOut_nn (Finset.prod_nonneg (fun _ _ => by positivity))
    rw [← sq, ← sq] at hsq
    conv_rhs at hsq => rw [← Finset.prod_pow]
    refine le_trans hsq ?_
    have h8 := prod_odd_sq_le_choose L q
    rwa [hqL] at h8
  -- Combine inside ≤ 1 and outside^2 ≤ (q + 1) * C(n, q)
  have hP1q_pos : 0 < |P1.eval (q : ℝ)| := abs_pos.mpr hP1q_ne
  have hP1_ratio_le : |P1.eval (k : ℝ)| / |P1.eval (q : ℝ)| ≤
      ∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) := by
    rw [hratio_eq]
    have hOut_nn : 0 ≤ ∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|) :=
      Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
    calc (∏ x ∈ sIn, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|)) *
          (∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|))
        ≤ 1 * (∏ x ∈ sOut, (|(k : ℝ) - (x : ℝ)| / |(q : ℝ) - (x : ℝ)|)) :=
          mul_le_mul_of_nonneg_right hIn_le hOut_nn
      _ = _ := one_mul _
  have hP1_sq_ratio : (P1.eval (k : ℝ)) ^ 2 / (P1.eval (q : ℝ)) ^ 2 ≤
      ((q : ℝ) + 1) * (Nat.choose n q : ℝ) := by
    have hnn1 : 0 ≤ |P1.eval (k : ℝ)| / |P1.eval (q : ℝ)| := div_nonneg (abs_nonneg _) (le_of_lt hP1q_pos)
    have hsq := mul_le_mul hP1_ratio_le hP1_ratio_le hnn1
      (Finset.prod_nonneg (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _)))
    rw [← sq, ← sq, div_pow, sq_abs, sq_abs] at hsq
    exact le_trans hsq hOut_sq
  have hP1_sq : (P1.eval (k : ℝ)) ^ 2 ≤
      ((q : ℝ) + 1) * (Nat.choose n q : ℝ) * (P1.eval (q : ℝ)) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_ne_zero hP1q_ne)).mp hP1_sq_ratio
  -- Bound W n k ≤ (n + 1)^2 for k ∈ {n - 1, n}
  have hWk_le : W n k ≤ ((n : ℝ) + 1) ^ 2 := by
    unfold W
    rcases hkn with hkn0 | hkn1
    · rw [hkn0, Nat.choose_succ_self_right]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      push_cast; nlinarith
    · have hk_eq : n + 1 - k = 2 := by omega
      rw [← Nat.choose_symm (by omega : k ≤ n + 1), hk_eq, Nat.choose_two_right]
      have hle : (n + 1) * n / 2 ≤ (n + 1) ^ 2 := by
        calc (n + 1) * n / 2 ≤ (n + 1) * n := Nat.div_le_self _ _
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.le_succ n)
          _ = (n + 1) ^ 2 := by ring
      exact_mod_cast hle
  have hC_le_W : (Nat.choose n q : ℝ) ≤ W n q := w_le_W n q
  have hq1_le : (q : ℝ) + 1 ≤ (n : ℝ) + 2 := by
    have : (q : ℝ) ≤ n := by exact_mod_cast hq_le_n
    linarith
  have hprod_n : ((n : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ≤ ((n : ℝ) + 2) ^ 3 := by
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    nlinarith
  have hWk_nn : 0 ≤ W n k := le_of_lt (W_pos (by omega))
  calc W n k * (P1.eval (k : ℝ)) ^ 2
      ≤ W n k * (((q : ℝ) + 1) * (Nat.choose n q : ℝ) * (P1.eval (q : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hP1_sq hWk_nn
    _ ≤ ((n : ℝ) + 1) ^ 2 * (((q : ℝ) + 1) * W n q * (P1.eval (q : ℝ)) ^ 2) := by
        have hinner : ((q : ℝ) + 1) * (Nat.choose n q : ℝ) * (P1.eval (q : ℝ)) ^ 2 ≤
            ((q : ℝ) + 1) * W n q * (P1.eval (q : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hC_le_W (by positivity)
        exact mul_le_mul hWk_le hinner (by positivity) (by positivity)
    _ = (((n : ℝ) + 1) ^ 2 * ((q : ℝ) + 1)) * (W n q * (P1.eval (q : ℝ)) ^ 2) := by ring
    _ ≤ ((n : ℝ) + 2) ^ 3 * (W n q * (P1.eval (q : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_n (mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _))

/-- Combined Section 4 + Section 5 theorem:
    for EVERY `P₂`-root `k₀ ∈ evenRoots r`, there exists a nonroot `q ≤ n`, `q ∉ rootSet r`
    such that `W k₀ P₁(k₀)^2 ≤ (n + 2)^10 * W q P₁(q)^2`. -/
theorem every_even_root_bounded_by_nonroot {n d : ℕ} {r : Fin d → ℕ}
    (hr_mono : StrictMono r) (hr_mem : ∀ i, 1 ≤ r i ∧ r i ≤ n)
    {k₀ : ℕ} (hk₀ : k₀ ∈ evenRoots r) :
    ∃ q ≤ n, q ∉ rootSet r ∧
      W n k₀ * ((polyOfRoots (oddRoots r)).eval (k₀ : ℝ)) ^ 2 ≤
        ((n : ℝ) + 2) ^ 10 * (W n q * ((polyOfRoots (oddRoots r)).eval (q : ℝ)) ^ 2) := by
  obtain ⟨k, hk_ev, hk_ge, hcase⟩ := root_block_transport hr_mono hr_mem hk₀
  have hk_le_n : k ≤ n := by
    rcases Finset.mem_image.mp (evenRoots_subset_rootSet r hk_ev) with ⟨i, _, rfl⟩
    exact (hr_mem i).2
  rcases hcase with ⟨q, hq_le, hq_not, h1, h2⟩ | ⟨a, ha1, hak, hkn, hq_not, hrun⟩
  · refine ⟨q, hq_le, hq_not, le_trans hk_ge ?_⟩
    exact endpoint_dist_le_two_bound hr_mem hk_le_n hq_le hq_not h1 h2
  · refine ⟨a - 1, by omega, hq_not, le_trans hk_ge ?_⟩
    have hterm := terminal_block_bound hr_mono hr_mem ha1 hak hkn hk_ev hq_not hrun
    refine le_trans hterm ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt (W_pos (by omega))) (sq_nonneg _))
    have hn2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact pow_le_pow_right₀ hn2 (by norm_num)

end R274
