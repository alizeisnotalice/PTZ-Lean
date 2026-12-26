import R427.ActualTemplates

/-! Actual selected contour rings. Direct monomial dominance also supplies
the zero-free gaps, avoiding a separate polynomial root-counting assumption. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators
noncomputable section

lemma coeff_one_eq : coeff 1 = Real.exp (-Lval/2) := by simp [coeff]

lemma coeff_one_le_one : coeff 1 ≤ 1 := by
  rw [coeff_one_eq]; exact Real.exp_le_one_iff.mpr (by norm_num [Lval])

lemma exp_neg25_small : Real.exp (-Lval/4) ≤ 1e-5 := by
  have h := exp_neg_nat_le_half_pow 25
  norm_num [Lval] at *
  exact h.trans (by norm_num)

lemma template_cell_future_ge_three {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) :
    ∑ i ∈ (range (N+1)).filter (fun i => j+3 ≤ i),
      modT N R i t / modT N R j t ≤ coeff 1 * 1e-5 := by
  let S := (range (N+1)).filter (fun i => j+3 ≤ i)
  by_cases hj : j < N
  · have hpoint : ∀ i ∈ S, modT N R i t / modT N R j t ≤
        coeff 1 * ((1/2:ℝ)^49 * (1/2:ℝ)^(i-j-3)) := by
      intro i hi
      have hij : j+3 ≤ i := (mem_filter.mp hi).2
      let q := i-j
      have hqi : j+q=i := by dsimp [q]; omega
      have hh := modT_future_ratio_le (q := q) hR hj (hc.2.2.2 hj) hc.2.1
      rw [hqi] at hh
      have hq : (q:ℝ) = 3 + ((i-j-3:ℕ):ℝ) := by
        exact_mod_cast (show q=3+(i-j-3) by dsimp [q]; omega)
      have hbound : -(q:ℝ)*Lval/2+0.51*Lval ≤ -Lval/2-((49+(i-j-3):ℕ):ℝ) := by
        rw [hq]; push_cast; norm_num [Lval]
        linarith [Nat.cast_nonneg (α:=ℝ) (i-j-3)]
      refine hh.trans ((Real.exp_le_exp.mpr hbound).trans ?_)
      rw [sub_eq_add_neg,Real.exp_add,coeff_one_eq]
      exact mul_le_mul_of_nonneg_left (by simpa [pow_add] using exp_neg_nat_le_half_pow (49+(i-j-3))) (Real.exp_pos _).le
    have hinj : Set.InjOn (fun i : ℕ => i-j-3) S := by
      intro a ha b hb h
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      dsimp at h
      omega
    refine (sum_le_sum hpoint).trans ?_
    rw [← mul_sum,← mul_sum,← sum_image hinj]
    have htotal : ∑ i ∈ S.image (fun i => i-j-3), (1/2:ℝ)^i ≤ 2 := by
      have hs := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).sum_le_tsum
        (S.image (fun i => i-j-3)) (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at hs
      norm_num at hs ⊢; exact hs
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left htotal (by positivity))).trans
      (by norm_num)) (coeff_pos 1).le
  · have he : S = ∅ := by ext i; simp [S]; omega
    change ∑ i ∈ S, _ ≤ _
    rw [he,sum_empty]; exact mul_nonneg (coeff_pos 1).le (by norm_num)

lemma sigma_le_coeff_one {ψ : MonotoneWeight} {N R : ℕ}
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    sigmaNR N R ≤ 1e-6 * coeff 1 := by
  have h := ψ.bounded (((N:ℝ)+3)*Lval) (mul_nonneg (by positivity) Lval_pos.le)
  have hdiv : ψ (((N:ℝ)+3)*Lval)/(1+ψ 0) ≤ 1 :=
    (div_le_one (by linarith [ψ.nonneg 0 le_rfl])).mpr (by linarith)
  rw [coeff_one_eq]
  exact hσ.trans (by
    have hh := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-Lval/2)).le
    nlinarith only [hh])

/-- Opposite-parity approximation of p2: actual odd monomial k dominates its
only possible neighbouring competitor; all other odd indices pay the two
strict tails at the relative e^{-50} scale. -/
lemma opposite_parity_error {N R j k : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hc : InTemplateCell N R j (-Real.log ‖z‖))
    (hje : Even j) (hk : Odd k) (hkN : k ≤ N) (hkadj : k+1=j ∨ j+1=k)
    (hσ : sigmaNR N R ≤ 1e-6*coeff 1)
    (hmain : coeff 1*modT N R j (-Real.log ‖z‖) ≤ modT N R k (-Real.log ‖z‖))
    (hother : ∀ i ≤ N, (i+1=j ∨ j+1=i) → i≠k →
      modT N R i (-Real.log ‖z‖) ≤ Real.exp (-Lval/4)*modT N R k (-Real.log ‖z‖)) :
    ‖polyP2 N R z-monomial N R k z‖ ≤ 0.01*‖monomial N R k z‖ := by
  let t := -Real.log ‖z‖
  let a := fun i => modT N R i t
  let A := (range (N+1)).filter Odd
  let S := A.erase k
  have hmem : k ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),hk⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => (modT_pos _ _ _ _).le
  have hsplit : ∀ i ∈ S, i ≤ N ∧ i≠k ∧ (i+2 ≤ j ∨ j+3 ≤ i ∨ (i+1=j ∨ j+1=i)) := by
    intro i hi
    have hn := ne_of_mem_erase hi
    have hm := mem_of_mem_erase hi
    obtain ⟨hiN,hio⟩ := mem_filter.mp hm
    have hiN' := mem_range.mp hiN
    rw [Nat.odd_iff] at hio
    rw [Nat.even_iff] at hje
    omega
  let old := S.filter (fun i => i+2 ≤ j)
  let V := S.filter (fun i => ¬ (i+2 ≤ j))
  let fut := V.filter (fun i => j+3 ≤ i)
  let near := V.filter (fun i => ¬ (j+3 ≤ i))
  have hold : ∑ i ∈ old,a i ≤ sigmaNR N R*a j := by
    have hh := (sum_le_sum_of_subset_of_nonneg
      (show old ⊆ (range (N+1)).filter (fun i => i+2 ≤ j) from
        fun i hi => mem_filter.mpr ⟨mem_range.mpr (by have := (hsplit i (mem_filter.mp hi).1).1; omega),(mem_filter.mp hi).2⟩)
      (f:=fun i => a i/a j) (fun i _ _ => div_nonneg (ha0 _) (ha0 _))).trans
        (template_cell_old_total hR hc)
    rw [← sum_div] at hh
    exact (div_le_iff₀ (modT_pos _ _ _ _)).mp hh
  have hfut : ∑ i ∈ fut,a i ≤ coeff 1*1e-5*a j := by
    have hh := (sum_le_sum_of_subset_of_nonneg
      (show fut ⊆ (range (N+1)).filter (fun i => j+3 ≤ i) from
        fun i hi => mem_filter.mpr ⟨mem_range.mpr (by have := (hsplit i (mem_filter.mp (mem_filter.mp hi).1).1).1; omega),(mem_filter.mp hi).2⟩)
      (f:=fun i => a i/a j) (fun i _ _ => div_nonneg (ha0 _) (ha0 _))).trans
        (template_cell_future_ge_three hR hc)
    rw [← sum_div] at hh
    exact (div_le_iff₀ (modT_pos _ _ _ _)).mp hh
  have hnear : ∑ i ∈ near,a i ≤ Real.exp (-Lval/4)*a k := by
    have hh : ∀ i ∈ near, i≤N ∧ i≠k ∧ (i+1=j ∨ j+1=i) := by
      intro i hi
      have hn1 := (mem_filter.mp hi).2
      have hn2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have h := hsplit i (mem_filter.mp (mem_filter.mp hi).1).1
      omega
    have hcard : near.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi l hl
      have hi' := hh i hi
      have hl' := hh l hl
      omega
    calc
      _ ≤ ∑ _i ∈ near, Real.exp (-Lval/4)*a k := sum_le_sum
        (fun i hi => hother i (hh i hi).1 (hh i hi).2.2 (hh i hi).2.1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (ha0 _)) (by exact_mod_cast hcard)
  have hsum : ∑ i ∈ S,a i ≤ 0.01*a k := by
    have oldErr := mul_le_mul_of_nonneg_right hσ (ha0 j)
    have hFE := exp_neg25_small
    have h1 := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤1e-6)
    have h2 := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤1e-5)
    have h3 := mul_le_mul_of_nonneg_right hFE (ha0 k)
    rw [← sum_filter_add_sum_filter_not S (fun i => i+2 ≤ j),
      ← sum_filter_add_sum_filter_not V (fun i => j+3 ≤ i)]
    change ∑ i ∈ old,a i + (∑ i ∈ fut,a i + ∑ i ∈ near,a i) ≤ _
    nlinarith only [hold,hfut,hnear,h1,h2,h3,oldErr,ha0 k]
  unfold polyP2
  change ‖(∑ i ∈ A,monomial N R i z)-monomial N R k z‖ ≤ _
  rw [← sum_erase_add A _ hmem,add_sub_cancel_right]
  exact (norm_sum_le _ _).trans (by simpa only [norm_monomial_eq_modT N R _ hz] using hsum)

lemma ring_diff_pos {N R j : ℕ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N) :
    0 < (expNat N R (j-1):ℝ)-expNat N R (j+1) := by
  have h1 := expNat_succ_lt hR hjN
  have h2 := expNat_succ_lt (N:=N) (R:=R) (i:=j-1) hR (by omega)
  rw [show j-1+1=j by omega] at h2
  exact sub_pos.mpr (by exact_mod_cast h1.trans h2)

lemma ringY_pos {N R j : ℕ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N) :
    0 < ringY N R j := div_pos Lval_pos (ring_diff_pos hR hj hjN)

lemma ring_times_order {N R j : ℕ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N) :
    0 < tMinus N R j ∧ tMinus N R j < tPlus N R j := by
  have h := ringY_pos hR hj hjN
  unfold tMinus tPlus
  constructor <;> linarith

lemma modT_right_adj_lower {N R j : ℕ} {t : ℝ} (hR : 2 ≤ R) (hj : j < N) (ht : 0 ≤ t) :
    coeff 1 * modT N R j t ≤ modT N R (j+1) t := by
  have hd : 0 ≤ (expNat N R j:ℝ)-expNat N R (j+1) :=
    sub_nonneg.mpr (by exact_mod_cast (expNat_succ_lt hR hj).le)
  have h : modT N R (j+1) t / modT N R j t =
      Real.exp (-Lval/2+((expNat N R j:ℝ)-expNat N R (j+1))*t) := by
    unfold modT
    rw [← Real.exp_sub]
    congr 1; push_cast; ring
  apply (le_div_iff₀ (modT_pos _ _ _ _)).mp
  rw [h,coeff_one_eq]
  exact Real.exp_le_exp.mpr (by linarith [mul_nonneg hd ht])

lemma modT_left_adj_lower {N R j : ℕ} {t : ℝ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N)
    (ht : t ≤ tMinus N R j) :
    coeff 1 * modT N R j t ≤ modT N R (j-1) t := by
  have hd := ring_diff_pos hR hj hjN
  have h1 : (expNat N R (j-1):ℝ)-expNat N R j ≤
      (expNat N R (j-1):ℝ)-expNat N R (j+1) := by
    have hh : (expNat N R (j+1):ℝ)≤expNat N R j := by exact_mod_cast (expNat_succ_lt hR hjN).le
    linarith
  have h2 : 0 ≤ (expNat N R (j-1):ℝ)-expNat N R j := by
    have hh := expNat_succ_lt (N:=N) (R:=R) (i:=j-1) hR (by omega)
    rw [show j-1+1=j by omega] at hh
    exact sub_nonneg.mpr (by exact_mod_cast hh.le)
  have hT : 0 < tMinus N R j := (ring_times_order hR hj hjN).1
  have hprod : ((expNat N R (j-1):ℝ)-expNat N R j)*t ≤ 3/4*Lval := by
    calc
      _ ≤ ((expNat N R (j-1):ℝ)-expNat N R j)*tMinus N R j :=
        mul_le_mul_of_nonneg_left ht h2
      _ ≤ ((expNat N R (j-1):ℝ)-expNat N R (j+1))*tMinus N R j :=
        mul_le_mul_of_nonneg_right h1 hT.le
      _ = _ := by unfold tMinus ringY; field_simp [ne_of_gt hd] <;> ring
  have hh := modT_adj_ratio N R (j-1) t
  rw [show j-1+1=j by omega] at hh
  apply (le_div_iff₀ (modT_pos _ _ _ _)).mp
  rw [hh,coeff_one_eq]
  exact Real.exp_le_exp.mpr (by linarith [Lval_pos])

lemma modT_outer_competitor {N R j : ℕ} {t : ℝ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N)
    (ht : t ≤ tMinus N R j) :
    modT N R (j+1) t ≤ Real.exp (-Lval/4)*modT N R (j-1) t := by
  apply (div_le_iff₀ (modT_pos _ _ _ _)).mp
  rw [modT_jump_ratio N R j hj]
  apply Real.exp_le_exp.mpr
  have hd := ring_diff_pos hR hj hjN
  have hh := mul_le_mul_of_nonneg_left ht hd.le
  have hval : ((expNat N R (j-1):ℝ)-expNat N R (j+1))*tMinus N R j=3/4*Lval := by
    unfold tMinus ringY; field_simp [ne_of_gt hd] <;> ring
  linarith

lemma modT_inner_competitor {N R j : ℕ} {t : ℝ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N)
    (ht : tPlus N R j ≤ t) :
    modT N R (j-1) t ≤ Real.exp (-Lval/4)*modT N R (j+1) t := by
  have hd := ring_diff_pos hR hj hjN
  have hh := mul_le_mul_of_nonneg_left ht hd.le
  have hval : ((expNat N R (j-1):ℝ)-expNat N R (j+1))*tPlus N R j=5/4*Lval := by
    unfold tPlus ringY; field_simp [ne_of_gt hd] <;> ring
  have hratio : Real.exp (Lval/4) ≤ modT N R (j+1) t/modT N R (j-1) t := by
    rw [modT_jump_ratio N R j hj]
    exact Real.exp_le_exp.mpr (by linarith)
  have hm := (le_div_iff₀ (modT_pos _ _ _ _)).mp hratio
  rw [show -Lval/4=-(Lval/4) by ring,Real.exp_neg]
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hm)

lemma ring_cell_at_outer {N R j : ℕ} (hR : 100 ≤ R) (hj : 2 ≤ j) (hjN : j < N) :
    InTemplateCell N R j (tMinus N R j) := by
  have ht := ring_times_order (by omega : 2≤R) (by omega : 1≤j) hjN
  exact ⟨hjN.le,ht.1.le,fun _ => (crossingTime_lt_tMinus hR hj hjN).le,
    fun _ => (ht.2.trans (tPlus_lt_crossingTime hR hj hjN)).le⟩

lemma ring_cell_at_inner {N R j : ℕ} (hR : 100 ≤ R) (hj : 2 ≤ j) (hjN : j < N) :
    InTemplateCell N R j (tPlus N R j) := by
  have ht := ring_times_order (by omega : 2≤R) (by omega : 1≤j) hjN
  exact ⟨hjN.le,(ht.1.trans ht.2).le,fun _ => ((crossingTime_lt_tMinus hR hj hjN).trans ht.2).le,
    fun _ => (tPlus_lt_crossingTime hR hj hjN).le⟩

lemma p2_outer_cell_error {N R j : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hc : InTemplateCell N R j (-Real.log ‖z‖))
    (hje : Even j) (hj : 2 ≤ j) (hjN : j < N)
    (hσ : sigmaNR N R ≤ 1e-6*coeff 1)
    (ht : -Real.log ‖z‖ ≤ tMinus N R j) :
    ‖polyP2 N R z-monomial N R (j-1) z‖ ≤ 0.01*‖monomial N R (j-1) z‖ := by
  apply opposite_parity_error hz hR hc hje (by rw [Nat.odd_iff]; rw [Nat.even_iff] at hje; omega)
    (by omega) (Or.inl (by omega)) hσ
    (modT_left_adj_lower (by omega) (by omega) hjN ht)
  intro i hi hia hine
  have h : i=j+1 := by omega
  subst i
  exact modT_outer_competitor (by omega) (by omega) hjN ht

lemma p2_inner_cell_error {N R j : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hc : InTemplateCell N R j (-Real.log ‖z‖))
    (hje : Even j) (hjN : j < N)
    (hσ : sigmaNR N R ≤ 1e-6*coeff 1)
    (ht : j=0 ∨ tPlus N R j ≤ -Real.log ‖z‖) :
    ‖polyP2 N R z-monomial N R (j+1) z‖ ≤ 0.01*‖monomial N R (j+1) z‖ := by
  apply opposite_parity_error hz hR hc hje (by rw [Nat.odd_iff]; rw [Nat.even_iff] at hje; omega)
    (by omega) (Or.inr rfl) hσ
    (modT_right_adj_lower (by omega) hjN hc.2.1)
  intro i hi hia hine
  rcases ht with h|h
  · omega
  · have h1 : i=j-1 := by omega
    have hj : 1 ≤ j := by omega
    subst i
    exact modT_inner_competitor (by omega) hj hjN h

lemma monomial_ne_zero_of_ne {N R j : ℕ} {z : ℂ} (hz : z ≠ 0) :
    monomial N R j z ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (ne_of_gt (coeff_pos j))) (pow_ne_zero _ hz)

lemma p2_nonzero_outside_rings {N R : ℕ} {z : ℂ} (hN : 3 ≤ N) (hodd : Odd N)
    (hR : 100 ≤ R) (hσ : sigmaNR N R ≤ 1e-6*coeff 1)
    (hz : ‖z‖ ≤ 1)
    (haway : ∀ j, 2 ≤ j → Even j → j < N →
      ¬(tMinus N R j < -Real.log ‖z‖ ∧ -Real.log ‖z‖ < tPlus N R j)) :
    polyP2 N R z ≠ 0 := by
  by_cases hzero : z=0
  · subst z
    rw [polyP2_at_zero hodd (by omega)]
    exact_mod_cast (ne_of_gt (coeff_pos N))
  · obtain ⟨j,hc⟩ := exists_template_cell (N:=N) (R:=R) (by omega)
      (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))
    rcases Nat.even_or_odd j with hje|hjo
    · have hjs : j < N := by
        have hj := hc.1
        rw [Nat.odd_iff] at hodd
        rw [Nat.even_iff] at hje
        omega
      by_cases hj : j=0
      · exact relative_nonzero (by norm_num : (0.01:ℝ)<1) (monomial_ne_zero_of_ne hzero)
          (p2_inner_cell_error hzero hR hc hje hjs hσ (Or.inl hj))
      · have hj2 : 2≤j := by rw [Nat.even_iff] at hje; omega
        by_cases hh : -Real.log ‖z‖ ≤ tMinus N R j
        · exact relative_nonzero (by norm_num : (0.01:ℝ)<1) (monomial_ne_zero_of_ne hzero)
            (p2_outer_cell_error hzero hR hc hje hj2 hjs hσ hh)
        · have ht : tPlus N R j ≤ -Real.log ‖z‖ := by
            by_contra! hn
            exact haway j hj2 hje hjs ⟨lt_of_not_ge hh,hn⟩
          exact relative_nonzero (by norm_num : (0.01:ℝ)<1) (monomial_ne_zero_of_ne hzero)
            (p2_inner_cell_error hzero hR hc hje hjs hσ (Or.inr ht))
    · exact relative_nonzero (by norm_num : (0.01:ℝ)<1) (monomial_ne_zero_of_ne hzero)
        ((template_cell_same_parity_error hzero hR
          (hσ.trans (by linarith [mul_le_mul_of_nonneg_left coeff_one_le_one (by norm_num : (0:ℝ)≤1e-6)])) hc).2 hjo)

lemma weightB_nonneg (ψ : MonotoneWeight) (i : ℕ) : 0 ≤ weightB ψ i :=
  ψ.nonneg _ (mul_nonneg (by positivity) Lval_pos.le)

lemma weightB_antitone (ψ : MonotoneWeight) : Antitone (weightB ψ) := by
  intro i j hij
  apply ψ.antitone (mul_nonneg (by positivity) Lval_pos.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hij 3) Lval_pos.le

lemma weightB_le_zero (ψ : MonotoneWeight) (i : ℕ) : weightB ψ i ≤ ψ 0 :=
  ψ.bounded _ (mul_nonneg (by positivity) Lval_pos.le)

lemma polyQ_times_z (ψ : MonotoneWeight) {N R : ℕ} (hR : 1 ≤ R) (z : ℂ) :
    z*polyQ ψ N R z = ∑ i ∈ selectedEven N, (weightB ψ i:ℂ)*monomial N R i z*monomial N R (i+1) z := by
  unfold polyQ
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hiN := mem_range.mp ((filter_subset _ _) hi)
  have hn : expQ N R i+1 = expNat N R i+expNat N R (i+1) := by
    have h := expQ_pos hR hiN
    unfold expQ at *
    omega
  unfold monomial
  push_cast
  calc
    _ = (weightB ψ i:ℂ)*(coeff i:ℂ)*(coeff (i+1):ℂ)*(z^expQ N R i*z) := by ring
    _ = _ := by rw [← pow_succ,hn,pow_add]; ring

/-- The weighted sum of the nonprincipal actual numerator terms is uniformly
small relative to the correct adjacent product. The future estimate charges
the product of the two true summable tails, not a count of all terms. -/
lemma numerator_nonprincipal_bound {ψ : MonotoneWeight} {N R j k : ℕ} {t : ℝ}
    (hR : 100 ≤ R) (hc : InTemplateCell N R j t)
    (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    (hmain : coeff 1*modT N R j t ≤ modT N R k t) :
    ∑ i ∈ (selectedEven N).erase j,
      weightB ψ i * (modT N R i t/modT N R j t) * (modT N R (i+1) t/modT N R k t) ≤
      2e-6 * weightB ψ j := by
  let a := fun i => modT N R i t
  let d := a j
  let e := a k
  let S := (selectedEven N).erase j
  let old := S.filter (fun i => i+2 ≤ j)
  let fut := S.filter (fun i => ¬ (i+2 ≤ j))
  have ha0 : ∀ i, 0 < a i := fun i => modT_pos _ _ _ _
  have hd : 0 < d := ha0 _
  have he : 0 < e := ha0 _
  have hco := coeff_pos 1
  have hD : d/e ≤ (coeff 1)⁻¹ := by
    apply (div_le_iff₀ he).mpr
    rw [inv_mul_eq_div,le_div_iff₀ hco]
    nlinarith only [hmain]
  have hdom : ∀ i ≤ N, a i ≤ d := fun i hi => template_cell_dominates (by omega) hc hi
  have hS : ∀ i ∈ S, i < N ∧ Even i ∧ i ≠ j := by
    intro i hi
    have hmem := mem_filter.mp (mem_of_mem_erase hi)
    exact ⟨mem_range.mp hmem.1,hmem.2.2,ne_of_mem_erase hi⟩
  have hσold : ψ 0 * sigmaNR N R * (coeff 1)⁻¹ ≤ (1e-6:ℝ)*weightB ψ j := by
    have hψ0 := ψ.nonneg 0 le_rfl
    have hψN := weightB_nonneg ψ N
    have hw := weightB_antitone ψ hj.le
    have h1 := mul_le_mul_of_nonneg_left hσ hψ0
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hco.le)
    rw [coeff_one_eq] at h2
    have hE : Real.exp (-Lval/2) ≠ 0 := Real.exp_ne_zero _
    have heq : ψ 0 * (1e-6 * (ψ (((N:ℝ)+3)*Lval)/(1+ψ 0)) * Real.exp (-Lval/2)) *
        (Real.exp (-Lval/2))⁻¹ =
        1e-6 * weightB ψ N * (ψ 0/(1+ψ 0)) := by unfold weightB; field_simp [hE]; ring
    rw [heq] at h2
    have hfrac : ψ 0/(1+ψ 0) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hh := mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ)≤1e-6) hψN) hfrac
    rw [← coeff_one_eq] at h2
    exact h2.trans (hh.trans (mul_le_mul_of_nonneg_left hw (by norm_num)))
  have hold_sum : ∑ i ∈ old, a i/d ≤ sigmaNR N R :=
    (sum_le_sum_of_subset_of_nonneg
      (show old ⊆ (range (N+1)).filter (fun i => i + 2 ≤ j) from fun i hi =>
        mem_filter.mpr ⟨mem_range.mpr (by have := (hS i (mem_filter.mp hi).1).1; omega),(mem_filter.mp hi).2⟩)
      (fun i _ _ => div_nonneg (ha0 i).le hd.le)).trans (template_cell_old_total hR hc)
  have hold : ∑ i ∈ old, weightB ψ i*(a i/d)*(a (i+1)/e) ≤ 1e-6 * weightB ψ j := by
    calc
      _ ≤ ∑ i ∈ old, ψ 0*(coeff 1)⁻¹*(a i/d) := by
        apply sum_le_sum
        intro i hi
        have hiN := (hS i (mem_filter.mp hi).1).1
        have hratio : a (i+1)/e ≤ (coeff 1)⁻¹ :=
          (div_le_div_of_nonneg_right (hdom (i+1) (by omega)) he.le).trans hD
        calc
          _ = (weightB ψ i*(a (i+1)/e))*(a i/d) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (weightB_le_zero ψ i) hratio (div_nonneg (ha0 _).le he.le) (ψ.nonneg 0 le_rfl))
            (div_nonneg (ha0 _).le hd.le)
      _ ≤ ψ 0*(coeff 1)⁻¹*sigmaNR N R := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hold_sum (mul_nonneg (ψ.nonneg 0 le_rfl) (inv_nonneg.mpr hco.le))
      _ ≤ _ := by nlinarith only [hσold]
  have hfut_idx : ∀ i ∈ fut, j+2 ≤ i ∧ i < N := by
    intro i hi
    have h := hS i (mem_filter.mp hi).1
    have hn := (mem_filter.mp hi).2
    have hie := Nat.even_iff.mp h.2.1
    have hjm := Nat.even_iff.mp hje
    omega
  have hfs : ∑ i ∈ fut, a i/d ≤ 1e-5 :=
    (sum_le_sum_of_subset_of_nonneg
      (show fut ⊆ (range (N+1)).filter (fun i => j + 2 ≤ i) from fun i hi =>
        mem_filter.mpr ⟨mem_range.mpr (by have := (hfut_idx i hi).2; omega),(hfut_idx i hi).1⟩)
      (fun i _ _ => div_nonneg (ha0 i).le hd.le)).trans (template_cell_future_total hR hc)
  have hfnext : ∀ i ∈ fut, a (i+1)/e ≤ 1e-5 := by
    intro i hi
    have hix := hfut_idx i hi
    have hm : i+1 ∈ (range (N+1)).filter (fun i => j+3 ≤ i) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    have hsingle := (single_le_sum (f:=fun i => a i/d) (fun l _ => div_nonneg (ha0 l).le hd.le) hm).trans
      (template_cell_future_ge_three hR hc)
    have hmono := (div_le_iff₀ hd).mp hsingle
    apply (div_le_iff₀ he).mpr
    have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤1e-5)
    nlinarith only [hmono,hmul]
  have hfut : ∑ i ∈ fut, weightB ψ i*(a i/d)*(a (i+1)/e) ≤ 1e-6 * weightB ψ j := by
    calc
      _ ≤ ∑ i ∈ fut, (weightB ψ j*1e-5)*(a i/d) := by
        apply sum_le_sum
        intro i hi
        calc
          _ = (weightB ψ i*(a (i+1)/e))*(a i/d) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (weightB_antitone ψ (by have := (hfut_idx i hi).1; omega))
              (hfnext i hi) (div_nonneg (ha0 _).le he.le) (weightB_nonneg ψ j))
            (div_nonneg (ha0 _).le hd.le)
      _ ≤ (weightB ψ j*1e-5)*1e-5 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hfs (mul_nonneg (weightB_nonneg ψ j) (by norm_num))
      _ ≤ _ := by nlinarith [weightB_nonneg ψ j]
  change ∑ i ∈ S, _ ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun i => i+2 ≤ j)]
  exact (add_le_add hold hfut).trans (by ring_nf; rfl)

lemma numerator_complex_error {ψ : MonotoneWeight} {N R j k : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hc : InTemplateCell N R j (-Real.log ‖z‖))
    (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    (hmain : coeff 1*modT N R j (-Real.log ‖z‖) ≤ modT N R k (-Real.log ‖z‖)) :
    ‖z*polyQ ψ N R z/(monomial N R j z*monomial N R k z) -
        (weightB ψ j:ℂ)*monomial N R (j+1) z/monomial N R k z‖ ≤
      2e-6*weightB ψ j := by
  let S := selectedEven N
  let a := fun i => monomial N R i z
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hj,⟨hj2,hje⟩⟩
  have hne : ∀ i, a i ≠ 0 := fun _ => monomial_ne_zero_of_ne hz
  rw [polyQ_times_z ψ (by omega),← sum_erase_add S _ hjS,add_div]
  change ‖(∑ i ∈ S.erase j,(weightB ψ i:ℂ)*a i*a (i+1))/(a j*a k) +
      (weightB ψ j:ℂ)*a j*a (j+1)/(a j*a k) -
      (weightB ψ j:ℂ)*a (j+1)/a k‖ ≤ _
  rw [show (weightB ψ j:ℂ)*a j*a (j+1)/(a j*a k) =
      (weightB ψ j:ℂ)*a (j+1)/a k by field_simp [hne] <;> ring,add_sub_cancel_right,
    Finset.sum_div]
  refine (norm_sum_le _ _).trans ?_
  have hh := numerator_nonprincipal_bound hR hc hj hje hj2 hσ hmain
  refine (sum_le_sum (fun i hi => ?_)).trans hh
  rw [norm_div,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weightB_nonneg ψ i),norm_monomial_eq_modT N R _ hz,
    norm_monomial_eq_modT N R _ hz,norm_monomial_eq_modT N R _ hz,norm_monomial_eq_modT N R _ hz]
  -- The same real product of two ratios, without a phase assumption.
  ring_nf
  rfl

lemma quotient_relative_denominator {a b A B : ℂ}
    (ha : a≠0) (hb : b≠0) (hA : ‖A-a‖ ≤ 0.01*‖a‖)
    (hB : ‖B-b‖ ≤ 0.01*‖b‖) :
    ‖A*B/(a*b)-1‖ ≤ 0.021 := by
  let e1 := (A-a)/a
  let e2 := (B-b)/b
  have he1 : ‖e1‖ ≤ 0.01 := by
    dsimp [e1]; rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr hA
  have he2 : ‖e2‖ ≤ 0.01 := by
    dsimp [e2]; rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr hB
  rw [show A*B/(a*b)=(1+e1)*(1+e2) by dsimp [e1,e2]; field_simp [ha,hb] <;> ring]
  exact denom_perturb_sub_one_le he1 he2

lemma quotient_signed_inner {q a b A B : ℂ} {c : ℝ}
    (hc : 0 ≤ c) (ha : a≠0) (hb : b≠0)
    (hA : ‖A-a‖ ≤ 0.01*‖a‖) (hB : ‖B-b‖ ≤ 0.01*‖b‖)
    (hq : ‖q/(a*b)-(c:ℂ)‖ ≤ 2e-6*c) :
    ‖q/(A*B)-(c:ℂ)‖ ≤ 0.03*c := by
  let D := A*B/(a*b)
  have hd := quotient_relative_denominator ha hb hA hB
  have hd0 : (0.979:ℝ) ≤ ‖D‖ := by
    have hn := relative_norm_lower (ε:=0.021) (a:=1) (A:=D) (by simpa using hd)
    simp only [norm_one] at hn; linarith
  have hdne : D≠0 := norm_pos_iff.mp (by linarith)
  have hAB := relative_nonzero (by norm_num : (0.01:ℝ)<1) ha hA
  have hBB := relative_nonzero (by norm_num : (0.01:ℝ)<1) hb hB
  rw [show q/(A*B)-(c:ℂ) = (q/(a*b)-(c:ℂ)*D)/D by
    dsimp [D]; field_simp [ha,hb,hAB,hBB] <;> ring,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hdne)).mpr
  rw [show q/(a*b)-(c:ℂ)*D = (q/(a*b)-(c:ℂ))+(c:ℂ)*(1-D) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,norm_sub_rev (1:ℂ) D]
  change ‖q/(a*b)-(c:ℂ)‖+c*‖D-1‖ ≤ _
  nlinarith only [hq,mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hd0 hc,hc]

lemma quotient_signed_outer {q a b A B : ℂ} {c : ℝ}
    (hc : 0 ≤ c) (ha : a≠0) (hb : b≠0)
    (hA : ‖A-a‖ ≤ 0.01*‖a‖) (hB : ‖B-b‖ ≤ 0.01*‖b‖)
    (hq : ‖q/(a*b)‖ ≤ (1e-5+2e-6)*c) :
    ‖q/(A*B)‖ ≤ 0.01*c := by
  let D := A*B/(a*b)
  have hd := quotient_relative_denominator ha hb hA hB
  have hd0 : (0.979:ℝ) ≤ ‖D‖ := by
    have hn := relative_norm_lower (ε:=0.021) (a:=1) (A:=D) (by simpa using hd)
    simp only [norm_one] at hn; linarith
  have hAB := relative_nonzero (by norm_num : (0.01:ℝ)<1) ha hA
  have hBB := relative_nonzero (by norm_num : (0.01:ℝ)<1) hb hB
  rw [show q/(A*B) = (q/(a*b))/D by dsimp [D]; field_simp [ha,hb,hAB,hBB] <;> ring,norm_div]
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [hq,mul_le_mul_of_nonneg_left hd0 hc,hc]

lemma ring_inner_signed_actual {ψ : MonotoneWeight} {N R j : ℕ} {z : ℂ} (hz : z≠0)
    (hR : 100 ≤ R) (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (ht : -Real.log ‖z‖ = tPlus N R j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    ‖z*polyQ ψ N R z/(polyP1 N R z*polyP2 N R z)-(weightB ψ j:ℂ)‖ ≤
      0.03*weightB ψ j := by
  have hc : InTemplateCell N R j (-Real.log ‖z‖) := ht ▸ ring_cell_at_inner hR hj2 hj
  have h1 := (template_cell_same_parity_error hz hR (sigma_le_small hσ) hc).1 hje
  have h2 := p2_inner_cell_error hz hR hc hje hj (sigma_le_coeff_one hσ) (Or.inr ht.ge)
  have hn := numerator_complex_error hz hR hc hj hje hj2 hσ
    (k:=j+1) (modT_right_adj_lower (by omega) hj hc.2.1)
  rw [show (weightB ψ j:ℂ)*monomial N R (j+1) z/monomial N R (j+1) z =
    (weightB ψ j:ℂ) by field_simp [monomial_ne_zero_of_ne hz]] at hn
  exact quotient_signed_inner (weightB_nonneg ψ j) (monomial_ne_zero_of_ne hz)
    (monomial_ne_zero_of_ne hz) h1 h2 hn

lemma ring_outer_signed_actual {ψ : MonotoneWeight} {N R j : ℕ} {z : ℂ} (hz : z≠0)
    (hR : 100 ≤ R) (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (ht : -Real.log ‖z‖ = tMinus N R j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    ‖z*polyQ ψ N R z/(polyP1 N R z*polyP2 N R z)‖ ≤
      0.01*weightB ψ j := by
  have hc : InTemplateCell N R j (-Real.log ‖z‖) := ht ▸ ring_cell_at_outer hR hj2 hj
  have h1 := (template_cell_same_parity_error hz hR (sigma_le_small hσ) hc).1 hje
  have h2 := p2_outer_cell_error hz hR hc hje hj2 hj (sigma_le_coeff_one hσ) ht.le
  have hn := numerator_complex_error hz hR hc hj hje hj2 hσ
    (k:=j-1) (modT_left_adj_lower (by omega) (by omega) hj ht.le)
  have hp : ‖(weightB ψ j:ℂ)*monomial N R (j+1) z/monomial N R (j-1) z‖ ≤
      1e-5*weightB ψ j := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weightB_nonneg ψ j),
      norm_monomial_eq_modT N R _ hz,norm_monomial_eq_modT N R _ hz]
    rw [mul_div_assoc]
    have hh := (div_le_iff₀ (modT_pos N R (j-1) _)).mpr
      (modT_outer_competitor (by omega) (by omega) hj ht.le)
    nlinarith only [mul_le_mul_of_nonneg_left (hh.trans exp_neg25_small) (weightB_nonneg ψ j)]
  have hq : ‖z*polyQ ψ N R z/(monomial N R j z*monomial N R (j-1) z)‖ ≤
      (1e-5+2e-6)*weightB ψ j := by
    have hh := norm_sub_norm_le (z*polyQ ψ N R z/(monomial N R j z*monomial N R (j-1) z))
      ((weightB ψ j:ℂ)*monomial N R (j+1) z/monomial N R (j-1) z)
    linarith only [hh,hp,hn]
  exact quotient_signed_outer (weightB_nonneg ψ j) (monomial_ne_zero_of_ne hz)
    (monomial_ne_zero_of_ne hz) h1 h2 hq

lemma normalizedCircle_const_div (r : ℝ) (hr : 0 < r) (c : ℂ) :
    normalizedCircle r (fun z => c/z) = c := by
  unfold normalizedCircle
  rw [circleIntegral.integral_congr hr.le (g:=fun z => (z-(0:ℂ))⁻¹ • c) (fun z _ => by
    simp [smul_eq_mul,div_eq_mul_inv,mul_comm]),
    circleIntegral.integral_smul_const,circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]
  have hne : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast ne_of_gt Real.pi_pos)) Complex.I_ne_zero
  rw [← mul_smul,inv_mul_cancel₀ hne,one_smul]

lemma normalizedCircle_close_from_zmul {r δ : ℝ} {f : ℂ → ℂ} {c : ℂ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hf : ContinuousOn f (sphere 0 r))
    (h : ∀ z ∈ sphere 0 r, ‖z*f z-c‖ ≤ δ) :
    ‖normalizedCircle r f-c‖ ≤ δ := by
  have hnz : ∀ z ∈ sphere (0:ℂ) r,z≠0 := fun z hz => by
    have hh : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    exact norm_pos_iff.mp (by linarith)
  have hgc : ContinuousOn (fun z : ℂ => c/z) (sphere 0 r) :=
    continuousOn_const.div continuousOn_id hnz
  have hh := normalizedCircle_diff_bound hr.le hf hgc (C:=δ/r) (fun z hz => by
    have hnorm : ‖z‖ = r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [show f z-c/z=(z*f z-c)/z by field_simp [hnz z hz] <;> ring,norm_div,hnorm]
    exact div_le_div_of_nonneg_right (h z hz) hr.le)
  rw [normalizedCircle_const_div r hr c,mul_div_cancel₀ δ (ne_of_gt hr)] at hh
  exact hh

def ringInnerRadius (N R j : ℕ) : ℝ := Real.exp (-tPlus N R j)
def ringOuterRadius (N R j : ℕ) : ℝ := Real.exp (-tMinus N R j)

lemma ring_radii_pos_lt_one {N R j : ℕ} (hR : 2 ≤ R) (hj : 1 ≤ j) (hjN : j < N) :
    0 < ringInnerRadius N R j ∧ ringInnerRadius N R j < ringOuterRadius N R j ∧
      ringOuterRadius N R j < 1 := by
  have hh := ring_times_order hR hj hjN
  unfold ringInnerRadius ringOuterRadius
  exact ⟨Real.exp_pos _,Real.exp_lt_exp.mpr (by linarith [hh.2]),Real.exp_lt_one_iff.mpr (by linarith [hh.1])⟩

lemma sphere_log_eq {z : ℂ} {t : ℝ} (hz : z ∈ sphere 0 (Real.exp (-t))) :
    z≠0 ∧ -Real.log ‖z‖ = t := by
  have hnorm : ‖z‖=Real.exp (-t) := by simpa [Metric.mem_sphere,dist_zero_right] using hz
  exact ⟨norm_pos_iff.mp (hnorm ▸ Real.exp_pos _),by rw [hnorm,Real.log_exp,neg_neg]⟩

lemma ring_both_nonzero {ψ : MonotoneWeight} {N R j : ℕ} (hR : 100 ≤ R)
    (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : z ∈ sphere 0 (ringInnerRadius N R j) ∨ z ∈ sphere 0 (ringOuterRadius N R j)) :
    polyP1 N R z * polyP2 N R z ≠ 0 := by
  rcases hz with hi|ho
  · obtain ⟨hnz,ht⟩ := sphere_log_eq hi
    have hc : InTemplateCell N R j (-Real.log ‖z‖) := ht ▸ ring_cell_at_inner hR hj2 hj
    exact mul_ne_zero
      (relative_nonzero (by norm_num) (monomial_ne_zero_of_ne hnz)
        ((template_cell_same_parity_error hnz hR (sigma_le_small hσ) hc).1 hje))
      (relative_nonzero (by norm_num) (monomial_ne_zero_of_ne hnz)
        (p2_inner_cell_error hnz hR hc hje hj (sigma_le_coeff_one hσ) (Or.inr ht.ge)))
  · obtain ⟨hnz,ht⟩ := sphere_log_eq ho
    have hc : InTemplateCell N R j (-Real.log ‖z‖) := ht ▸ ring_cell_at_outer hR hj2 hj
    exact mul_ne_zero
      (relative_nonzero (by norm_num) (monomial_ne_zero_of_ne hnz)
        ((template_cell_same_parity_error hnz hR (sigma_le_small hσ) hc).1 hje))
      (relative_nonzero (by norm_num) (monomial_ne_zero_of_ne hnz)
        (p2_outer_cell_error hnz hR hc hje hj2 hj (sigma_le_coeff_one hσ) ht.le))

lemma ring_signed_integral_actual {ψ : MonotoneWeight} {N R j : ℕ} (hR : 100 ≤ R)
    (hj : j < N) (hje : Even j) (hj2 : 2 ≤ j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    let f := fun z => tauN ψ N R z/(polyP1 N R z*polyP2 N R z)
    0.9*1e-4*weightB ψ j ≤
      ((normalizedCircle (ringInnerRadius N R j) f) -
        (normalizedCircle (ringOuterRadius N R j) f)).re := by
  let f := fun z => tauN ψ N R z/(polyP1 N R z*polyP2 N R z)
  let c := 1e-4*weightB ψ j
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (weightB_nonneg ψ j)
  have hr := ring_radii_pos_lt_one (by omega : 2≤R) (by omega : 1≤j) hj
  have hfi : ContinuousOn f (sphere 0 (ringInnerRadius N R j)) :=
    ((tauN_diff ψ N R).continuous.continuousOn.div
      (((polyP1_diff N R).mul (polyP2_diff N R)).continuous.continuousOn)
      (fun z hz => ring_both_nonzero hR hj hje hj2 hσ (Or.inl hz)))
  have hfo : ContinuousOn f (sphere 0 (ringOuterRadius N R j)) :=
    ((tauN_diff ψ N R).continuous.continuousOn.div
      (((polyP1_diff N R).mul (polyP2_diff N R)).continuous.continuousOn)
      (fun z hz => ring_both_nonzero hR hj hje hj2 hσ (Or.inr hz)))
  have hconst : ‖(1e-4:ℂ)‖=(1e-4:ℝ) := by
    rw [show (1e-4:ℂ)=((1e-4:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  have hi := normalizedCircle_close_from_zmul (c:=(c:ℂ)) hr.1 (mul_nonneg (by norm_num : (0:ℝ)≤0.03) hc) hfi (fun z hz => by
    obtain ⟨hnz,ht⟩ := sphere_log_eq hz
    have h := ring_inner_signed_actual hnz hR hj hje hj2 ht hσ
    change ‖z*(tauN ψ N R z/(polyP1 N R z*polyP2 N R z))-(c:ℂ)‖ ≤ 0.03*c
    rw [show z*(tauN ψ N R z/(polyP1 N R z*polyP2 N R z))-(c:ℂ) =
        (1e-4:ℂ)*(z*polyQ ψ N R z/(polyP1 N R z*polyP2 N R z)-(weightB ψ j:ℂ)) by
      have hc' : (c:ℂ) = (1e-4:ℂ)*(weightB ψ j:ℂ) := by
        simp only [c,Complex.ofReal_mul]; norm_num
      rw [hc']; unfold tauN; ring,norm_mul,hconst]
    dsimp [c]; nlinarith only [h])
  have ho := normalizedCircle_close_from_zmul (c:=0) (hr.1.trans hr.2.1)
    (mul_nonneg (by norm_num : (0:ℝ)≤0.01) hc) hfo (fun z hz => by
    obtain ⟨hnz,ht⟩ := sphere_log_eq hz
    have h := ring_outer_signed_actual hnz hR hj hje hj2 ht hσ
    change ‖z*(tauN ψ N R z/(polyP1 N R z*polyP2 N R z))-0‖ ≤ 0.01*c
    rw [show z*(tauN ψ N R z/(polyP1 N R z*polyP2 N R z))-0 =
        (1e-4:ℂ)*(z*polyQ ψ N R z/(polyP1 N R z*polyP2 N R z)) by unfold tauN; ring,
      norm_mul,hconst]
    dsimp [c]; nlinarith only [h])
  rw [sub_zero] at ho
  dsimp [c] at hi ho
  have hsign := ring_integral_re_lower (Iout:=normalizedCircle (ringOuterRadius N R j) f) (Iin:=normalizedCircle (ringInnerRadius N R j) f) (weightB_nonneg ψ j) (by simpa [mul_assoc] using hi) (by simpa [mul_assoc] using ho)
  simpa [Complex.sub_re,neg_sub] using hsign

lemma normA2_le_precise (N : ℕ) : normA2 N ≤ coeff 1*(1.01:ℝ) := by
  have h := sum_geom_even_le N
  have hsmall : Real.exp (-Lval) ≤ 1/1000 := by
    have hh := exp_neg_nat_le_half_pow 100
    norm_num [Lval] at hh ⊢
    exact hh.trans (by norm_num)
  have hgeom : (1:ℝ)/(1-Real.exp (-Lval)) ≤ 1.01 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have h' : normA2 N ≤ coeff 1*normA1 N := by
    unfold normA2 normA1
    rw [mul_sum]
    have hmap : ∑ i ∈ (range (N+1)).filter Odd,coeff i =
        ∑ i ∈ (range (N+1)).filter Odd,coeff 1*coeff (i-1) := by
      apply sum_congr rfl
      intro i hi
      have hi1 : 1 ≤ i := by have hi' := Nat.odd_iff.mp (mem_filter.mp hi).2; omega
      unfold coeff
      rw [← Real.exp_add,Nat.cast_sub hi1]
      congr 1; ring
    have hinj : Set.InjOn (fun i : ℕ => i-1) ((range (N+1)).filter Odd : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Nat.odd_iff.mp (mem_filter.mp ha).2
      have hb' := Nat.odd_iff.mp (mem_filter.mp hb).2
      dsimp at hab; omega
    rw [hmap,← sum_image (f:=fun i => coeff 1*coeff i) hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hiN,hio⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hiN; omega),
        Nat.even_iff.mpr (by have := Nat.odd_iff.mp hio; omega)⟩
    · intro i _ _; exact mul_nonneg (coeff_pos 1).le (coeff_pos _).le
  exact h'.trans (mul_le_mul_of_nonneg_left (h.trans hgeom) (coeff_pos 1).le)

def outerTime (N R : ℕ) : ℝ := crossingTime N R 0/10000
def outerRadius (N R : ℕ) : ℝ := Real.exp (-outerTime N R)

lemma outerTime_pos {N R : ℕ} (hN : 1 ≤ N) (hR : 100 ≤ R) : 0 < outerTime N R :=
  div_pos (crossingTime_pos (by omega) (by omega)) (by norm_num)

lemma outerTime_lt_first {N R : ℕ} (hN : 1 ≤ N) (hR : 100 ≤ R) :
    outerTime N R < crossingTime N R 0 := by
  have h := crossingTime_pos (N:=N) (R:=R) (i:=0) (by omega) (by omega)
  unfold outerTime; linarith

lemma outerRadius_lt_one {N R : ℕ} (hN : 1 ≤ N) (hR : 100 ≤ R) :
    outerRadius N R < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (outerTime_pos hN hR))

lemma outerRadius_gt_ring {N R j : ℕ} (hR : 100 ≤ R) (hj2 : 2 ≤ j) (hjN : j < N) :
    ringOuterRadius N R j < outerRadius N R := by
  unfold ringOuterRadius outerRadius
  apply Real.exp_lt_exp.mpr
  have h := (outerTime_lt_first (by omega : 1 ≤ N) hR).trans_le
    (crossingTime_mono (by omega : 3≤R) (Nat.zero_le (j-1)) (by omega : j-1 < N))
  linarith [crossingTime_lt_tMinus hR hj2 hjN]

lemma outer_normalized_p2_lower {ψ : MonotoneWeight} {N R : ℕ}
    (hN : 3 ≤ N) (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : z ∈ sphere 0 (outerRadius N R)) :
    (1/2:ℝ) ≤ ‖normP2 N R z/(Real.sqrt 2:ℂ)‖ := by
  obtain ⟨hnz,ht⟩ := sphere_log_eq hz
  have hc : InTemplateCell N R 0 (-Real.log ‖z‖) := by
    rw [ht]
    exact ⟨Nat.zero_le _,(outerTime_pos (by omega) hR).le,by omega,
      fun _ => (outerTime_lt_first (by omega) hR).le⟩
  have h := p2_inner_cell_error hnz hR hc (by decide : Even 0) (by omega)
    (sigma_le_coeff_one hσ) (Or.inl rfl)
  have hnorm := relative_norm_lower h
  rw [norm_monomial_eq_modT N R _ hnz,ht] at hnorm
  have htprod : (expNat N R 1:ℝ)*outerTime N R ≤ 0.01 := by
    have hh : (expNat N R 1:ℝ) ≤ expNat N R 0 := by exact_mod_cast expNat_antitone (by omega : 1≤R) (by omega : 0≤1)
    have h' := mul_le_mul_of_nonneg_right hh (outerTime_pos (by omega : 1 ≤ N) hR).le
    dsimp [outerTime] at h'
    have h'' := expNat_mul_crossingTime_le (j:=0) hR (by omega : 0<N)
    norm_num [Lval] at h''
    dsimp [outerTime]
    linarith
  have hT : 0.99*coeff 1 ≤ modT N R 1 (outerTime N R) := by
    unfold modT coeff
    rw [show -Lval*(1:ℕ)/2-(expNat N R 1:ℝ)*outerTime N R =
      -Lval*(1:ℕ)/2 + (-(expNat N R 1:ℝ)*outerTime N R) by push_cast; ring,Real.exp_add]
    have hge : (0.99:ℝ) ≤ Real.exp (-(expNat N R 1:ℝ)*outerTime N R) := by
      have hE := Real.add_one_le_exp (-(expNat N R 1:ℝ)*outerTime N R)
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left hge (Real.exp_pos (-Lval*(1:ℕ)/2)).le]
  have hA := normA2_le_precise N
  have hA0 := normA2_pos (by omega : 1 ≤ N)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs' : Real.sqrt 2 ≤ 1.42 := by rw [Real.sqrt_le_iff]; norm_num
  have hp : (0.99:ℝ)^2*coeff 1 ≤ ‖polyP2 N R z‖ := by linarith
  unfold normP2
  rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hA0,abs_of_pos hs]
  -- nested positive normalization bounds both dimensions.
  apply (le_div_iff₀ hs).mpr
  apply (le_div_iff₀ hA0).mpr
  have hmul := mul_le_mul hs' hA hA0.le (by norm_num : (0:ℝ)≤1.42)
  have hco := coeff_pos 1
  nlinarith only [hp,hmul,hco]

def ringCount (N : ℕ) : ℕ := N/2
def ringIndex (N k : ℕ) : ℕ := 2*(ringCount N-k)

lemma ringIndex_selected {N k : ℕ} (hodd : Odd N) (hk : k < ringCount N) :
    ringIndex N k ∈ selectedEven N := by
  rw [Nat.odd_iff] at hodd
  unfold ringIndex ringCount at *
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),⟨by omega,?_⟩⟩
  rw [Nat.even_iff]; omega

lemma ringIndex_surjective {N j : ℕ} (hodd : Odd N) (hj : j ∈ selectedEven N) :
    ∃ k < ringCount N, ringIndex N k=j := by
  obtain ⟨hj1,hj2,hje⟩ := mem_filter.mp hj
  have hjN := mem_range.mp hj1
  rw [Nat.even_iff] at hje
  rw [Nat.odd_iff] at hodd
  refine ⟨ringCount N-j/2,?_,?_⟩
  · unfold ringCount; omega
  · unfold ringIndex ringCount; omega

lemma ringIndex_injective {N k l : ℕ} (hk : k < ringCount N) (hl : l < ringCount N)
    (h : ringIndex N k=ringIndex N l) : k=l := by unfold ringIndex at h; omega

lemma ring_separation {N R i j : ℕ} (hR : 100 ≤ R) (hi : 2 ≤ i) (hij : i < j) (hjN : j < N) :
    ringOuterRadius N R j < ringInnerRadius N R i := by
  unfold ringOuterRadius ringInnerRadius
  apply Real.exp_lt_exp.mpr
  have h := (tPlus_lt_crossingTime hR hi (by omega : i<N)).trans_le
    (crossingTime_mono (by omega : 3≤R) (by omega : i ≤ j-1) (by omega : j-1<N))
  linarith [crossingTime_lt_tMinus hR (by omega : 2≤j) hjN]

/-- Increasing radii, beginning at zero and constant after the final outer
circle. Every pair of consecutive inner/outer radii corresponds to precisely
one selected even index in reverse order. -/
def ringRadius (N R l : ℕ) : ℝ :=
  if l=0 then 0 else
  if l>2*ringCount N then outerRadius N R else
  if l%2=1 then ringInnerRadius N R (ringIndex N ((l-1)/2))
  else ringOuterRadius N R (ringIndex N ((l-1)/2))

lemma ringRadius_inner {N R k : ℕ} (hk : k < ringCount N) :
    ringRadius N R (2*k+1)=ringInnerRadius N R (ringIndex N k) := by
  unfold ringRadius
  rw [if_neg (by omega : 2*k+1≠0),if_neg (by omega : ¬ 2*k+1>2*ringCount N),
    if_pos (by omega : (2*k+1)%2=1),show (2*k+1-1)/2=k by omega]

lemma ringRadius_outer {N R k : ℕ} (hk : k < ringCount N) :
    ringRadius N R (2*k+2)=ringOuterRadius N R (ringIndex N k) := by
  unfold ringRadius
  rw [if_neg (by omega : 2*k+2≠0),if_neg (by omega : ¬ 2*k+2>2*ringCount N),
    if_neg (by omega : ¬ (2*k+2)%2=1),show (2*k+2-1)/2=k by omega]

lemma ringRadius_end (N R : ℕ) :
    ringRadius N R (2*ringCount N+1)=outerRadius N R := by
  unfold ringRadius; rw [if_neg (by omega),if_pos (by omega)]

lemma ringRadius_nonzero_pos {N R l : ℕ} (hl : 0 < l) :
    0 < ringRadius N R l := by
  unfold ringRadius
  rw [if_neg (by omega)]
  split_ifs <;> exact Real.exp_pos _

lemma ringRadius_mono {N R : ℕ} (hN : 3 ≤ N) (ho : Odd N) (hR : 100 ≤ R) :
    Monotone (ringRadius N R) := by
  apply monotone_nat_of_le_succ
  intro l
  by_cases h0 : l=0
  · subst l
    exact (ringRadius_nonzero_pos (by norm_num : 0<0+1)).le
  · by_cases hl : l < 2*ringCount N
    · by_cases he : l%2=1
      · let k := l/2
        have hkl : l=2*k+1 := by dsimp [k]; omega
        have hk : k < ringCount N := by omega
        rw [hkl,ringRadius_inner hk,show 2*k+1+1=2*k+2 by omega,ringRadius_outer hk]
        have hsel := ringIndex_selected ho hk
        obtain ⟨hjN,hj2,_⟩ := mem_filter.mp hsel
        exact (ring_radii_pos_lt_one (by omega : 2≤R) (by omega : 1≤ringIndex N k) (mem_range.mp hjN)).2.1.le
      · let k := l/2
        have hkl : l=2*k := by dsimp [k]; omega
        have hk : 0<k := by omega
        have hkN : k < ringCount N := by omega
        have hprev : k-1<ringCount N := by omega
        rw [hkl,← show 2*(k-1)+2=2*k by omega,ringRadius_outer hprev,
          show 2*(k-1)+2+1=2*k+1 by omega,ringRadius_inner hkN]
        have hsel := ringIndex_selected ho hkN
        have hsel' := ringIndex_selected ho hprev
        obtain ⟨hiN,hi2,_⟩ := mem_filter.mp hsel
        obtain ⟨hjN,_,_⟩ := mem_filter.mp hsel'
        exact (ring_separation hR hi2
          (by unfold ringIndex; omega : ringIndex N k < ringIndex N (k-1)) (mem_range.mp hjN)).le
    · by_cases he : l=2*ringCount N
      · have hn : 0<ringCount N := by unfold ringCount; omega
        have hprev : ringCount N-1<ringCount N := by omega
        rw [he,← show 2*(ringCount N-1)+2=2*ringCount N by omega,ringRadius_outer hprev,
          show 2*(ringCount N-1)+2+1=2*ringCount N+1 by omega,ringRadius_end]
        have hsel := ringIndex_selected ho hprev
        obtain ⟨hjN,hj2,_⟩ := mem_filter.mp hsel
        exact (outerRadius_gt_ring hR hj2 (mem_range.mp hjN)).le
      · unfold ringRadius
        rw [if_neg (by omega : l≠0),if_pos (by omega : l>2*ringCount N),
          if_neg (by omega : l+1≠0),if_pos (by omega : l+1>2*ringCount N)]

lemma ring_radius_log_between {N R j : ℕ} (hR : 100 ≤ R) (hj : j < N) (hj2 : 2 ≤ j)
    {z : ℂ} (hz : z ∈ closedAnnulus (ringInnerRadius N R j) (ringOuterRadius N R j)) :
    z≠0 ∧ tMinus N R j ≤ -Real.log ‖z‖ ∧ -Real.log ‖z‖ ≤ tPlus N R j := by
  have hupper : ‖z‖≤ringOuterRadius N R j := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
  have hlower : ringInnerRadius N R j≤‖z‖ := by simpa [Metric.mem_ball,dist_zero_right] using hz.2
  have hr := ring_radii_pos_lt_one (by omega : 2≤R) (by omega : 1≤j) hj
  have hpos := hr.1.trans_le hlower
  refine ⟨norm_pos_iff.mp hpos,?_,?_⟩
  · have h := Real.log_le_log hpos hupper
    rw [ringOuterRadius,Real.log_exp] at h
    linarith
  · have h := Real.log_le_log hr.1 hlower
    rw [ringInnerRadius,Real.log_exp] at h
    linarith

lemma ring_annulus_p1_nonzero {ψ : MonotoneWeight} {N R j : ℕ} (hR : 100 ≤ R)
    (hj : j < N) (hj2 : 2 ≤ j) (hje : Even j)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : z ∈ closedAnnulus (ringInnerRadius N R j) (ringOuterRadius N R j)) :
    polyP1 N R z≠0 := by
  obtain ⟨hnz,ht1,ht2⟩ := ring_radius_log_between hR hj hj2 hz
  have hr := ring_times_order (by omega : 2≤R) (by omega : 1≤j) hj
  have hc : InTemplateCell N R j (-Real.log ‖z‖) :=
    ⟨hj.le,hr.1.le.trans ht1,fun _ => (crossingTime_lt_tMinus hR hj2 hj).le.trans ht1,
      fun _ => ht2.trans (tPlus_lt_crossingTime hR hj2 hj).le⟩
  exact relative_nonzero (by norm_num) (monomial_ne_zero_of_ne hnz)
    ((template_cell_same_parity_error hnz hR (sigma_le_small hσ) hc).1 hje)

lemma ring_gap_p2_nonzero {ψ : MonotoneWeight} {N R k : ℕ} (hN : 3 ≤ N) (ho : Odd N)
    (hR : 100 ≤ R) (hk : k ≤ ringCount N)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : z ∈ closedAnnulus (ringRadius N R (2*k)) (ringRadius N R (2*k+1))) :
    polyP2 N R z≠0 := by
  have hmono := ringRadius_mono hN ho hR
  have hnormlo : ringRadius N R (2*k) ≤ ‖z‖ := by simpa [Metric.mem_ball,dist_zero_right] using hz.2
  have hnormhi : ‖z‖ ≤ ringRadius N R (2*k+1) := by simpa [Metric.mem_closedBall,dist_zero_right] using hz.1
  have hnormlt : ‖z‖ ≤ 1 := hnormhi.trans ((hmono (by omega : 2*k+1≤2*ringCount N+1)).trans
    (by rw [ringRadius_end]; exact (outerRadius_lt_one (by omega) hR).le))
  by_cases hnz : z=0
  · subst z; rw [polyP2_at_zero ho (by omega)]; exact_mod_cast ne_of_gt (coeff_pos N)
  · apply p2_nonzero_outside_rings hN ho hR (sigma_le_coeff_one hσ) hnormlt
    intro j hj2 hje hj hbetween
    obtain ⟨l,hl,he⟩ := ringIndex_surjective ho (mem_filter.mpr ⟨mem_range.mpr hj,hj2,hje⟩)
    by_cases h : l<k
    · have hrad := (hmono (by omega : 2*l+2≤2*k)).trans hnormlo
      rw [ringRadius_outer hl,he] at hrad
      have hlog := Real.log_le_log (Real.exp_pos (-tMinus N R j)) hrad
      rw [Real.log_exp] at hlog
      linarith [hbetween.1]
    · have hrad := hnormhi.trans (hmono (by omega : 2*k+1≤2*l+1))
      rw [ringRadius_inner hl,he] at hrad
      have hlog := Real.log_le_log (norm_pos_iff.mpr hnz) hrad
      change Real.log ‖z‖ ≤ Real.log (Real.exp (-tPlus N R j)) at hlog
      rw [Real.log_exp] at hlog
      linarith [hbetween.2]

def normalizedFiniteGen1 (N R : ℕ) (z : ℂ) : ℂ := normP1 N R z/(Real.sqrt 2:ℂ)
def normalizedFiniteGen2 (N R : ℕ) (z : ℂ) : ℂ := normP2 N R z/(Real.sqrt 2:ℂ)

def actualRingGeometry {ψ : MonotoneWeight} {N R : ℕ} (hN : 3 ≤ N) (ho : Odd N)
    (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    RingGeometry (normalizedFiniteGen1 N R) (normalizedFiniteGen2 N R) where
  n := ringCount N
  radius := ringRadius N R
  radius_zero := by simp [ringRadius]
  radius_mono := ringRadius_mono hN ho hR
  radius_pos := fun _ hl _ => ringRadius_nonzero_pos hl
  outer_lt_one := by rw [ringRadius_end]; exact outerRadius_lt_one (by omega) hR
  f1_ring_nonzero := by
    intro k hk z hz
    rw [ringRadius_inner hk,ringRadius_outer hk] at hz
    obtain ⟨hj,hj2,hje⟩ := mem_filter.mp (ringIndex_selected ho hk)
    unfold normalizedFiniteGen1 normP1
    exact div_ne_zero (div_ne_zero (ring_annulus_p1_nonzero hR (mem_range.mp hj) hj2 hje hσ hz)
      (by exact_mod_cast ne_of_gt (normA1_pos N))) (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  f2_gap_nonzero := by
    intro k hk z hz
    unfold normalizedFiniteGen2 normP2
    exact div_ne_zero (div_ne_zero (ring_gap_p2_nonzero hN ho hR hk hσ hz)
      (by exact_mod_cast ne_of_gt (normA2_pos (by omega : 1 ≤ N)))) (by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)))
  outer_lower := by
    intro z hz
    rw [ringRadius_end] at hz
    exact (by norm_num : (1/3:ℝ)≤1/2).trans (outer_normalized_p2_lower hN hR hσ hz)

lemma actualRingGeometry_outer_stronger {ψ : MonotoneWeight} {N R : ℕ} (hN : 3 ≤ N)
    (ho : Odd N) (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : z ∈ sphere 0 ((actualRingGeometry hN ho hR hσ).radius (2*(actualRingGeometry hN ho hR hσ).n+1))) :
    (1/2:ℝ) ≤ ‖normalizedFiniteGen2 N R z‖ := by
  change z ∈ sphere 0 (ringRadius N R (2*ringCount N+1)) at hz
  rw [ringRadius_end] at hz
  exact outer_normalized_p2_lower hN hR hσ hz

lemma normalizedCircle_mul_const (r : ℝ) (hr : 0 ≤ r) (c : ℂ) (f : ℂ → ℂ) :
    normalizedCircle r (fun z => c*f z) = c*normalizedCircle r f := by
  unfold normalizedCircle
  rw [circleIntegral.integral_congr hr (g:=fun z => f z • c) (fun z _ => by simp [smul_eq_mul,mul_comm]),
    circleIntegral.integral_smul_const]
  simp only [smul_eq_mul]
  ring

lemma normalization_quotient {N R : ℕ} (hN : 1 ≤ N) (tau : ℂ → ℂ) (z : ℂ) :
    tau z/(normalizedFiniteGen1 N R z*normalizedFiniteGen2 N R z) =
      (2*normA1 N*normA2 N:ℝ)* (tau z/(polyP1 N R z*polyP2 N R z)) := by
  have hA1 : (normA1 N:ℂ)≠0 := by exact_mod_cast ne_of_gt (normA1_pos N)
  have hA2 : (normA2 N:ℂ)≠0 := by exact_mod_cast ne_of_gt (normA2_pos hN)
  have hs : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))
  have hsq : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ)=2 := by
    exact_mod_cast (show Real.sqrt 2 * Real.sqrt 2=2 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)])
  unfold normalizedFiniteGen1 normalizedFiniteGen2 normP1 normP2
  by_cases h1 : polyP1 N R z=0
  · simp [h1]
  · by_cases h2 : polyP2 N R z=0
    · simp [h2]
    · push_cast; field_simp [hA1,hA2,hs,h1,h2]; linear_combination
        (normA1 N:ℂ)*(normA2 N:ℂ)*tau z*hsq

lemma ringIndex_weight_sum (ψ : MonotoneWeight) {N : ℕ} (ho : Odd N) :
    ∑ k ∈ range (ringCount N), weightB ψ (ringIndex N k) =
      ∑ j ∈ selectedEven N, weightB ψ j := by
  apply sum_bij (fun k _ => ringIndex N k)
  · intro k hk; exact ringIndex_selected ho (mem_range.mp hk)
  · intro a ha b hb he; exact ringIndex_injective (mem_range.mp ha) (mem_range.mp hb) he
  · intro j hj; obtain ⟨k,hk,he⟩ := ringIndex_surjective ho hj
    exact ⟨k,mem_range.mpr hk,he⟩
  · intros; rfl

/-- Actual normalized finite contour integral realizes the entire divergent
weight sum, with the paper's quantitative coefficient. -/
theorem actual_ring_integral_lower {ψ : MonotoneWeight} {N R : ℕ} (hN : 3 ≤ N) (ho : Odd N)
    (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    1.8*1e-4*Real.exp (-Lval/2)*(∑ j ∈ selectedEven N,weightB ψ j) ≤
      ‖(actualRingGeometry hN ho hR hσ).ringIntegral (tauN ψ N R)‖ := by
  let G := actualRingGeometry hN ho hR hσ
  let f := fun z => tauN ψ N R z/(polyP1 N R z*polyP2 N R z)
  let c := 2*normA1 N*normA2 N
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (normA1_pos _).le) (normA2_pos (by omega : 1 ≤ N)).le
  have hnorm' : ∀ r, 0 ≤ r → normalizedCircle r
      (fun z => tauN ψ N R z/(normalizedFiniteGen1 N R z*normalizedFiniteGen2 N R z)) =
      (c:ℂ)*normalizedCircle r f := by
    intro r hr
    have hf : (fun z => tauN ψ N R z/(normalizedFiniteGen1 N R z*normalizedFiniteGen2 N R z)) =
        fun z => (c:ℂ)*f z := funext (normalization_quotient (by omega) (tauN ψ N R))
    rw [hf, normalizedCircle_mul_const r hr]
  let I := fun j => normalizedCircle (ringOuterRadius N R j) f -
    normalizedCircle (ringInnerRadius N R j) f
  have hi : ∀ j ∈ selectedEven N, 0.9*1e-4*weightB ψ j ≤ -(I j).re := by
    intro j hj
    obtain ⟨hj',hj2,hje⟩ := mem_filter.mp hj
    have hh := ring_signed_integral_actual hR (mem_range.mp hj') hje hj2 hσ
    simpa [I,f,Complex.sub_re,neg_sub] using hh
  have hval : G.ringIntegral (tauN ψ N R) = (c:ℂ)*∑ j ∈ selectedEven N,I j := by
    unfold RingGeometry.ringIntegral
    change ∑ k ∈ range (ringCount N),
      (normalizedCircle (ringRadius N R (2*k+2)) (fun z => tauN ψ N R z/(normalizedFiniteGen1 N R z*normalizedFiniteGen2 N R z)) -
       normalizedCircle (ringRadius N R (2*k+1)) (fun z => tauN ψ N R z/(normalizedFiniteGen1 N R z*normalizedFiniteGen2 N R z))) = _
    rw [mul_sum]
    apply sum_bij (fun k _ => ringIndex N k)
    · intro k hk; exact ringIndex_selected ho (mem_range.mp hk)
    · intro a ha b hb he; exact ringIndex_injective (mem_range.mp ha) (mem_range.mp hb) he
    · intro j hj; obtain ⟨k,hk,he⟩ := ringIndex_surjective ho hj; exact ⟨k,mem_range.mpr hk,he⟩
    · intro k hk
      rw [hnorm' _ (ringRadius_nonzero_pos (by omega)).le, hnorm' _ (ringRadius_nonzero_pos (by omega)).le,
        ringRadius_inner (mem_range.mp hk),ringRadius_outer (mem_range.mp hk)]
      simp [I]; ring
  rw [hval]
  exact normalized_functional_lower (by omega : 1 ≤ N) (fun i _ => weightB_nonneg ψ i) hi

/-- Construct the actual analytic finite disk data and actual contours with
their full divergent-weight lower bound, for each required size. -/
theorem exists_large_actual_disk_template (ψ : MonotoneWeight) (hdiv : ψ.HasDivergentIntegral)
    (k : ℕ) :
    ∃ D : DiskTemplate ψ, ∃ G : RingGeometry (D.gen 0) (D.gen 1),
      (∀ w ∈ sphere 0 (G.radius (2*G.n+1)), (1/2:ℝ) ≤ ‖D.gen 1 w‖) ∧
      100*(k:ℝ) ≤ ‖G.ringIntegral D.u‖ := by
  obtain ⟨N,R,hN,ho,hR,hσ,hbound⟩ := exists_unbounded_witness ψ hdiv k
  obtain ⟨D,hp0,hp1,hu⟩ := exists_actual_disk_template ψ hN ho hR hσ
  have h0 : D.gen 0 = normalizedFiniteGen1 N R := by
    funext z; unfold DiskTemplate.gen normalizedFiniteGen1; rw [hp0]
  have h1 : D.gen 1 = normalizedFiniteGen2 N R := by
    funext z; unfold DiskTemplate.gen normalizedFiniteGen2; rw [hp1]
  refine ⟨D,?_⟩
  rw [h0,h1,hu]
  exact ⟨actualRingGeometry hN ho hR hσ,
    fun z hz => actualRingGeometry_outer_stronger hN ho hR hσ hz,
    hbound.trans (actual_ring_integral_lower hN ho hR hσ)⟩

/-- **The actual R427 paper Theorem 1.1.**
The input is the genuine Lebesgue divergence of an arbitrary bounded
nonnegative nonincreasing weight. The output is a single bounded analytic pair
and scalar target on the disk with derived Euclidean row norm, actual pointwise
threshold, no common zero and no bounded analytic Bezout solution.
No local template construction, integral lower bound, global gate or gluing
hypothesis remains. -/
theorem paperTheorem1_1_proved : PaperTheorem1_1 := by
  intro ψ hactual
  have hdiv := ψ.discrete_of_actual_divergent hactual
  choose D G h using exists_large_actual_disk_template ψ hdiv
  exact analytic_counterexample_of_disk_templates hdiv D G (fun j w hw => (h j).1 w hw)
    (fun j => (h j).2)

end
end R427
