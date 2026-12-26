import R427.ActualDamping
import Mathlib.Data.Complex.ExponentialBounds

/-! Actual alternating disk polynomial templates. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators
noncomputable section

lemma monomial_diff (N R i : ℕ) : Differentiable ℂ (monomial N R i) :=
  (differentiable_const _).mul (differentiable_id.pow _)

lemma polyP1_diff (N R : ℕ) : Differentiable ℂ (polyP1 N R) := by
  exact Differentiable.sum (fun i _ => monomial_diff N R i)

lemma polyP2_diff (N R : ℕ) : Differentiable ℂ (polyP2 N R) := by
  exact Differentiable.sum (fun i _ => monomial_diff N R i)

lemma normP1_diff (N R : ℕ) : Differentiable ℂ (normP1 N R) := (polyP1_diff N R).div_const _
lemma normP2_diff (N R : ℕ) : Differentiable ℂ (normP2 N R) := (polyP2_diff N R).div_const _

lemma normA1_pos (N : ℕ) : 0 < normA1 N := by linarith [normA1_ge_one N]
lemma normA2_pos {N : ℕ} (hN : 1 ≤ N) : 0 < normA2 N :=
  lt_of_lt_of_le (Real.exp_pos _) (normA2_ge_exp hN)

lemma normP1_one (N R : ℕ) : normP1 N R 1 = 1 := by
  unfold normP1 polyP1 monomial normA1
  simp only [one_pow,mul_one,Complex.ofReal_sum]
  exact div_self (by exact_mod_cast (ne_of_gt (normA1_pos N)))

lemma normP2_one {N R : ℕ} (hN : 1 ≤ N) : normP2 N R 1 = 1 := by
  unfold normP2 polyP2 monomial normA2
  simp only [one_pow,mul_one,Complex.ofReal_sum]
  exact div_self (by exact_mod_cast (ne_of_gt (normA2_pos hN)))

lemma tauN_diff (ψ : MonotoneWeight) (N R : ℕ) : Differentiable ℂ (tauN ψ N R) := by
  unfold tauN polyQ
  exact (differentiable_const _).mul (Differentiable.sum
    (fun i _ => (differentiable_const _).mul (differentiable_id.pow _)))

lemma pairNormF_cont (N R : ℕ) : Continuous (pairNormF N R) := by
  unfold pairNormF
  exact Real.continuous_sqrt.comp
    ((((normP1_diff N R).continuous.norm.pow 2).add
      ((normP2_diff N R).continuous.norm.pow 2)).div_const _)

lemma actual_pairNormF (N R : ℕ) (z : ℂ) :
    rowNorm (fun w => normP1 N R w/(Real.sqrt 2:ℂ))
      (fun w => normP2 N R w/(Real.sqrt 2:ℂ)) z = pairNormF N R z := by
  have h1 := scaled_pair_row_sq (normP1 N R) (normP2 N R) z
  have h2 : pairNormF N R z^2 = (‖normP1 N R z‖^2+‖normP2 N R z‖^2)/2 :=
    Real.sq_sqrt (by positivity)
  have h3 := rowNorm_nonneg (fun w => normP1 N R w/(Real.sqrt 2:ℂ))
    (fun w => normP2 N R w/(Real.sqrt 2:ℂ)) z
  have h4 : 0 ≤ pairNormF N R z := Real.sqrt_nonneg _
  nlinarith

/-- Crossing times, monotonically ordered at every pair of indices. -/
lemma crossingTime_mono {N R i j : ℕ} (hR : 3 ≤ R) (hij : i ≤ j) (hj : j < N) :
    crossingTime N R i ≤ crossingTime N R j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases h : i=j+1
    · rw [h]
    · exact (ih (by omega) (by omega)).trans (crossingTime_strictMono hR hj).le

def InTemplateCell (N R j : ℕ) (t : ℝ) : Prop :=
  j ≤ N ∧ 0 ≤ t ∧ (0 < j → crossingTime N R (j-1) ≤ t) ∧
    (j < N → t ≤ crossingTime N R j)

lemma template_cell_dominates {N R j : ℕ} {t : ℝ} (hR : 3 ≤ R)
    (hc : InTemplateCell N R j t) {i : ℕ} (hi : i ≤ N) :
    modT N R i t ≤ modT N R j t := by
  rcases hc with ⟨hj,ht0,hleft,hright⟩
  by_cases h : i ≤ j
  · have ha : ∀ k ≤ j, (∀ h : k < j, modT N R k t ≤ modT N R (k+1) t) := by
      intro k _ hk
      apply modT_le_succ_of_le_crossing (by omega) (by omega)
      exact (crossingTime_mono hR (by omega : k ≤ j-1) (by omega)).trans (hleft (by omega))
    exact (monotoneOn_of_le_succ (f := fun k => modT N R k t) (s := Set.Iic j)
      (Set.ordConnected_Iic) (fun k _ hk hk1 => ha k hk (by have h : k+1 ≤ j := hk1; omega)))
      (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h
  · have ha : ∀ k, j ≤ k → k < N → modT N R (k+1) t ≤ modT N R k t := by
      intro k hk hkn
      apply modT_succ_le_of_crossing_le (by omega) hkn
      exact (hright (by omega)).trans (crossingTime_mono hR hk hkn)
    have hm : AntitoneOn (fun k => modT N R k t) (Set.Icc j N) := by
      apply antitoneOn_of_succ_le Set.ordConnected_Icc
      intro k _ hk hk1
      exact ha k hk.1 (by have hh : k+1 ≤ N := hk1.2; omega)
    exact hm ⟨le_rfl,hj⟩ ⟨by omega,hi⟩ (by omega)

/-- A largest actual modulus monomial determines a valid cell. This supplies
the required cell for every logarithmic radius, without a sampled partition. -/
lemma exists_template_cell {N R : ℕ} {t : ℝ} (hR : 2 ≤ R) (ht : 0 ≤ t) :
    ∃ j, InTemplateCell N R j t := by
  obtain ⟨j,hj,hmax⟩ := (range (N+1)).exists_max_image (fun i => modT N R i t)
    ⟨0,mem_range.mpr (by omega)⟩
  have hjN : j ≤ N := by have := mem_range.mp hj; omega
  refine ⟨j,hjN,ht,?_,?_⟩
  · intro hj0
    have he := hmax (j-1) (mem_range.mpr (by omega))
    have hjlt : j-1 < N := by omega
    have hratio : modT N R (j-1) t / modT N R j t ≤ 1 :=
      (div_le_one (modT_pos N R j t)).2 he
    have hratio' : modT N R (j-1) t / modT N R ((j-1)+1) t ≤ 1 := by
      simpa only [show (j-1)+1=j by omega] using hratio
    rw [modT_adj_ratio] at hratio' 
    have hz := Real.exp_le_one_iff.mp hratio'
    unfold crossingTime
    have hd := expNat_succ_lt hR hjlt
    have hd' : (expNat N R (j-1+1):ℝ)<expNat N R (j-1) := by exact_mod_cast hd
    apply (div_le_iff₀ (by linarith)).2
    linarith
  · intro hjlt
    have he := hmax (j+1) (mem_range.mpr (by omega))
    have hratio : 1 ≤ modT N R j t / modT N R (j+1) t :=
      (one_le_div (modT_pos N R (j+1) t)).2 he
    rw [modT_adj_ratio] at hratio
    have hz := Real.one_le_exp_iff.mp hratio
    unfold crossingTime
    have hd := expNat_succ_lt hR hjlt
    have hd' : (expNat N R (j+1):ℝ)<expNat N R j := by exact_mod_cast hd
    apply (le_div_iff₀ (by linarith)).2
    linarith

lemma template_cell_old_total {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) :
    ∑ i ∈ (range (N+1)).filter (fun i => i+2 ≤ j),
      modT N R i t / modT N R j t ≤ sigmaNR N R := by
  by_cases hj : 2 ≤ j
  · exact sum_old_modT_ratio_le hR hc.1 (hc.2.2.1 (by omega))
  · have he : (range (N+1)).filter (fun i => i+2 ≤ j) = ∅ := by
      ext i
      simp
      omega
    rw [he,sum_empty]
    unfold sigmaNR; positivity

lemma exp_neg_nat_le_half_pow (n : ℕ) :
    Real.exp (-(n:ℝ)) ≤ (1/2:ℝ)^n := by
  have hE : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hE)
  rw [show -(n:ℝ)=(n:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h _

/-- Uniform future tail on the true cell. -/
lemma template_cell_future_total {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) :
    ∑ i ∈ (range (N+1)).filter (fun i => j+2 ≤ i),
      modT N R i t / modT N R j t ≤ 1e-5 := by
  let S := (range (N+1)).filter (fun i => j+2 ≤ i)
  by_cases hj : j < N
  · have hpoint : ∀ i ∈ S, modT N R i t / modT N R j t ≤
        (1/2:ℝ)^49 * (1/2:ℝ)^(i-j-2) := by
      intro i hi
      have hij : j+2 ≤ i := (mem_filter.mp hi).2
      let q := i-j
      have hqi : j+q=i := by dsimp [q]; omega
      have hh := modT_future_ratio_le (q := q) hR hj (hc.2.2.2 hj) hc.2.1
      rw [hqi] at hh
      have hq : (q:ℝ) = 2 + ((i-j-2:ℕ):ℝ) := by
        exact_mod_cast (show q=2+(i-j-2) by dsimp [q]; omega)
      have hbound : -(q:ℝ)*Lval/2+0.51*Lval ≤ -((49+(i-j-2):ℕ):ℝ) := by
        rw [hq]; push_cast; norm_num [Lval]
        linarith [Nat.cast_nonneg (α:=ℝ) (i-j-2)]
      exact hh.trans ((Real.exp_le_exp.mpr hbound).trans
        (by simpa [pow_add] using exp_neg_nat_le_half_pow (49+(i-j-2))))
    have hinj : Set.InjOn (fun i : ℕ => i-j-2) S := by
      intro a ha b hb h
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      dsimp at h
      omega
    refine (sum_le_sum hpoint).trans ?_
    rw [← mul_sum,← sum_image hinj]
    have htotal : ∑ i ∈ S.image (fun i => i-j-2), (1/2:ℝ)^i ≤ 2 := by
      have hs := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).sum_le_tsum
        (S.image (fun i => i-j-2)) (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)] at hs
      norm_num at hs ⊢; exact hs
    exact (mul_le_mul_of_nonneg_left htotal (by positivity)).trans (by norm_num)
  · have he : S = ∅ := by ext i; simp [S]; omega
    change ∑ i ∈ S, _ ≤ _
    rw [he,sum_empty]; norm_num

lemma sigma_le_small {ψ : MonotoneWeight} {N R : ℕ}
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    sigmaNR N R ≤ 1e-6 := by
  have hpos : 0 ≤ ψ (((N:ℝ)+3)*Lval) := ψ.nonneg _ (mul_nonneg (by positivity) Lval_pos.le)
  have hp0 : 0 ≤ ψ 0 := ψ.nonneg 0 le_rfl
  have hb := ψ.bounded (((N:ℝ)+3)*Lval) (mul_nonneg (by positivity) Lval_pos.le)
  have hdiv : ψ (((N:ℝ)+3)*Lval)/(1+ψ 0) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have he : Real.exp (-Lval/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [Lval])
  have hmult := mul_le_mul hdiv he (Real.exp_pos _).le (by norm_num : (0:ℝ)≤1)
  linarith [show (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2) ≤ 1e-6 by
    nlinarith only [hmult]]

/-- Any collection of non-neighbouring indices charges only the two certified
uniform tails. -/
lemma template_cell_far_sum {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R) (hc : InTemplateCell N R j t)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ N ∧ (i+2 ≤ j ∨ j+2 ≤ i)) :
    ∑ i ∈ S, modT N R i t / modT N R j t ≤ sigmaNR N R + 1e-5 := by
  let a := fun i => modT N R i t / modT N R j t
  have ha : ∀ i, 0 ≤ a i := fun i => div_nonneg (modT_pos _ _ _ _).le (modT_pos _ _ _ _).le
  rw [← sum_filter_add_sum_filter_not S (fun i => i+2 ≤ j) a]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg
      (show S.filter (fun i => i + 2 ≤ j) ⊆ (range (N+1)).filter (fun i => i + 2 ≤ j) from
        fun i hi => mem_filter.mpr ⟨mem_range.mpr (by have h := (hS i (mem_filter.mp hi).1).1; omega),
          (mem_filter.mp hi).2⟩)
      (fun i _ _ => ha i)).trans (template_cell_old_total hR hc)
  · exact (sum_le_sum_of_subset_of_nonneg
      (show S.filter (fun i => ¬ (i + 2 ≤ j)) ⊆ (range (N+1)).filter (fun i => j + 2 ≤ i) from
        fun i hi => mem_filter.mpr ⟨mem_range.mpr (by have h := (hS i (mem_filter.mp hi).1).1; omega),
          ((hS i (mem_filter.mp hi).1).2).resolve_left (mem_filter.mp hi).2⟩)
      (fun i _ _ => ha i)).trans (template_cell_future_total hR hc)

lemma template_cell_total_ratio {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) (hσ : sigmaNR N R ≤ 1e-6) :
    ∑ i ∈ range (N+1), modT N R i t/modT N R j t ≤ 4 := by
  let S := range (N+1)
  let p := fun i : ℕ => i+2 ≤ j ∨ j+2 ≤ i
  let a := fun i => modT N R i t / modT N R j t
  have hfar := template_cell_far_sum hR hc (S.filter p)
    (fun i hi => ⟨by have := mem_range.mp (mem_filter.mp hi).1; omega,(mem_filter.mp hi).2⟩)
  have hmid : ∑ i ∈ S.filter (fun i => ¬ p i), a i ≤ 3 := by
    have hpoint : ∀ i ∈ S.filter (fun i => ¬ p i), a i ≤ 1 := by
      intro i hi
      exact (div_le_one (modT_pos _ _ _ _)).2
        (template_cell_dominates (by omega) hc (by have := mem_range.mp (mem_filter.mp hi).1; omega))
    have hsub : S.filter (fun i => ¬ p i) ⊆ {j-1,j,j+1} := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      dsimp [p] at hh
      simp
      omega
    have hcard : (S.filter (fun i => ¬ p i)).card ≤ 3 := by
      have hh := card_le_card hsub
      exact hh.trans (by
        calc ({j-1,j,j+1} : Finset ℕ).card ≤ ({j,j+1} : Finset ℕ).card+1 := card_insert_le _ _
          _ ≤ 3 := by
            have hh := card_insert_le j ({j+1} : Finset ℕ)
            simp only [Finset.card_singleton] at hh
            omega)
    calc ∑ i ∈ S.filter (fun i => ¬ p i), a i ≤ ∑ _i ∈ S.filter (fun i => ¬ p i), (1:ℝ) :=
        sum_le_sum hpoint
      _ ≤ 3 := by simpa using (show ((S.filter (fun i => ¬ p i)).card:ℝ) ≤ 3 by exact_mod_cast hcard)
  change ∑ i ∈ S,a i ≤ _
  rw [← sum_filter_add_sum_filter_not S p a]
  linarith

lemma template_cell_monomials_total {N R j : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hσ : sigmaNR N R ≤ 1e-6)
    (hc : InTemplateCell N R j (-Real.log ‖z‖)) :
    ∑ i ∈ range (N+1), ‖monomial N R i z‖ ≤ 4*‖monomial N R j z‖ := by
  have h := template_cell_total_ratio hR hc hσ
  rw [← sum_div] at h
  have hh := (div_le_iff₀ (modT_pos N R j _)).mp h
  simpa only [← norm_monomial_eq_modT N R _ hz] using hh

lemma template_cell_same_parity_error {N R j : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hR : 100 ≤ R) (hσ : sigmaNR N R ≤ 1e-6)
    (hc : InTemplateCell N R j (-Real.log ‖z‖)) :
    (Even j → ‖polyP1 N R z-monomial N R j z‖ ≤ 0.01*‖monomial N R j z‖) ∧
    (Odd j → ‖polyP2 N R z-monomial N R j z‖ ≤ 0.01*‖monomial N R j z‖) := by
  have hsum : ∀ (p : ℕ → Prop) [DecidablePred p],
      (∀ i, p i → p j → i≠j → i+2 ≤ j ∨ j+2 ≤ i) → p j →
      ‖(∑ i ∈ (range (N+1)).filter p, monomial N R i z)-monomial N R j z‖ ≤
        0.01*‖monomial N R j z‖ := by
    intro p _ hp hpj
    let A := (range (N+1)).filter p
    have hj : j ∈ A := mem_filter.mpr ⟨mem_range.mpr (by have := hc.1; omega),hpj⟩
    have hfar := template_cell_far_sum hR hc (A.erase j) (fun i hi => by
      have hne := ne_of_mem_erase hi
      have hmem := mem_of_mem_erase hi
      exact ⟨by have := mem_range.mp (mem_filter.mp hmem).1; omega,hp i (mem_filter.mp hmem).2 hpj hne⟩)
    rw [← sum_div] at hfar
    have hnorm := (div_le_iff₀ (modT_pos N R j _)).mp hfar
    have hnorm' : ∑ i ∈ A.erase j, ‖monomial N R i z‖ ≤
        (sigmaNR N R+1e-5)*‖monomial N R j z‖ := by
      simpa only [← norm_monomial_eq_modT N R _ hz] using hnorm
    change ‖(∑ i ∈ A,monomial N R i z)-monomial N R j z‖ ≤ _
    rw [← sum_erase_add A _ hj,add_sub_cancel_right]
    exact (norm_sum_le _ _).trans (hnorm'.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  refine ⟨?_,?_⟩
  · exact hsum Even (fun i hi hj hne => by
      rw [Nat.even_iff] at hi hj
      omega)
  · exact hsum Odd (fun i hi hj hne => by
      rw [Nat.odd_iff] at hi hj
      omega)

/-- Actual pair-norm floor on every cell, including angular cancellations. -/
lemma template_cell_row_lower {N R j : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hN : 1 ≤ N) (hR : 100 ≤ R) (hσ : sigmaNR N R ≤ 1e-6)
    (hc : InTemplateCell N R j (-Real.log ‖z‖)) :
    modT N R j (-Real.log ‖z‖)/6 ≤ pairNormF N R z/2 := by
  have hper := template_cell_same_parity_error hz hR hσ hc
  rw [← norm_monomial_eq_modT N R _ hz]
  let T := ‖monomial N R j z‖
  have T0 : 0 ≤ T := norm_nonneg _
  have hA2 : normA2 N < 2 := by
    have he : Real.exp (-Lval/2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num [Lval])
    linarith [normA2_lt_two_exp N]
  have hcoord : T*(0.99/2) ≤ ‖normP1 N R z‖ ∨ T*(0.99/2) ≤ ‖normP2 N R z‖ := by
    rcases Nat.even_or_odd j with h | h
    · left
      have hl := relative_norm_lower (ε:=0.01) (hper.1 h)
      unfold normP1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (normA1_pos N)]
      apply (le_div_iff₀ (normA1_pos N)).2
      nlinarith [normA1_lt_two N,mul_nonneg T0 (show 0 ≤ 2-normA1 N by linarith [normA1_lt_two N])]
    · right
      have hl := relative_norm_lower (ε:=0.01) (hper.2 h)
      unfold normP2
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (normA2_pos hN)]
      apply (le_div_iff₀ (normA2_pos hN)).2
      nlinarith [mul_nonneg T0 (show 0 ≤ 2-normA2 N by linarith)]
  rw [← actual_pairNormF]
  have h0 := norm_const_gt_one_sixth
  have hs : 0 < Real.sqrt 2 := by positivity
  have hh : T*(0.99/2)/Real.sqrt 2 ≤ rowNorm
      (fun w => normP1 N R w/(Real.sqrt 2:ℂ))
      (fun w => normP2 N R w/(Real.sqrt 2:ℂ)) z := by
    rcases hcoord with h|h
    · exact (div_le_div_of_nonneg_right h hs.le).trans (by
        simpa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using
          rowNorm_ge_first (fun w => normP1 N R w/(Real.sqrt 2:ℂ))
            (fun w => normP2 N R w/(Real.sqrt 2:ℂ)) z)
    · exact (div_le_div_of_nonneg_right h hs.le).trans (by
        simpa [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] using
          rowNorm_ge_second (fun w => normP1 N R w/(Real.sqrt 2:ℂ))
            (fun w => normP2 N R w/(Real.sqrt 2:ℂ)) z)
  have hc' := mul_le_mul_of_nonneg_left h0.le T0
  rw [show T*(0.99/2)/Real.sqrt 2 = 2*(T*(0.99/(4*Real.sqrt 2))) by ring] at hh
  linarith

lemma polyP2_at_zero {N R : ℕ} (hN : Odd N) (hR : 1 ≤ R) :
    polyP2 N R 0 = (coeff N:ℂ) := by
  unfold polyP2
  rw [← show monomial N R N 0=(coeff N:ℂ) by simp [monomial,expNat_eq_zero_at_N]]
  apply sum_eq_single N
  · intro i hi hne
    have hiN : i < N := by have := mem_range.mp (mem_filter.mp hi).1; omega
    have hpos : 0 < expNat N R i := by
      unfold expNat; rw [if_pos hiN]; exact Nat.mul_pos (by norm_num [Lnat]) (pow_pos (by omega) _)
    simp [monomial,zero_pow (ne_of_gt hpos)]
  · intro hh
    exact False.elim (hh (mem_filter.mpr ⟨mem_range.mpr (by omega),hN⟩))
  -- sum_eq_single has RHS monomial N R N 0; the final simplification is definitional.
  
lemma pairNormF_positive_closed {N R : ℕ} (hN : 3 ≤ N) (hodd : Odd N)
    (hR : 100 ≤ R) (hσ : sigmaNR N R ≤ 1e-6)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < pairNormF N R z := by
  by_cases h0 : z=0
  · subst z
    have hP : normP2 N R 0 ≠ 0 := by
      unfold normP2
      rw [polyP2_at_zero hodd (by omega)]
      exact div_ne_zero (by exact_mod_cast ne_of_gt (coeff_pos N)) (by exact_mod_cast ne_of_gt (normA2_pos (by omega : 1≤N)))
    unfold pairNormF
    exact Real.sqrt_pos.mpr (by have := norm_pos_iff.mpr hP; positivity)
  · obtain ⟨j,hc⟩ := exists_template_cell (N:=N) (R:=R) (by omega)
      (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))
    have hh := template_cell_row_lower h0 (by omega) hR hσ hc
    linarith [modT_pos N R j (-Real.log ‖z‖)]

lemma crossingTime_last {N R : ℕ} (hN : 1 ≤ N) : crossingTime N R (N-1) = 1/2 := by
  unfold crossingTime expNat
  rw [if_pos (by omega : N-1<N),show N-1+1=N by omega,if_neg (by omega : ¬N<N)]
  norm_num [Lval,Lnat]

lemma target_modulus_term (ψ : MonotoneWeight) (N R i : ℕ) {z : ℂ}
    (hz : z ≠ 0) :
    ‖((weightB ψ i * coeff i * coeff (i+1) : ℝ):ℂ)*z^expQ N R i‖ =
      weightB ψ i * coeff i * coeff (i+1) *
        Real.exp (-(expQ N R i:ℝ)*(-Real.log ‖z‖)) := by
  have hw : 0 ≤ weightB ψ i := ψ.nonneg _ (mul_nonneg (by positivity) Lval_pos.le)
  have hcoef := mul_nonneg (mul_nonneg hw (coeff_pos i).le) (coeff_pos (i+1)).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef,norm_pow]
  have hlog := Real.exp_log (norm_pos_iff.mpr hz)
  calc
    _ = (weightB ψ i*coeff i*coeff (i+1))*(Real.exp (Real.log ‖z‖))^expQ N R i := by rw [hlog]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma target_modulus_at_t (N R i : ℕ) (t : ℝ) (hR : 1 ≤ R) (hi : i < N) :
    coeff i*coeff (i+1)*Real.exp (-(expQ N R i:ℝ)*t) =
      modT N R i t*modT N R (i+1) t*Real.exp t := by
  unfold coeff modT
  simp only [← Real.exp_add]
  congr 1
  have hn : 1 ≤ expNat N R i + expNat N R (i+1) := by
    have hq := expQ_pos hR hi
    unfold expQ at hq; omega
  unfold expQ
  rw [Nat.cast_sub hn]
  push_cast
  ring

lemma modT_last_const (N R : ℕ) (t s : ℝ) : modT N R N t = modT N R N s := by
  simp [modT,expNat_eq_zero_at_N]

lemma template_cell_eval_le_half {N R j : ℕ} {t : ℝ} (hN : 1 ≤ N) (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) :
    ∃ s : ℝ, s ≤ t ∧ s ≤ 1/2 ∧ InTemplateCell N R j s ∧ modT N R j s = modT N R j t := by
  by_cases hj : j < N
  · have hh := (hc.2.2.2 hj).trans (crossingTime_mono (by omega : 3≤R)
      (by omega : j ≤ N-1) (by omega : N-1<N))
    rw [crossingTime_last hN] at hh
    exact ⟨t,le_rfl,hh,hc,rfl⟩
  · have he : j=N := by have := hc.1; omega
    subst j
    have hh := hc.2.2.1 (by omega)
    rw [crossingTime_last hN] at hh
    refine ⟨1/2,hh,le_rfl,⟨le_rfl,by norm_num,?_,by omega⟩,modT_last_const _ _ _ _⟩
    intro _
    rw [crossingTime_last hN]

lemma exp_half_le_two (t : ℝ) (ht : t ≤ 1/2) : Real.exp t ≤ 2 := by
  have he : Real.exp (1/2) = Real.sqrt (Real.exp 1) := Real.exp_half 1
  refine (Real.exp_le_exp.mpr ht).trans ?_
  rw [he]
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.exp_one_lt_d9]⟩)

lemma modT_sum_le_four {N R j : ℕ} {t : ℝ} (hR : 100 ≤ R)
    (hc : InTemplateCell N R j t) (hσ : sigmaNR N R ≤ 1e-6) :
    ∑ i ∈ range (N+1), modT N R i t ≤ 4*modT N R j t := by
  have h := template_cell_total_ratio hR hc hσ
  rw [← sum_div] at h
  exact (div_le_iff₀ (modT_pos _ _ _ _)).mp h

lemma adjacent_product_sum_bound (a : ℕ → ℝ) (N : ℕ) (S : Finset ℕ)
    (h0 : ∀ i, 0 ≤ a i) (hS : S ⊆ range N) :
    ∑ i ∈ S, a i*a (i+1) ≤ (∑ i ∈ range (N+1), a i)^2 := by
  let b := ∑ i ∈ range (N+1),a i
  calc
    ∑ i ∈ S, a i*a (i+1) ≤ ∑ i ∈ S,a i*b := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => h0 k) (mem_range.mpr
        (by have := mem_range.mp (hS hi); omega))) (h0 i)
    _ ≤ b^2 := by
      rw [← sum_mul,pow_two]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (hS.trans (range_mono (Nat.le_succ _))) (fun i _ _ => h0 i)) (sum_nonneg (fun i _ => h0 i))

lemma template_weighted_adjacent_sum {ψ : MonotoneWeight} {N R j : ℕ} {t u : ℝ}
    (hR : 100 ≤ R) (hc : InTemplateCell N R j t)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    (hu0 : 0 ≤ u) (hu : u ≤ ((j:ℝ)+2)*Lval) :
    ∑ i ∈ selectedEven N, weightB ψ i*modT N R i t*modT N R (i+1) t ≤
      (16.5:ℝ)*(modT N R j t)^2*ψ u := by
  let a := fun i => modT N R i t
  let d := a j
  let S := selectedEven N
  let s := S.filter (fun i => i+2 ≤ j)
  let bstar := ψ (((N:ℝ)+3)*Lval)
  have ha0 : ∀ i, 0 ≤ a i := fun i => (modT_pos _ _ _ _).le
  have hd0 : 0 ≤ d := ha0 j
  have hpu : 0 ≤ ψ u := ψ.nonneg _ hu0
  have hbound : ∀ i, 0 ≤ weightB ψ i := fun i => ψ.nonneg _ (mul_nonneg (by positivity) Lval_pos.le)
  have hsub : S ⊆ range N := filter_subset _ _
  have hbstar : bstar ≤ ψ u := by
    apply ψ.antitone hu0
    have hj : (j:ℝ) ≤ N := by exact_mod_cast hc.1
    nlinarith [Lval_pos]
  have hb0 : 0 ≤ bstar := ψ.nonneg _ (mul_nonneg (by positivity) Lval_pos.le)
  have hold : ∑ i ∈ s, weightB ψ i*a i*a (i+1) ≤ (1/2:ℝ)*d^2*ψ u := by
    have hs : ∑ i ∈ s, a i ≤ sigmaNR N R*d := by
      have hh := sum_le_sum_of_subset_of_nonneg
        (show s ⊆ (range (N+1)).filter (fun i => i + 2 ≤ j) from
          fun i hi => mem_filter.mpr ⟨range_mono (Nat.le_succ _) (hsub (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩)
        (f:=fun i => a i/d) (fun i _ _ => div_nonneg (ha0 _) hd0)
      have h' := hh.trans (template_cell_old_total hR hc)
      rw [← sum_div] at h'
      exact (div_le_iff₀ (modT_pos _ _ _ _)).mp h'
    have hσ2 := older_terms_bound ψ hσ hb0
    calc
      ∑ i ∈ s, weightB ψ i*a i*a (i+1) ≤ ∑ i ∈ s,ψ 0*d*a i := by
        apply sum_le_sum
        intro i hi
        have hwi := ψ.bounded (((i:ℝ)+3)*Lval) (mul_nonneg (by positivity) Lval_pos.le)
        have hiN := mem_range.mp (hsub (mem_filter.mp hi).1)
        have had := template_cell_dominates (by omega) hc (by omega : i+1 ≤ N)
        calc
          _ = (weightB ψ i*a (i+1))*a i := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul hwi had (ha0 _) (ψ.nonneg 0 le_rfl)) (ha0 i)
      _ ≤ (ψ 0*d)*(sigmaNR N R*d) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hs (mul_nonneg (ψ.nonneg 0 le_rfl) hd0)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (show ψ 0*sigmaNR N R ≤ ψ u/2 by linarith) (sq_nonneg d)
        nlinarith only [hh]
  have hrecent : ∑ i ∈ S.filter (fun i => ¬ (i + 2 ≤ j)), weightB ψ i*a i*a (i+1) ≤ 16*d^2*ψ u := by
    let V := S.filter (fun i => ¬ (i + 2 ≤ j))
    have hwi : ∀ i ∈ V, weightB ψ i ≤ ψ u := by
      intro i hi
      apply ψ.antitone hu0
      have hh := (mem_filter.mp hi).2
      have hj : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast (show j ≤ i+1 by omega)
      nlinarith [Lval_pos]
    calc
      ∑ i ∈ V, weightB ψ i*a i*a (i+1) ≤ ∑ i ∈ V, ψ u*(a i*a (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hwi i hi) (mul_nonneg (ha0 i) (ha0 _))
      _ ≤ ψ u*(∑ i ∈ range (N+1),a i)^2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (adjacent_product_sum_bound a N V ha0 ((filter_subset _ _).trans hsub)) hpu
      _ ≤ _ := by
        have hs : ∑ i ∈ range (N+1),a i ≤ 4*d := modT_sum_le_four hR hc (sigma_le_small hσ)
        have hs0 : 0 ≤ ∑ i ∈ range (N+1),a i := sum_nonneg (fun i _ => ha0 i)
        have hsq : (∑ i ∈ range (N+1),a i)^2 ≤ (4*d)^2 := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hsq hpu]
  change ∑ i ∈ S, _ ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun i => i + 2 ≤ j)]
  linarith

lemma actual_variable_target_gate (ψ : MonotoneWeight) {N R : ℕ} (hN : 3 ≤ N)
    (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖tauN ψ N R z‖ ≤ (1/4:ℝ)*Phi ψ (pairNormF N R z/2) := by
  have hrow1 := pairNormF_le_one (R:=R) (by omega : 1≤N) hz
  have hrow0 : 0 ≤ pairNormF N R z := Real.sqrt_nonneg _
  by_cases h0 : z=0
  · subst z
    rw [tauN_zero ψ (by omega),norm_zero]
    exact mul_nonneg (by norm_num) (Phi_nonneg ψ (by linarith) (by linarith))
  · let t := -Real.log ‖z‖
    have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz)
    obtain ⟨j,hc⟩ := exists_template_cell (N:=N) (R:=R) (by omega) ht
    let s := pairNormF N R z/2
    let u := Real.log ((s^2)⁻¹)
    let d := modT N R j t
    have hs : d/6 ≤ s := template_cell_row_lower h0 (by omega) hR (sigma_le_small hσ) hc
    have hs0 : 0 < s := by have hd : 0 < d := modT_pos _ _ _ _; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hu0 : 0 ≤ u := log_inv_sq_nonneg hs0 hs1
    have hnt : (expNat N R j:ℝ)*t ≤ 0.51*Lval := by
      by_cases hj : j < N
      · exact (mul_le_mul_of_nonneg_left (hc.2.2.2 hj) (Nat.cast_nonneg _)).trans
          (expNat_mul_crossingTime_le hR hj)
      · have h : j=N := by have := hc.1; omega
        rw [h,expNat_eq_zero_at_N]; norm_num [Lval]
    have hu : u ≤ ((j:ℝ)+2)*Lval := log_inv_sq_le_cell hs hnt
    obtain ⟨v,hvt,hvhalf,hcv,hdv⟩ := template_cell_eval_le_half (by omega) hR hc
    have hsum : ∑ i ∈ selectedEven N, weightB ψ i * modT N R i v * modT N R (i+1) v ≤
        16.5*d^2*ψ u := by
      have h := template_weighted_adjacent_sum hR hcv hσ hu0 hu
      rwa [hdv] at h
    have hQ : ‖polyQ ψ N R z‖ ≤ 33*d^2*ψ u := by
      unfold polyQ
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ selectedEven N, 2*(weightB ψ i*modT N R i v*modT N R (i+1) v) := by
          apply sum_le_sum
          intro i hi
          have hiN := mem_range.mp ((filter_subset _ _) hi)
          have hwi : 0 ≤ weightB ψ i := ψ.nonneg (((i:ℝ)+3)*Lval) (mul_nonneg (by positivity) Lval_pos.le)
          rw [target_modulus_term ψ N R i h0]
          have he : Real.exp (-(expQ N R i:ℝ)*t) ≤ Real.exp (-(expQ N R i:ℝ)*v) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hvt (neg_nonpos.mpr (Nat.cast_nonneg _)))
          have hc0 : 0 ≤ weightB ψ i*coeff i*coeff (i+1) :=
            mul_nonneg (mul_nonneg hwi (coeff_pos _).le) (coeff_pos _).le
          calc
            _ ≤ (weightB ψ i*coeff i*coeff (i+1))*Real.exp (-(expQ N R i:ℝ)*v) :=
              mul_le_mul_of_nonneg_left he hc0
            _ = weightB ψ i * (modT N R i v*modT N R (i+1) v*Real.exp v) := by
              rw [← target_modulus_at_t N R i v (by omega) hiN]; ring
            _ ≤ _ := by
              have hp := mul_nonneg (modT_pos N R i v).le (modT_pos N R (i+1) v).le
              have hh := mul_le_mul_of_nonneg_left (exp_half_le_two v hvhalf)
                (mul_nonneg hwi hp)
              nlinarith only [hh]
        _ ≤ 33*d^2*ψ u := by rw [← mul_sum]; linarith
    unfold tauN
    rw [norm_mul,show ‖(1e-4:ℂ)‖=(1e-4:ℝ) by
      rw [show (1e-4:ℂ)=((1e-4:ℝ):ℂ) by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]]
    exact lemma_3_1_of_cell_bounds ψ hs0 hs1 (modT_pos _ _ _ _).le hs
      (fun u' hu' => by rw [show u'=u from hu']; linarith)

/-- The complete actual disk template construction and pointwise gate of
paper §§2–3. This defines the specific polynomial functions and derives
all analytic and pointwise data, without assuming a local gate or floor. -/
theorem exists_actual_disk_template (ψ : MonotoneWeight) {N R : ℕ} (hN : 3 ≤ N)
    (hodd : Odd N) (hR : 100 ≤ R)
    (hσ : sigmaNR N R ≤ (1e-6:ℝ)*(ψ (((N:ℝ)+3)*Lval)/(1+ψ 0))*Real.exp (-Lval/2)) :
    ∃ D : DiskTemplate ψ, D.p 0 = normP1 N R ∧ D.p 1 = normP2 N R ∧ D.u = tauN ψ N R := by
  obtain ⟨μ,hμ,hfloor⟩ := exists_pos_floor (pairNormF_cont N R).continuousOn
    (fun z hz => pairNormF_positive_closed hN hodd hR (sigma_le_small hσ)
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hz))
  let p := fun a : Fin 2 => if a=0 then normP1 N R else normP2 N R
  have h0 : p 0 = normP1 N R := by simp [p]
  have h1 : p 1 = normP2 N R := by simp [p]
  have hp : ∀ a, Differentiable ℂ (p a) := by
    intro a
    by_cases h : a=0
    · simp only [p,if_pos h]; exact normP1_diff N R
    · simp only [p,if_neg h]; exact normP2_diff N R
  have hμ1 : μ ≤ 1 := (hfloor 0 (by simp)).trans (pairNormF_le_one (by omega : 1≤N) (by simp))
  refine ⟨{
    p:=p,u:=tauN ψ N R,μ:=μ,μ_pos:=hμ,μ_le_one:=hμ1,
    diff_p:=fun a => (hp a).differentiableOn,
    cont_p:=fun a => (hp a).continuous.continuousOn,
    p_at_one:=?_,
    diff_u:=(tauN_diff ψ N R).differentiableOn,
    p_bound:=?_,
    row_floor:=?_,
    target_gate:=?_
  },h0,h1,rfl⟩
  · intro a
    by_cases h : a=0
    · simp only [p,if_pos h]; exact normP1_one N R
    · simp only [p,if_neg h]; exact normP2_one (by omega : 1≤N)
  · intro a z hz
    have hh := ((mem_unitDisk_iff z).mp hz).le
    by_cases h : a=0
    · simp only [p,if_pos h]; exact norm_P1_le_one N R hh
    · simp only [p,if_neg h]; exact norm_P2_le_one (by omega : 1≤N) hh
  · intro z hz
    rw [h0,h1,actual_pairNormF]
    exact hfloor z (Metric.ball_subset_closedBall hz)
  · intro z hz
    rw [h0,h1,actual_pairNormF]
    exact actual_variable_target_gate ψ hN hR hσ ((mem_unitDisk_iff z).mp hz).le

end
end R427
