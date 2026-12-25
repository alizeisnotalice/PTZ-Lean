import R411.HonzikSimplexBlock
import Mathlib.Data.Int.Log
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def honzikDecay (d : ℤ) : ℝ := (1/2:ℝ)^d.natAbs

lemma honzikDecay_pos (d : ℤ) : 0 < honzikDecay d := by unfold honzikDecay; positivity

lemma honzikDecay_nonneg (d : ℤ) : 0 ≤ honzikDecay d := (honzikDecay_pos d).le

lemma honzikDecay_neg (d : ℤ) : honzikDecay (-d)=honzikDecay d := by simp [honzikDecay]

lemma honzikDecay_nat (k : ℕ) : honzikDecay (k:ℤ)=(1/2:ℝ)^k := by simp [honzikDecay]

lemma honzikDecay_pos_zpow {d : ℤ} (hd : 0 ≤ d) :
    honzikDecay d=(2:ℝ)^(-d) := by
  rw [← Int.natAbs_of_nonneg hd,honzikDecay_nat,zpow_neg,zpow_natCast,div_pow,one_pow,one_div]

lemma honzikDecay_neg_zpow {d : ℤ} (hd : d ≤ 0) :
    honzikDecay d=(2:ℝ)^d := by
  rw [← honzikDecay_neg d,honzikDecay_pos_zpow (by omega),neg_neg]

/-- Every finite subset of the actual shifted integer dyadic lattice
has a universal row sum ≤4. No ad hoc finite-grid truncation assumption. -/
lemma honzikDecay_sum (s : Finset ℤ) : ∑ d ∈ s,honzikDecay d ≤ 4 := by
  let M := 1+∑ d ∈ s,d.natAbs
  let P := (Finset.range M).image (fun k : ℕ=>(k:ℤ))
  let N := (Finset.range M).image (fun k : ℕ=>-(k:ℤ))
  have hsub : s ⊆ P∪N := by
    intro d hd
    have hM : d.natAbs < M := by
      have H := Finset.single_le_sum (f:=Int.natAbs) (fun _ _=>Nat.zero_le _) hd
      omega
    have hmem := Finset.mem_range.mpr hM
    rcases Int.natAbs_eq d with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
  have hP : ∑ d ∈ P,honzikDecay d ≤ 2 := by
    unfold P
    rw [Finset.sum_image (fun x hx y hy h=>by exact_mod_cast h)]
    simp_rw [honzikDecay_nat]
    exact sum_geometric_two_le M
  have hN : ∑ d ∈ N,honzikDecay d ≤ 2 := by
    unfold N
    rw [Finset.sum_image (fun x hx y hy h=>by exact_mod_cast neg_inj.mp h)]
    simp_rw [honzikDecay_neg,honzikDecay_nat]
    exact sum_geometric_two_le M
  have hU : (∑ d ∈ P∪N,honzikDecay d)+(∑ d ∈ P∩N,honzikDecay d)=(∑ d ∈ P,honzikDecay d)+(∑ d ∈ N,honzikDecay d) := Finset.sum_union_inter
  have hI : 0 ≤ ∑ d ∈ P∩N,honzikDecay d := Finset.sum_nonneg (fun _ _=>honzikDecay_nonneg _)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=honzikDecay) hsub (fun _ _ _=>honzikDecay_nonneg _)
  linarith

lemma honzikDecay_sum_inj {J : Type*} (s : Finset J) (f : J→ℤ) (hf : Function.Injective f) :
    ∑ j ∈ s,honzikDecay (f j) ≤ 4 := by
  rw [← Finset.sum_image (fun x hx y hy h=>hf h)]
  exact honzikDecay_sum _

lemma honzikDecay_tsum (u : ℤ) :
    (∑' k : ℕ,ENNReal.ofReal (honzikDecay (u-(k:ℤ))) ) ≤ 4 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _=>honzikDecay_nonneg _)]
  have H := honzikDecay_sum_inj s (fun k : ℕ=>u-(k:ℤ)) (by intro i j h; change u-(i:ℤ)=u-(j:ℤ) at h; omega)
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by norm_num)

lemma honzikDecay_prod_sum (n : ℕ) (J : Finset (Fin n→ℤ)) (p : Fin n→ℤ) :
    ∑ j ∈ J,(∏ i : Fin n,honzikDecay (j i+p i)) ≤ 4^n := by
  let S (i : Fin n) := J.image (fun j=>j i)
  have hsub : J ⊆ Fintype.piFinset S := by
    intro j hj
    exact Fintype.mem_piFinset.mpr (fun i=>Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hF (j : Fin n→ℤ) : 0 ≤ ∏ i : Fin n,honzikDecay (j i+p i) := by
    exact Finset.prod_nonneg (fun _ _=>honzikDecay_nonneg _)
  calc
    _ ≤ ∑ j ∈ Fintype.piFinset S,∏ i : Fin n,honzikDecay (j i+p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hF _)
    _ = ∏ i : Fin n,∑ k ∈ S i,honzikDecay (k+p i) := (Finset.prod_univ_sum S (fun i k=>honzikDecay (k+p i))).symm
    _ ≤ ∏ _i : Fin n,(4:ℝ) := Finset.prod_le_prod
      (fun i hi=>Finset.sum_nonneg (fun _ _=>honzikDecay_nonneg _))
      (fun i hi=>honzikDecay_sum_inj (S i) (fun k=>k+p i) (by intro a b h; change a+p i=b+p i at h; omega))
    _ = _ := by simp

def honzikPhaseChoice (L : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  if k=0 then honzikAvgPhase L t else honzikDiffPhase (L/(2:ℝ)^k) t

lemma honzikPhaseChoice_continuous (L : ℝ) (k : ℕ) : Continuous (honzikPhaseChoice L k) := by
  unfold honzikPhaseChoice
  split_ifs
  · exact honzikAvgPhase_continuous L
  · exact honzikDiffPhase_continuous _

lemma honzikPhaseChoice_norm_le {L : ℝ} (hL : 0 < L) (k : ℕ) (t : ℝ) :
    ‖honzikPhaseChoice L k t‖≤1 := by
  unfold honzikPhaseChoice
  split_ifs
  · exact honzikAvgPhase_norm_le hL t
  · exact (honzikDiffPhase_norm_le (by positivity) t).trans (honzikAvgPhase_norm_le (by positivity) _)

/-- Sharp dyadic two-sided geometric decay (up to universal 2π factor)
on the entire actual frequency interval. The coarse average is only used at
a root chosen no finer than the lowest input frequency. -/
lemma honzikPhaseChoice_decay (M j : ℤ) (hM : 0 ≤ j+M) (k : ℕ) (t : ℝ)
    (ht : (2:ℝ)^j ≤ |t| ∧ |t| ≤ 2*(2:ℝ)^j) :
    ‖honzikPhaseChoice ((2:ℝ)^M) k t‖ ≤ (2*Real.pi)*honzikDecay (j+M-(k:ℤ)) := by
  let L := (2:ℝ)^M
  let r := (2:ℝ)^j
  let a := L/(2:ℝ)^k
  let d : ℤ := j+M-(k:ℤ)
  have ha : 0 < a := by dsimp [a,L]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have ht0 : t≠0 := by intro h; rw [h,abs_zero] at ht; linarith [ht.1]
  have hAR : a*r=(2:ℝ)^d := by
    dsimp [a,L,r,d]
    rw [← zpow_natCast]
    rw [← zpow_sub₀ (by norm_num),← zpow_add₀ (by norm_num)]
    congr 1
    ring
  have hAvg : ‖honzikAvgPhase a t‖ ≤ ((2:ℝ)^d)⁻¹ := by
    apply (honzikAvgPhase_decay ha ht0).trans
    rw [← hAR]
    apply inv_anti₀ (by positivity)
    have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      a*r ≤ a*|t| := mul_le_mul_of_nonneg_left ht.1 ha.le
      _ ≤ Real.pi*(a*|t|) := le_mul_of_one_le_left (by positivity) hπ
      _ = _ := by ring
  have hDiffSmall : ‖honzikDiffPhase a t‖ ≤ (2*Real.pi)*(2:ℝ)^d := by
    apply (honzikDiffPhase_small ha t).trans
    rw [← hAR]
    calc
      _ ≤ Real.pi*a*(2*r) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = _ := by ring
  have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  unfold honzikPhaseChoice
  by_cases hk0 : k=0
  · have hD : 0 ≤ d := by simp [d,hk0,hM]
    rw [if_pos hk0]
    have hE : a=L := by simp [a,hk0]
    change ‖honzikAvgPhase L t‖ ≤ (2*Real.pi)*honzikDecay d
    rw [← hE,honzikDecay_pos_zpow hD,zpow_neg]
    exact hAvg.trans (le_mul_of_one_le_left (by positivity) hπ)
  · rw [if_neg hk0]
    change ‖honzikDiffPhase a t‖ ≤ (2*Real.pi)*honzikDecay d
    by_cases hd : 0 ≤ d
    · rw [honzikDecay_pos_zpow hd,zpow_neg]
      exact ((honzikDiffPhase_norm_le ha t).trans hAvg).trans (le_mul_of_one_le_left (by positivity) hπ)
    · rw [honzikDecay_neg_zpow (le_of_not_ge hd)]
      exact hDiffSmall

end
end R411
