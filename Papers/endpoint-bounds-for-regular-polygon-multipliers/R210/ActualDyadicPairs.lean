import R210.ActualDyadicGrid
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def pairClass {j:ℕ} (i k:CoarseLabel j):ScaleLabel j:=⟨
    Nat.log2 (Nat.dist i.val k.val+1),by
      apply (Nat.log2_lt (by omega)).mpr
      have H:Nat.dist i.val k.val+1≤2^(j+1):=by unfold Nat.dist;omega
      have HH:2^(j+1)<2^(j+2):=Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega⟩

def blockIndex {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):CoarseLabel j:=
    ⟨i.1.val/refineCount m,(Nat.div_le_self _ _).trans_lt i.1.isLt⟩

def blockNear {j:ℕ} (k l:CoarseLabel j):Prop:=Nat.dist k.val l.val≤3
lemma blockNear_sym {j:ℕ} (k l:CoarseLabel j):blockNear k l↔blockNear l k:=by unfold blockNear;rw [Nat.dist_comm]

lemma pair_class_size {j:ℕ} {m:ScaleLabel j} {i k:CoarseLabel j} (H:pairClass i k=m):
    refineCount m≤Nat.dist i.val k.val+1∧Nat.dist i.val k.val+1<2*refineCount m:=by
  have he:(pairClass i k).val=m.val:=congrArg Fin.val H
  change Nat.log2 (Nat.dist i.val k.val+1)=m.val at he
  unfold refineCount
  rw [←he]
  exact ⟨Nat.log2_self_le (by omega),by rw [mul_comm,←pow_succ];exact Nat.lt_log2_self⟩

lemma grid_distance_bounds {h:ℝ} (hh:0<h) {i k:ℕ} {x y:ℝ}
    (hx:x∈gridCell h i) (hy:y∈gridCell h k):
    ((Nat.dist i k:ℝ)-1)*h≤|x-y|∧|x-y|≤((Nat.dist i k:ℝ)+1)*h:=by
  have Hx:gridLeft h i<x∧x≤gridRight h i:=hx
  have Hy:gridLeft h k<y∧y≤gridRight h k:=hy
  unfold gridLeft gridRight at Hx Hy
  rcases le_total i k with hik|hik
  · have hN:Nat.dist i k=k-i:=Nat.dist_eq_sub_of_le hik
    rw [hN,Nat.cast_sub hik]
    constructor
    · exact (show ((k:ℝ)-i-1)*h≤ -(x-y) by linarith [Hx.2,Hy.1]).trans (neg_le_abs (x-y))
    · apply abs_le.mpr
      have H:(i:ℝ) ≤ k:=by exact_mod_cast hik
      constructor
      · linarith [Hx.1,Hy.2]
      · nlinarith [Hx.2,Hy.1,mul_nonneg (sub_nonneg.mpr H) hh.le]
  · have hN:Nat.dist i k=i-k:=by rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hik]
    rw [hN,Nat.cast_sub hik]
    constructor
    · exact (show ((i:ℝ)-k-1)*h≤x-y by linarith [Hy.2,Hx.1]).trans (le_abs_self _)
    · apply abs_le.mpr
      have H:(k:ℝ) ≤ i:=by exact_mod_cast hik
      constructor
      · nlinarith [Hx.1,Hy.2,mul_nonneg (sub_nonneg.mpr H) hh.le]
      · linarith [Hx.2,Hy.1]

lemma dyadic_pair_separation {j:ℕ} {m:ScaleLabel j} {i k:FineLabel j}
    (hi:fineValid m i) (hk:fineValid m k) (HC:pairClass i.1 k.1=m)
    {x y:ℝ} (hx:x∈gridCell (fineH m) (fineIndex m i))
    (hy:y∈gridCell (fineH m) (fineIndex m k)):
    |x-y|≤4*dyadicD m*coarseH j ∧
      ((2 ≤ m.val)→dyadicD m*coarseH j/2≤|x-y|):=by
  have H:=grid_distance_bounds (coarseH_pos j) (fine_cell_subset_coarse m i hi hx) (fine_cell_subset_coarse m k hk hy)
  have HC':=(pair_class_size HC)
  have he:(refineCount m:ℝ)=dyadicD m:=by unfold refineCount dyadicD;norm_num
  have H1:dyadicD m≤(Nat.dist i.1.val k.1.val:ℝ)+1:=by rw [←he];exact_mod_cast HC'.1
  have H2:(Nat.dist i.1.val k.1.val:ℝ)+1<2*dyadicD m:=by rw [←he];exact_mod_cast HC'.2
  have hD:=dyadicD_pos m
  refine ⟨H.2.trans (mul_le_mul_of_nonneg_right (by linarith) (coarseH_pos j).le),?_⟩
  intro hm
  have hD4:4≤dyadicD m:=by
    unfold dyadicD
    calc
      4=(2:ℝ)^2:=by norm_num
      _≤_:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hm
  calc
    _=(dyadicD m/2)*coarseH j:=by ring
    _≤((Nat.dist i.1.val k.1.val:ℝ)-1)*coarseH j:=mul_le_mul_of_nonneg_right (by linarith) (coarseH_pos j).le
    _≤_:=H.1

lemma pair_block_near {j:ℕ} {m:ScaleLabel j} {i k:FineLabel j} (H:pairClass i.1 k.1=m):
    blockNear (blockIndex m i) (blockIndex m k):=by
  have Hm:Nat.dist i.1.val k.1.val+1<2*refineCount m:=(pair_class_size H).2
  unfold blockNear blockIndex
  let D:=refineCount m
  have hD:0<D:=refineCount_pos m
  change Nat.dist (i.1.val/D) (k.1.val/D)≤3
  change Nat.dist i.1.val k.1.val+1<2*D at Hm
  rcases le_total i.1.val k.1.val with Hle|Hle
  · rw [Nat.dist_eq_sub_of_le (Nat.div_le_div_right Hle)]
    rw [Nat.dist_eq_sub_of_le Hle] at Hm
    have Hmod:=Nat.mod_add_div i.1.val D
    have Hmod':=Nat.mod_add_div k.1.val D
    have Ha:=Nat.mod_lt i.1.val hD
    have Hb:=Nat.mod_lt k.1.val hD
    by_contra! Hbad
    have Hc:i.1.val/D+4 ≤ k.1.val/D:=by omega
    have Hmul:=Nat.mul_le_mul_left D Hc
    rw [Nat.mul_add] at Hmul
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (Nat.div_le_div_right Hle)]
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le Hle] at Hm
    have Hmod:=Nat.mod_add_div i.1.val D
    have Hmod':=Nat.mod_add_div k.1.val D
    have Ha:=Nat.mod_lt i.1.val hD
    have Hb:=Nat.mod_lt k.1.val hD
    by_contra! Hbad
    have Hc:k.1.val/D+4 ≤ i.1.val/D:=by omega
    have Hmul:=Nat.mul_le_mul_left D Hc
    rw [Nat.mul_add] at Hmul
    omega

lemma blockNear_card {j:ℕ} (k:CoarseLabel j):
    ((univ.filter (blockNear k)).card:ℝ)≤7:=by
  have H:(univ.filter (blockNear k)).card≤(range 7).card:=by
    apply card_le_card_of_injOn (fun l:CoarseLabel j=>l.val+3-k.val)
    · intro l hl
      apply Finset.mem_range.mpr
      have HH:Nat.dist k.val l.val≤3:=(mem_filter.mp hl).2
      unfold Nat.dist at HH
      omega
    · intro l hl q hq he
      apply Fin.ext
      have HH:Nat.dist k.val l.val≤3:=(mem_filter.mp hl).2
      have HH':Nat.dist k.val q.val≤3:=(mem_filter.mp hq).2
      unfold Nat.dist at HH HH'
      change l.val+3-k.val=q.val+3-k.val at he
      omega
  rw [card_range] at H
  exact_mod_cast H

end
end R210.Actual
