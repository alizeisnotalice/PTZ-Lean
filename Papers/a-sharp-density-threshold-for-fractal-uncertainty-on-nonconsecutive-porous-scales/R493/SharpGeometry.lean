import R493.PaperStatement
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

def reciprocalConstant (ν : ℝ) : ℝ := (1/2-2*ν)/4

lemma reciprocalConstant_pos {ν : ℝ} (hν : ν < 1/4) :
    0 < reciprocalConstant ν := by unfold reciprocalConstant; linarith
lemma reciprocalConstant_le_half {ν : ℝ} (hν : 0 ≤ ν) :
    reciprocalConstant ν ≤ 1/2 := by unfold reciprocalConstant; linarith

lemma unitVec_exists (d : ℕ) (hd : 1 ≤ d) :
    ∃ e : DVec d, ‖e‖=1 := by
  let j : Fin d := ⟨0,by omega⟩
  exact ⟨EuclideanSpace.single j (1:ℝ),by simp⟩

/-- One of the two signed shifts is at least t from the origin. -/
lemma signed_shift_far {d : ℕ} (x e : DVec d) (he : ‖e‖=1)
    (t : ℝ) (ht : 0 ≤ t) :
    t ≤ ‖x+t•e‖ ∨ t ≤ ‖x-t•e‖ := by
  have hdiff : (x+t•e)-(x-t•e)=(2*t)•e := by
    rw [show (2*t:ℝ)=t+t by ring,add_smul]
    abel
  have hh := norm_sub_le (x+t•e) (x-t•e)
  rw [hdiff,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*t)] at hh
  by_cases h : t ≤ ‖x+t•e‖
  · exact Or.inl h
  · right
    have hh' := lt_of_not_ge h
    linarith

lemma closedBall_linePorous {d : ℕ} {ν s R : ℝ}
    (hν : 0 < ν) (hν' : ν < 1/4) (hR : 0 < R)
    (hs : s ≤ (1/2-2*ν)*R) :
    LinePorous (Metric.closedBall (0:DVec d) s) ν R := by
  intro x e he
  let t : ℝ := (1/2-ν)*R
  have ht : 0 ≤ t := by dsimp [t]; exact mul_nonneg (by linarith) hR.le
  obtain hfar | hfar := signed_shift_far x e he t ht
  · refine ⟨t,?_,?_,?_⟩
    · rw [abs_of_nonneg ht]
      dsimp [t]
      nlinarith
    · intro y hy
      have hd := dist_triangle y (x+t•e) x
      have hcenter : dist (x+t•e) x=t := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,he,mul_one]
      rw [hcenter] at hd
      rw [Metric.mem_ball] at hy ⊢
      dsimp [t] at hd
      linarith
    · apply Set.disjoint_left.mpr
      intro y hy hsY
      rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hy
      rw [Metric.mem_closedBall,dist_zero_right] at hsY
      have hsum := norm_sub_le (x+t•e) y
      have hh := norm_add_le ((x+t•e)-y) y
      rw [sub_add_cancel] at hh
      dsimp [t] at hfar ⊢
      dsimp [t] at hh hy
      nlinarith
  · refine ⟨-t,?_,?_,?_⟩
    · rw [abs_neg,abs_of_nonneg ht]
      dsimp [t]
      nlinarith
    · intro y hy
      have hd := dist_triangle y (x+(-t)•e) x
      have hcenter : dist (x+(-t)•e) x=t := by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ht,he,mul_one]
      rw [hcenter] at hd
      rw [Metric.mem_ball] at hy ⊢
      dsimp [t] at hd
      linarith
    · apply Set.disjoint_left.mpr
      intro y hy hsY
      rw [Metric.mem_ball,dist_comm,dist_eq_norm,neg_smul,←sub_eq_add_neg] at hy
      rw [Metric.mem_closedBall,dist_zero_right] at hsY
      have hh := norm_add_le ((x-t•e)-y) y
      rw [sub_add_cancel] at hh
      dsimp [t] at hfar hh hy
      nlinarith

lemma line_to_ballPorous {d : ℕ} {ν R : ℝ} {Y : Set (DVec d)}
    (hd : 1 ≤ d) (h : LinePorous Y ν R) : BallPorous Y ν R := by
  obtain ⟨e,he⟩ := unitVec_exists d hd
  intro x
  obtain ⟨s,_,hsub,hdisj⟩ := h x e he
  exact ⟨x+s•e,hsub,hdisj⟩

lemma closedBall_subset_box {d : ℕ} {s R : ℝ} (hs : s ≤ R) :
    Metric.closedBall (0:DVec d) s ⊆ coordBox R := by
  intro x hx j
  have hx' : ‖x‖ ≤ s := by simpa [Metric.mem_closedBall] using hx
  have hcoord : ‖x j‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    have hh : ‖x j‖^2 ≤ ∑ i,‖x i‖^2 :=
      Finset.single_le_sum (f:=fun i => ‖x i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hsum : 0 ≤ ∑ i,‖x i‖^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [Real.sq_sqrt hsum,Real.sqrt_nonneg (∑ i,‖x i‖^2),norm_nonneg (x j)]
  exact le_trans (by simpa [Real.norm_eq_abs] using hcoord) (hx'.trans hs)

def sharpA (a : ℝ) (N : ℕ) := Finset.range (min N (⌊a*N⌋₊+1))
def sharpB (a : ℝ) (N : ℕ) := Finset.Ico ⌊a*N⌋₊ N

lemma sharpA_card (a : ℝ) (N : ℕ) (ha : a ≤ 1) :
    a*N ≤ (sharpA a N).card := by
  have hn : a*N ≤ N := by nlinarith
  have hf := Nat.lt_floor_add_one (a*N)
  simp only [sharpA,Finset.card_range,Nat.cast_min,Nat.cast_succ,Nat.cast_add,Nat.cast_one]
  exact le_min hn (le_of_lt hf)

lemma sharpB_card (a b : ℝ) (N : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hab : a+b ≤ 1) : b*N ≤ (sharpB a N).card := by
  have hf := Nat.floor_le (show 0 ≤ a*N by positivity)
  have hh : ⌊a*N⌋₊ ≤ N := by exact_mod_cast (hf.trans (show a*N ≤ N by nlinarith))
  rw [sharpB,Nat.card_Ico,Nat.cast_sub hh]
  nlinarith [mul_nonneg (show 0 ≤ 1-a-b by linarith) (Nat.cast_nonneg N)]

lemma sharpA_index (a : ℝ) (N i : ℕ) (ha : 0 ≤ a) (hi : i ∈ sharpA a N) :
    i < N ∧ (i:ℝ) ≤ a*N := by
  have hi' := Finset.mem_range.mp hi
  have h₁ : i < N := lt_of_lt_of_le hi' (min_le_left _ _)
  have h₂ : i ≤ ⌊a*N⌋₊ := by
    have := lt_of_lt_of_le hi' (min_le_right _ _)
    omega
  exact ⟨h₁,(Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))⟩

lemma sharpB_index (a : ℝ) (N j : ℕ) (hj : j ∈ sharpB a N) :
    j < N ∧ a*N-1 ≤ (j:ℝ) := by
  rw [sharpB,Finset.mem_Ico] at hj
  have hf := Nat.lt_floor_add_one (a*N)
  have hj' : (⌊a*N⌋₊:ℝ) ≤ j := Nat.cast_le.mpr hj.1
  exact ⟨hj.2,by linarith⟩

def reciprocalClock (a : ℝ) (N : ℕ) : ℝ := (2:ℝ)^(a*N)

lemma reciprocalClock_pos (a : ℝ) (N : ℕ) :
    0 < reciprocalClock a N := by unfold reciprocalClock; positivity

lemma reciprocalClock_range (a : ℝ) (N : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    1 ≤ reciprocalClock a N ∧ reciprocalClock a N ≤ (2:ℝ)^N := by
  constructor
  · unfold reciprocalClock
    calc
      1 = (2:ℝ)^(0:ℝ) := by simp
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
  · unfold reciprocalClock
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

theorem reciprocalBall_geometry (d N : ℕ) (ν a b : ℝ) (hd : 1 ≤ d)
    (hν : 0 < ν) (hν' : ν < 1/4) (ha : 0 ≤ a) (ha' : a ≤ 1) (hab : a+b ≤ 1) :
    let c := reciprocalConstant ν
    let T := reciprocalClock a N
    let X := Metric.closedBall (0:DVec d) (c/T)
    let Y := Metric.closedBall (0:DVec d) (c*T)
    0 < c/T ∧ 0 < c*T ∧ X ⊆ coordBox 1 ∧ Y ⊆ coordBox ((2:ℝ)^N) ∧
    GoodScales ν N X Y (sharpA a N) (sharpB a N) ∧
      a*N ≤ (sharpA a N).card ∧ b*N ≤ (sharpB a N).card := by
  dsimp only
  have hc := reciprocalConstant_pos hν'
  have hc' := reciprocalConstant_le_half hν.le
  have hT := reciprocalClock_pos a N
  have hrange := reciprocalClock_range a N ha ha'
  refine ⟨by positivity,by positivity,closedBall_subset_box (?_),closedBall_subset_box (?_),?_,
    sharpA_card a N ha',sharpB_card a b N ha ha' hab⟩
  · exact (div_le_iff₀ hT).mpr (by linarith [hrange.1])
  · calc
      reciprocalConstant ν*reciprocalClock a N ≤ 1*reciprocalClock a N :=
        mul_le_mul_of_nonneg_right (by linarith) hT.le
      _ ≤ _ := by simpa using hrange.2
  refine ⟨fun i hi => Finset.mem_range.mpr (sharpA_index a N i ha hi).1,
    fun j hj=> Finset.mem_range.mpr (sharpB_index a N j hj).1,?_,?_⟩
  · intro i hi
    have hh := (sharpA_index a N i ha hi).2
    have hR : 0 < (2:ℝ)^(-((i:ℤ)+1)) := by positivity
    apply line_to_ballPorous hd
    apply closedBall_linePorous hν hν' hR
    have hdya : (2:ℝ)^(-((i:ℤ)+1)) ≥ (1/2)/reciprocalClock a N := by
      rw [←Real.rpow_intCast]
      have heq : ((-((i:ℤ)+1):ℤ):ℝ) = -(i:ℝ)-1 := by push_cast; ring
      rw [heq]
      calc
        (2:ℝ)^(-(i:ℝ)-1) ≥ (2:ℝ)^(-(a*N)-1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := by
          unfold reciprocalClock
          rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num),
            show (2:ℝ)^(-(1:ℝ))=1/2 by rw [Real.rpow_neg (by norm_num),Real.rpow_one]; norm_num]
          ring
    have hnn : 0 ≤ 1/2-2*ν := by linarith
    calc
      reciprocalConstant ν/reciprocalClock a N ≤ (1/2-2*ν)*((1/2)/reciprocalClock a N) := by
        unfold reciprocalConstant
        rw [←mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hT.le
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hdya hnn
  · intro j hj
    have hh := (sharpB_index a N j hj).2
    have hR : 0 < (2:ℝ)^j := by positivity
    apply closedBall_linePorous hν hν' hR
    have hdya : reciprocalClock a N/2 ≤ (2:ℝ)^j := by
      rw [←Real.rpow_natCast]
      calc
        reciprocalClock a N/2 = (2:ℝ)^(a*N-1) := by
          unfold reciprocalClock
          rw [sub_eq_add_neg,Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num),Real.rpow_one]
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hh
    have hnn : 0 ≤ 1/2-2*ν := by linarith
    calc
      reciprocalConstant ν*reciprocalClock a N ≤ (1/2-2*ν)*(reciprocalClock a N/2) := by
        unfold reciprocalConstant
        nlinarith [mul_nonneg hnn hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hdya hnn

end
end R493
