import R411.MainTwoIngredients
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- Even-binomial coefficient budget for a two-child martingale average.
The sharp factor (2m−1) may be replaced by 2m without changing the
logarithmic rate. This proof is entirely finite. -/
lemma honzikChoose_even_le (m k : ℕ) (hk : k ≤ m) :
    ((2*m).choose (2*k) : ℝ)  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k := by
  induction k with
  | zero => simp
  | succ k IH =>
    have hk' : k ≤ m := by omega
    have H := IH hk'
    have H1 : ((2*m).choose (2*k+1) : ℝ)*(2*(k:ℝ)+1) =
        ((2*m).choose (2*k) : ℝ)*(2*(m:ℝ)-2*(k:ℝ)) := by
      have hh := Nat.choose_succ_right_eq (2*m) (2*k)
      have hh' : 2*k ≤ 2*m := by omega
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hh'] at HC
      exact HC
    have H2 : ((2*m).choose (2*k+2) : ℝ)*(2*(k:ℝ)+2) =
        ((2*m).choose (2*k+1) : ℝ)*(2*(m:ℝ)-2*(k:ℝ)-1) := by
      have hh := Nat.choose_succ_right_eq (2*m) (2*k+1)
      have hh' : 2*k+1 ≤ 2*m := by omega
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hh'] at HC
      linarith
    have H3 : (m.choose (k+1) : ℝ)*((k:ℝ)+1)=(m.choose k : ℝ)*((m:ℝ)-(k:ℝ)) := by
      have hh := Nat.choose_succ_right_eq m k
      have HC := congrArg (fun n : ℕ=>(n:ℝ)) hh
      push_cast [Nat.cast_sub hk'] at HC
      exact HC
    have hD : 0<(2*(k:ℝ)+1)*(2*(k:ℝ)+2) := by positivity
    have hD1 : 0 ≤ 2*(m:ℝ)-2*(k:ℝ) := by
      have H : (k:ℝ) ≤ m := by exact_mod_cast hk'
      linarith
    have hD2 : 0 ≤ 2*(m:ℝ)-2*(k:ℝ)-1 := by
      have H : (k:ℝ)+1 ≤ m := by exact_mod_cast hk
      linarith
    change ((2*m).choose (2*(k+1)) : ℝ)  ≤  _
    rw [show 2*(k+1)=2*k+2 by omega,pow_succ]
    apply le_of_mul_le_mul_right (show _ ≤ _ from ?_) hD
    calc
      _ = ((2*m).choose (2*k) : ℝ)*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)-2*(k:ℝ)-1) := by
        linear_combination (2*(k:ℝ)+1)*H2 + (2*(m:ℝ)-2*(k:ℝ)-1)*H1
      _  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)-2*(k:ℝ)-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hD1) hD2
      _  ≤  (m.choose k : ℝ)*(2*(m:ℝ))^k*(2*(m:ℝ)-2*(k:ℝ))*(2*(m:ℝ)*(2*(k:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hk0 : 0 ≤ (k:ℝ) := by positivity
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) hk0]
      _ = _ := by
        linear_combination -(4*(m:ℝ)*(2*(m:ℝ))^k*(2*(k:ℝ)+1))*H3

lemma honzikSum_pair {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m), f i =
      ∑ i ∈ Finset.range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m IH =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, IH, Finset.sum_range_succ]
    abel

/-- The scalar moment estimate; valid also for signed real a,b. -/
lemma honzikEven_scalar (m : ℕ) (a b : ℝ) :
    ((a+b)^(2*m)+(a-b)^(2*m))/2 ≤ (a^2+2*(m:ℝ)*b^2)^m := by
  let f : ℕ → ℝ := fun k =>
    (b^k*a^(2*m-k)*((2*m).choose k:ℝ) +
      (-b)^k*a^(2*m-k)*((2*m).choose k:ℝ))/2
  have hEven (i : ℕ) : f (2*i) =
      (b^2)^i*(a^2)^(m-i)*((2*m).choose (2*i):ℝ) := by
    dsimp [f]
    rw [show 2*m-2*i = 2*(m-i) by omega, pow_mul, pow_mul,
      show (-b)^(2*i) = (b^2)^i by rw [pow_mul]; ring_nf]
    ring
  have hOdd (i : ℕ) : f (2*i+1) = 0 := by
    dsimp [f]
    rw [pow_succ (-b), pow_mul (-b),
      show (-b)^2 = b^2 by ring, pow_succ b, pow_mul b]
    ring
  have hExp : ((a+b)^(2*m)+(a-b)^(2*m))/2 =
      ∑ i ∈ Finset.range (m+1),
        (b^2)^i*(a^2)^(m-i)*((2*m).choose (2*i):ℝ) := by
    rw [add_comm a b, sub_eq_add_neg, add_comm a (-b), add_pow, add_pow,
      ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    change ∑ k ∈ Finset.range (2*m+1), f k = _
    rw [Finset.sum_range_succ, honzikSum_pair, hEven, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hEven,hOdd,add_zero]
  rw [hExp, add_comm (a^2), add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have H := honzikChoose_even_le m i hi'
  have h := mul_le_mul_of_nonneg_left H
    (show 0 ≤ (b^2)^i*(a^2)^(m-i) by positivity)
  rw [mul_pow]
  calc
    _ ≤ (b^2)^i*(a^2)^(m-i)*((m.choose i:ℝ)*(2*(m:ℝ))^i) := h
    _ = _ := by ring

/-- Squared even moment: the square of the finite ℓ^{2m} norm. -/
def honzikMomentSq {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) : ℝ :=
  (∑ i ∈ s, (x i)^ (2*m))^(1/(m:ℝ))

lemma honzikMoment_nonneg {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) :
    0 ≤ honzikMomentSq m s x := by
  unfold honzikMomentSq
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun i hi=> by rw [pow_mul]; positivity)) _

lemma honzikSum_even_nonneg {I : Type*} (m : ℕ) (s : Finset I) (x : I → ℝ) :
    0 ≤ ∑ i ∈ s, x i ^ (2*m) := by
  apply Finset.sum_nonneg
  intro i hi
  rw [pow_mul]
  positivity

/-- Strong smoothness at the dyadic midpoint, including empty label set. -/
lemma honzikMoment_midpoint {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x y : I → ℝ) :
    (honzikMomentSq m s (fun i=>x i+y i)+
      honzikMomentSq m s (fun i=>x i-y i))/2
      ≤ honzikMomentSq m s x+2*(m:ℝ)*honzikMomentSq m s y := by
  let A := ∑ i ∈ s, (x i+y i)^(2*m)
  let B := ∑ i ∈ s, (x i-y i)^(2*m)
  let C := ∑ i ∈ s, ((x i)^2+2*(m:ℝ)*(y i)^2)^m
  have hA : 0 ≤ A := honzikSum_even_nonneg m s _
  have hB : 0 ≤ B := honzikSum_even_nonneg m s _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have hp0 : 0 ≤ 1/(m:ℝ) := by positivity
  have hp1 : 1/(m:ℝ) ≤ 1 := (div_le_one (by positivity)).2 hmR
  have hconc := Real.concaveOn_rpow hp0 hp1
  have hJ : (1/2:ℝ) • A^(1/(m:ℝ))+(1/2:ℝ) • B^(1/(m:ℝ))
      ≤ ((1/2:ℝ) • A+(1/2:ℝ) • B)^(1/(m:ℝ)) :=
    hconc.2 (show A∈Set.Ici (0:ℝ) from hA) (show B∈Set.Ici (0:ℝ) from hB)
      (by norm_num) (by norm_num) (by norm_num)
  have h1 : (A^(1/(m:ℝ))+B^(1/(m:ℝ)))/2 ≤ ((A+B)/2)^(1/(m:ℝ)) := by
    dsimp only [smul_eq_mul] at hJ
    convert hJ using 1 <;> ring_nf
  have h2 : (A+B)/2 ≤ C := by
    dsimp [A,B,C]
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← div_eq_mul_inv]
    exact honzikEven_scalar m (x i) (y i)
  have hM := Real.Lp_add_le_of_nonneg s
     (f := fun i=>(x i)^2) (g := fun i=>2*(m:ℝ)*(y i)^2)
     hmR (by intros; positivity) (by intros; positivity)
  simp only [Real.rpow_natCast] at hM
  change C^(1/(m:ℝ)) ≤ _ at hM
  have hX : ∑ i ∈ s, ((x i)^2)^m = ∑ i ∈ s, (x i)^(2*m) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_mul]
  have hY : ∑ i ∈ s, (2*(m:ℝ)*(y i)^2)^m =
      (2*(m:ℝ))^m * ∑ i ∈ s, (y i)^(2*m) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,pow_mul]
  rw [hX,hY,Real.mul_rpow (by positivity) (honzikSum_even_nonneg m s y),
    one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at hM
  unfold honzikMomentSq
  exact h1.trans ((Real.rpow_le_rpow (by positivity) h2 hp0).trans hM)

lemma honzikMoment_coordinate_le {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x : I → ℝ) (i : I) (hi : i ∈ s) :
    (x i)^2 ≤ honzikMomentSq m s x := by
  unfold honzikMomentSq
  have h := Finset.single_le_sum
    (f := fun j=>x j^(2*m))
    (s:=s) (fun j hj=>show 0≤ x j^(2*m) by rw [pow_mul]; positivity) hi
  change x i^(2*m) ≤ ∑ j∈s, x j^(2*m) at h
  rw [pow_mul] at h
  have H := Real.rpow_le_rpow
    (show 0 ≤ ((x i)^2)^m by positivity) h (show 0 ≤ 1/(m:ℝ) by positivity)
  rwa [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at H

lemma honzikMoment_bounded {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (x : I → ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i ∈ s, |x i| ≤ b) :
    honzikMomentSq m s x ≤ (s.card:ℝ)^(1/(m:ℝ))*b^2 := by
  unfold honzikMomentSq
  have H : ∑ i ∈ s, x i^(2*m) ≤ (s.card:ℝ)*(b^2)^m := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hx := h i hi
    have hAbsSq : |x i|^2 = (x i)^2 := sq_abs _
    rw [← hAbsSq]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have K := Real.rpow_le_rpow (honzikSum_even_nonneg m s x) H
    (show 0 ≤ 1/(m:ℝ) by positivity)
  rwa [Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.pow_rpow_inv_natCast (by positivity) (by omega : m≠0), ← one_div] at K

def honzikTreeEnergy {I : Type*} (m : ℕ) (s : Finset I)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (g k j))/((2:ℝ)^k)

def honzikTreeDiff {I : Type*} (g : ℕ → ℕ → I → ℝ) (k j : ℕ) (i : I) : ℝ :=
  (g (k+1) (2*j) i-g (k+1) (2*j+1) i)/2

/-- Exact dyadic tree recursion, with the normalized integral over the root. -/
lemma honzikTree_step {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ)
    (hAvg : ∀ j ∈ Finset.range (2^k), ∀ i,
      g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeEnergy m s g (k+1) ≤ honzikTreeEnergy m s g k+
      2*(m:ℝ)*(∑ j ∈ Finset.range (2^k),
        honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k) := by
  have hLocal (j : ℕ) (hj : j ∈ Finset.range (2^k)) :
      (honzikMomentSq m s (g (k+1) (2*j))+
       honzikMomentSq m s (g (k+1) (2*j+1)))/2 ≤
       honzikMomentSq m s (g k j)+2*(m:ℝ)*honzikMomentSq m s (honzikTreeDiff g k j) := by
    have H := honzikMoment_midpoint m hm s (g k j) (honzikTreeDiff g k j)
    have hP : (fun i=>g k j i+honzikTreeDiff g k j i) = g (k+1) (2*j) := by
      funext i
      rw [hAvg j hj i,honzikTreeDiff]
      ring
    have hM : (fun i=>g k j i-honzikTreeDiff g k j i) = g (k+1) (2*j+1) := by
      funext i
      rw [hAvg j hj i,honzikTreeDiff]
      ring
    rwa [hP,hM] at H
  have H := Finset.sum_le_sum hLocal
  unfold honzikTreeEnergy
  rw [pow_succ (2:ℕ), mul_comm (2^k) 2,honzikSum_pair,pow_succ (2:ℝ)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have h' : ∀ (a b : ℝ), a / (2^k*2) = (a/2)/(2^k) := by
    intro a b
    ring
  rw [h' _ 0]
  have HE : (∑ j ∈ Finset.range (2^k), (honzikMomentSq m s (g (k+1) (2*j))+
        honzikMomentSq m s (g (k+1) (2*j+1))))/2 =
       ∑ j ∈ Finset.range (2^k), (honzikMomentSq m s (g (k+1) (2*j))+
        honzikMomentSq m s (g (k+1) (2*j+1)))/2 := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [HE, ← add_div]
  exact div_le_div_of_nonneg_right H (by positivity)

lemma honzikTree_telescope {I : Type*} (m : ℕ) (hm : 1 ≤ m)
    (s : Finset I) (g : ℕ → ℕ → I → ℝ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeEnergy m s g K ≤ honzikTreeEnergy m s g 0+
      2*(m:ℝ)*∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k) := by
  induction K with
  | zero => simp
  | succ K IH =>
    have h0 := IH (fun k hk=>hAvg k (by omega))
    have h1 := honzikTree_step m hm s g K (hAvg K (by omega))
    rw [Finset.sum_range_succ,mul_add]
    rw [mul_div_assoc] at h1
    linarith

def honzikMaxSq {I : Type*} (s : Finset I) (hs : s.Nonempty) (x : I → ℝ) : ℝ :=
  s.sup' hs (fun i=>(x i)^2)

lemma honzikMaxSq_nonneg {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℝ) : 0 ≤ honzikMaxSq s hs x := by
  obtain ⟨i,hi⟩ := hs
  exact (sq_nonneg (x i)).trans (Finset.le_sup' (fun i=>x i^2) hi)

lemma honzikMaxSq_le_moment {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (hs : s.Nonempty) (x : I → ℝ) :
    honzikMaxSq s hs x ≤ honzikMomentSq m s x :=
  Finset.sup'_le hs _ (fun i hi=>honzikMoment_coordinate_le m hm s x i hi)

lemma honzikMoment_le_maxSq {I : Type*} (m : ℕ) (hm : 1 ≤ m) (s : Finset I)
    (hs : s.Nonempty) (x : I → ℝ) :
    honzikMomentSq m s x ≤ (s.card:ℝ)^(1/(m:ℝ))*honzikMaxSq s hs x := by
  have hx := honzikMaxSq_nonneg s hs x
  have H := honzikMoment_bounded m hm s x (Real.sqrt (honzikMaxSq s hs x))
      (Real.sqrt_nonneg _) (fun i hi=>by
        have H := Finset.le_sup' (fun j=>x j^2) hi
        calc
          |x i| = Real.sqrt ((x i)^2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ _ := Real.sqrt_le_sqrt H)
  rwa [Real.sq_sqrt hx] at H

def honzikTreeMaxEnergy {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (g k j))/((2:ℝ)^k)

lemma honzikTreeMax_le_energy {I : Type*} (m : ℕ) (hm : 1 ≤ m)
    (s : Finset I) (hs : s.Nonempty) (g : ℕ → ℕ → I → ℝ) (k : ℕ) :
    honzikTreeMaxEnergy s hs g k ≤ honzikTreeEnergy m s g k :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>honzikMaxSq_le_moment m hm s hs (g k j)))
    (by positivity)

/-- Finite dyadic maximum energy with the actual log N cost, not an abstract
square-function hypothesis. The differences are the actual two-child ones. -/
theorem honzikTree_logMax {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℝ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
       g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    honzikTreeMaxEnergy s hs g K ≤
      (12/Real.log 2)*Real.log (2+(s.card:ℝ))*
       (honzikMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
         (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff g k j))/((2:ℝ)^k)) := by
  have hn : 1 ≤ (s.card:ℝ) := by exact_mod_cast hs.card_pos
  obtain ⟨J,hJ,hlog⟩ := katzDepth_log (s.card:ℝ) hn
  let m := J+1
  have hm : 1 ≤ m := by omega
  have hp : (s.card:ℝ)^(1/(m:ℝ)) ≤ 2 := by
    have H : (s.card:ℝ) ≤ (2:ℝ)^m := hJ.trans (by dsimp [m]; rw [pow_succ]; linarith [show 0≤(2:ℝ)^J by positivity])
    have T := Real.rpow_le_rpow (by positivity) H (show 0 ≤ 1/(m:ℝ) by positivity)
    rwa [one_div,Real.pow_rpow_inv_natCast (by norm_num) (by omega : m≠0), ← one_div] at T
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmLog : (m:ℝ) ≤ (3/Real.log 2)*Real.log (2+(s.card:ℝ)) := by
    simpa [m] using hlog
  have hOne (x : I → ℝ) : honzikMomentSq m s x ≤ 2*honzikMaxSq s hs x :=
    (honzikMoment_le_maxSq m hm s hs x).trans
       (mul_le_mul_of_nonneg_right hp (honzikMaxSq_nonneg s hs x))
  let B := ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff g k j))/((2:ℝ)^k)
  have hB : 0 ≤ B := by
    dsimp [B]
    apply Finset.sum_nonneg
    intro k hk
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg (fun j hj=>honzikMaxSq_nonneg s hs _)
  have hT : ∑ k ∈ Finset.range K,
        (∑ j ∈ Finset.range (2^k), honzikMomentSq m s (honzikTreeDiff g k j))/((2:ℝ)^k)
       ≤ 2*B := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>hOne _)) (by positivity)
  have h0 : honzikTreeEnergy m s g 0 ≤ 2*honzikMaxSq s hs (g 0 0) := by
    simpa [honzikTreeEnergy] using hOne (g 0 0)
  have hE := (honzikTreeMax_le_energy m hm s hs g K).trans (honzikTree_telescope m hm s g K hAvg)
  let A := honzikMaxSq s hs (g 0 0)
  have hA : 0 ≤ A := honzikMaxSq_nonneg s hs _
  have hAB := add_nonneg hA hB
  change honzikTreeMaxEnergy s hs g K ≤ (12/Real.log 2)*Real.log (2+(s.card:ℝ))*(A+B)
  calc
    _ ≤ 2*A+2*(m:ℝ)*(2*B) :=
      hE.trans (add_le_add h0 (mul_le_mul_of_nonneg_left hT (by positivity)))
    _ ≤ 4*(m:ℝ)*(A+B) := by
      nlinarith [mul_nonneg (show 0≤(m:ℝ)-1 by linarith) hA]
    _ ≤ 4*((3/Real.log 2)*Real.log (2+(s.card:ℝ)))*(A+B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmLog (by norm_num)) hAB
    _ = _ := by ring

def honzikComplexMaxSq {I : Type*} (s : Finset I) (hs : s.Nonempty) (x : I → ℂ) : ℝ :=
  s.sup' hs (fun i=>‖x i‖^2)

lemma honzikComplexMaxSq_nonneg {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) : 0 ≤ honzikComplexMaxSq s hs x := by
  obtain ⟨i,hi⟩ := hs
  exact (sq_nonneg ‖x i‖).trans (Finset.le_sup' (fun i=>‖x i‖^2) hi)

lemma honzikComplexMaxSq_re_im {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikComplexMaxSq s hs x ≤ honzikMaxSq s hs (fun i=>(x i).re)+
      honzikMaxSq s hs (fun i=>(x i).im) := by
  apply Finset.sup'_le hs
  intro i hi
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hR := Finset.le_sup' (fun j=>(x j).re^2) hi
  have hI := Finset.le_sup' (fun j=>(x j).im^2) hi
  unfold honzikMaxSq
  simpa only [pow_two] using add_le_add hR hI

lemma honzikComplexMaxSq_re_le {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikMaxSq s hs (fun i=>(x i).re) ≤ honzikComplexMaxSq s hs x := by
  apply Finset.sup'_le hs
  intro i hi
  apply le_trans _ (Finset.le_sup' (fun j=>‖x j‖^2) hi)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

lemma honzikComplexMaxSq_im_le {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℂ) :
    honzikMaxSq s hs (fun i=>(x i).im) ≤ honzikComplexMaxSq s hs x := by
  apply Finset.sup'_le hs
  intro i hi
  apply le_trans _ (Finset.le_sup' (fun j=>‖x j‖^2) hi)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _

def honzikComplexTreeDiff {I : Type*} (g : ℕ → ℕ → I → ℂ) (k j : ℕ) (i : I) : ℂ :=
  (g (k+1) (2*j) i-g (k+1) (2*j+1) i)/2

lemma honzikComplex_div2_re (z : ℂ) : (z/2).re=z.re/2 := by
  rw [Complex.div_re]
  norm_num [Complex.normSq_apply]
  ring

lemma honzikComplex_div2_im (z : ℂ) : (z/2).im=z.im/2 := by
  rw [Complex.div_im]
  norm_num [Complex.normSq_apply]
  ring

/-- The finite log maximum applies to the true complex averages too. -/
theorem honzikComplexTree_logMax {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (g : ℕ → ℕ → I → ℂ) (K : ℕ)
    (hAvg : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
       g k j i = (g (k+1) (2*j) i+g (k+1) (2*j+1) i)/2) :
    (∑ j ∈ Finset.range (2^K), honzikComplexMaxSq s hs (g K j))/((2:ℝ)^K)
      ≤ (24/Real.log 2)*Real.log (2+(s.card:ℝ))*
       (honzikComplexMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
         (∑ j ∈ Finset.range (2^k), honzikComplexMaxSq s hs (honzikComplexTreeDiff g k j))/((2:ℝ)^k)) := by
  let gr (k j : ℕ) (i : I) := (g k j i).re
  let gi (k j : ℕ) (i : I) := (g k j i).im
  have hR : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      gr k j i=(gr (k+1) (2*j) i+gr (k+1) (2*j+1) i)/2 := by
    intro k hk j hj i
    have H := congrArg Complex.re (hAvg k hk j hj i)
    simpa only [honzikComplex_div2_re,Complex.add_re] using H
  have hI : ∀ k < K, ∀ j ∈ Finset.range (2^k), ∀ i,
      gi k j i=(gi (k+1) (2*j) i+gi (k+1) (2*j+1) i)/2 := by
    intro k hk j hj i
    have H := congrArg Complex.im (hAvg k hk j hj i)
    simpa only [honzikComplex_div2_im,Complex.add_im] using H
  have hDr (k j : ℕ) :
      honzikTreeDiff gr k j = fun i=>(honzikComplexTreeDiff g k j i).re := by
    funext i
    simp [honzikTreeDiff,honzikComplexTreeDiff,gr,honzikComplex_div2_re]
  have hDi (k j : ℕ) :
      honzikTreeDiff gi k j = fun i=>(honzikComplexTreeDiff g k j i).im := by
    funext i
    simp [honzikTreeDiff,honzikComplexTreeDiff,gi,honzikComplex_div2_im]
  let C := (12/Real.log 2)*Real.log (2+(s.card:ℝ))
  have hC : 0 ≤ C := by
    have h0 := Real.log_pos (show 1 < (2:ℝ) by norm_num)
    have h1 := Real.log_nonneg (show 1 ≤ 2+(s.card:ℝ) by linarith [show 0≤(s.card:ℝ) by positivity])
    positivity
  let B := honzikComplexMaxSq s hs (g 0 0)+∑ k ∈ Finset.range K,
      (∑ j ∈ Finset.range (2^k), honzikComplexMaxSq s hs (honzikComplexTreeDiff g k j))/((2:ℝ)^k)
  have hBR : honzikMaxSq s hs (gr 0 0)+∑ k ∈ Finset.range K,
       (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff gr k j))/((2:ℝ)^k) ≤ B := by
    apply add_le_add (honzikComplexMaxSq_re_le s hs _)
    apply Finset.sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro j hj
    rw [hDr]
    exact honzikComplexMaxSq_re_le s hs _
  have hBI : honzikMaxSq s hs (gi 0 0)+∑ k ∈ Finset.range K,
       (∑ j ∈ Finset.range (2^k), honzikMaxSq s hs (honzikTreeDiff gi k j))/((2:ℝ)^k) ≤ B := by
    apply add_le_add (honzikComplexMaxSq_im_le s hs _)
    apply Finset.sum_le_sum
    intro k hk
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro j hj
    rw [hDi]
    exact honzikComplexMaxSq_im_le s hs _
  have hER := (honzikTree_logMax s hs gr K hR).trans (mul_le_mul_of_nonneg_left hBR hC)
  have hEI := (honzikTree_logMax s hs gi K hI).trans (mul_le_mul_of_nonneg_left hBI hC)
  calc
    _ ≤ honzikTreeMaxEnergy s hs gr K+honzikTreeMaxEnergy s hs gi K := by
      unfold honzikTreeMaxEnergy
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j hj=>honzikComplexMaxSq_re_im s hs _)) (by positivity)
    _ ≤ C*B+C*B := add_le_add hER hEI
    _ = _ := by dsimp [C,B]; ring

end
end R411
