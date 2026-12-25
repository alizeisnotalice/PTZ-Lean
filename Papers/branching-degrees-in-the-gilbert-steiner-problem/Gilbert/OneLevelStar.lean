import Gilbert.OneLevelReceiver
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
open Signs
/-- A finite one-level construction. Its inputs are estimates on an actual frame,
not optimality, network routing, or the desired all-subset inequality. -/
theorem one_level_star {k q:ℕ} (hk:0<k) (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {p μ s₀ S : ℝ} (hp:1/2<p) (hp':p<1) (μ0:0≤μ) (μ1:μ<1)
    (coh:∀ i j,i≠j → |⟪E i,E j⟫|≤μ) (sp:0<s₀) (Sp:0<S)
    (large : ∀ w:Word k,s₀≤(w.1.card:ℝ) →
       ‖∑ i,wordCoeff w i • E i‖ ≤ Real.sqrt (1-p)*(w.1.card:ℝ)^p)
    (sS : s₀≤Real.sqrt (1-p)*S^p)
    (small : (μ+((2*(k:ℝ))^(p-1))^2)*S ≤ 2^(2*p-1)-1)
    (full : S ≤ (1-p)*(k:ℝ)^(2*p-1)) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  have card : Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  rw [←card]
  have pp:0<p := by linarith
  apply realized (anti E) (anti_norm E unit) (anti_injective E unit μ0 μ1 coh)
    (anti_sum_all E) (by rw [card];omega) pp hp'
  intro I
  let t := (I.card:ℝ)
  let N := 2*(k:ℝ)
  let b := N^(p-1)
  let r := min t (N-t)
  let z := ‖∑ i∈I,anti E i‖
  have eq : (Fintype.card (Fin k×Bool):ℝ)=N := by rw [card]; push_cast; rfl
  dsimp only; rw [eq]
  change (1-b^2)*z^2 ≤ t^(2*p)-t^2*b^2
  have K1 : (1:ℝ)≤k := by exact_mod_cast hk
  have N1 : 1<N := by dsimp only [N]; linarith
  have b0 : 0<b := Real.rpow_pos_of_pos (by linarith) _
  have b1 : b<1 := Real.rpow_lt_one_of_one_lt_of_neg N1 (by linarith)
  have bpos : 0≤1-b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr b1.le) (by linarith : 0≤1+b)]
  have tN : t≤N := by rw [←eq]; dsimp only [t]; exact_mod_cast Finset.card_le_univ I
  have tc : (Iᶜ.card:ℝ)=N-t := by
    rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ I),eq]
  have r0:0≤r := le_min (Nat.cast_nonneg I.card) (sub_nonneg.mpr tN)
  have mr : ((mask I).1.card:ℝ)≤r := by
    have H := mask_card I
    have c : ((mask I).1.card:ℝ)≤ min (I.card:ℝ) (Iᶜ.card:ℝ) := by exact_mod_cast H
    simpa only [tc,t,r] using c
  have z0:0≤z := norm_nonneg _
  have zR : z≤r := by
    dsimp only [z]; rw [mask_sum]; exact (word_norm_le_card E unit _).trans mr
  by_cases empty : I=∅
  · subst I; simp [z,t,Real.zero_rpow (by linarith : 2*p≠0)]
  have One : 1≤I.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have t1:(1:ℝ)≤t := by dsimp only [t]; exact_mod_cast One
  have tp:0<t := by linarith
  by_cases sing : I.card=1
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp sing
    simp [z,t,anti_norm E unit]
  by_cases big:S≤r
  · have pow := Real.rpow_le_rpow Sp.le big pp.le
    have pay := sS.trans (mul_le_mul_of_nonneg_left pow (Real.sqrt_nonneg _))
    have H := large_minority E unit I pp.le (Real.sqrt_nonneg _) mr pay (large _)
    change z≤_ at H
    have sq := mul_self_le_mul_self z0 H
    have E : (Real.sqrt (1-p)*r^p)^2=(1-p)*r^(2*p) := by
      rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hp'.le),←Real.rpow_mul_natCast r0]; congr 2; push_cast;ring
    have caps:=budget_min hp hp' tp tN
    change (1-p)*r^(2*p)≤t^(2*p)-t^2*b^2 at caps
    apply _root_.le_trans _ caps; nlinarith only [sq,E,mul_nonneg (sq_nonneg b) (sq_nonneg z)]
  · have rS: r≤S := (lt_of_not_ge big).le
    by_cases half : t≤N-t
    · have tS:t≤S := by simpa only [r,min_eq_left half] using rS
      have t2:(2:ℝ)≤t := by dsimp only [t]; exact_mod_cast (show 2 ≤ I.card by omega)
      have gram := gram_upper I (anti E) μ (fun j _=>anti_norm E unit j) (fun a _ b _ ab=>anti_cross E unit μ0 coh ab)
      change z^2≤t+μ*t*(t-1) at gram
      have H := mul_le_mul_of_nonneg_left gram bpos
      have S := small_nontrivial hp t2 tS μ0 small
      change t^2*b^2+(1-b^2)*(t+μ*t*(t-1))≤t^(2*p) at S
      linarith
    · have half' : N-t≤t := (le_of_not_ge half)
      have he : r=N-t := min_eq_right half'
      have kt : (k:ℝ)≤t := by dsimp only [N] at half';linarith
      have H := full.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) kt (by linarith)) (sub_nonneg.mpr hp'.le))
      have cap := near_full hp hp' tp tN half' he rS H
      change r^2≤t^(2*p)-t^2*b^2 at cap
      apply _root_.le_trans _ cap
      nlinarith only [mul_self_le_mul_self z0 zR,mul_nonneg (sq_nonneg b) (sq_nonneg z)]
end GS.EqualLadder
