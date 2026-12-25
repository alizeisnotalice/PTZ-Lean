import Gilbert.CrossCanonical
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1800000
lemma anti_cut_of_lambda {q:ℕ}(hq:0<q)(E:Fin q→Space q)
    {p:ℝ}(hp:1/2<p)(hp':p<1)
    (test:∀ w:Word q,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
      (w.1.card:ℝ)*lambda (2*(q:ℝ)) p w.1.card):
    ∀ I:Finset (Fin q×Bool),let t:=(I.card:ℝ);let b:=(2*(q:ℝ))^(p-1);
      (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget (2*(q:ℝ)) p t := by
  have card : Fintype.card (Fin q×Bool)=2*q := by simp [mul_comm]
  intro I
  let n := 2*(q:ℝ)
  let t := (I.card:ℝ)
  let s := ((mask I).1.card:ℝ)
  let b := n^(p-1)
  have eq : (Fintype.card (Fin q×Bool):ℝ)=n := by rw [card];push_cast; rfl
  dsimp only
  change (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget n p t
  have hk1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hn:1<n := by dsimp[n];linarith
  have ht:0 ≤ t := Nat.cast_nonneg _
  have htN:t ≤ n := by rw [←eq];dsimp[t];exact_mod_cast Finset.card_le_univ I
  have hm := mask_card I
  have tc : (Iᶜ.card:ℝ)=n-t := by rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ I),eq]
  have hs1 : s ≤ t := by dsimp[s,t];exact_mod_cast (le_trans hm (min_le_left _ _))
  have hs2 : s ≤ n-t := by rw [←tc];dsimp[s];exact_mod_cast (le_trans hm (min_le_right _ _))
  have hb0:0<b := Real.rpow_pos_of_pos (by linarith) _
  have hb1:b<1 := Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have hb:0 ≤ 1-b^2 := by nlinarith
  rw [mask_sum]
  by_cases h:(mask I).1.Nonempty
  · have hs:0<s := by dsimp[s];exact_mod_cast Finset.card_pos.mpr h
    have H := mul_le_mul_of_nonneg_left (test (mask I) h) hb
    change (1-b^2)*‖∑ i,wordCoeff (mask I) i • E i‖^2 ≤ (1-b^2)*(s*lambda n p s) at H
    rw [show b=n^(p-1) by rfl,lambda_identity hn hp' hs] at H
    exact H.trans (budget_mono hp hp' hs hs1 (by linarith))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have H : ∑ i,wordCoeff (mask I) i • E i=0 := by apply Finset.sum_eq_zero;intro i _;simp [wordCoeff,h]
    rw [H,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,normalized_budget (by linarith : 0<n) ht]
    apply mul_nonneg (Real.rpow_nonneg (show 0≤n by linarith) _)
    have htn : t/n ≤ 1 := (div_le_one (by linarith)).mpr htN
    by_cases htz:t=0
    · simp [htz,Real.zero_rpow (by linarith:2*p≠0)]
    · have htp:0<t := lt_of_le_of_ne ht (Ne.symm htz)
      have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos htp (show 0<n by linarith)) htn (show 2*p ≤ 2 by linarith)
      rw [Real.rpow_two] at hh; exact sub_nonneg.mpr hh
end GS.JointLower
