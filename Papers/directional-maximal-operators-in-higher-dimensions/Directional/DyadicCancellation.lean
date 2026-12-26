import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace Directional
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The real cancellation gate, without any assumption on relative coordinate sizes. -/
theorem dyadic_cancel_opposite {d:ℕ} (hd:0 < d) (z:Fin d→ℝ) (M:ℝ)
    (hM:2 < M)(hmax:∀j,|z j| ≤ M)(hi:∃i,|z i|=M)
    (hs:|∑j,z j| ≤ 1) :
    ∃i j:Fin d,i≠j ∧ |z i|=M ∧ z i*z j < 0 ∧ M/(2*d:ℝ) < |z j|:=by
  classical
  obtain ⟨i,hi⟩:=hi
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  have hfrac:0 < M/(2*d:ℝ):=by positivity
  have hann:|z i|=M:=hi
  have hsum:-(1:ℝ) ≤ ∑j,z j ∧ ∑j,z j ≤ 1:=abs_le.mp hs
  have hrem:∑j ∈ univ.erase i,z j + z i=∑j,z j:=sum_erase_add _ _ (mem_univ _)
  by_cases hp:0 ≤ z i
  · have hiM:z i=M:=by simpa only [abs_of_nonneg hp] using hi
    by_contra h
    push_neg at h
    have hother:∀j:Fin d, j≠i→ -(M/(2*d:ℝ)) ≤ z j:=by
      intro j hj
      by_contra hj'
      push_neg at hj'
      have hjneg:z j < 0:=by linarith
      have hprod:z i*z j < 0:=mul_neg_of_pos_of_neg (by linarith) hjneg
      have hmag:M/(2*d:ℝ) < |z j|:=by rw [abs_of_neg hjneg];linarith
      exact (not_le_of_gt hmag) (h i j hj.symm hi hprod)
    have hcard:(univ.erase i:Finset (Fin d)).card ≤ d:=by simpa using card_le_card (erase_subset i univ)
    have hslo:∑j∈univ.erase i,(-(M/(2*d:ℝ))) ≤ ∑j∈univ.erase i,z j:=
      sum_le_sum (fun j hj=> hother j (mem_erase.mp hj).1)
    rw [sum_const,nsmul_eq_mul] at hslo
    have hcardR:((univ.erase i:Finset (Fin d)).card:ℝ) ≤ d:=by exact_mod_cast hcard
    have hlow:-(M/2) ≤ (∑j∈univ.erase i,z j):=by
      have hmul:=mul_le_mul_of_nonpos_right hcardR (show -(M/(2*d:ℝ)) ≤ 0 by linarith)
      have he:(d:ℝ)*(-(M/(2*d:ℝ)))= -(M/2):=by field_simp [hdR.ne'];ring
      rw [he] at hmul
      exact hmul.trans hslo
    linarith [hsum.2]
  · have hiM:z i= -M:=by rw [abs_of_neg (lt_of_not_ge hp)] at hi;linarith
    by_contra h
    push_neg at h
    have hother:∀j:Fin d,j≠i→ z j ≤ M/(2*d:ℝ):=by
      intro j hj
      by_contra hj'
      push_neg at hj'
      have hjpos:0 < z j:=hfrac.trans hj'
      have hprod:z i*z j < 0:=mul_neg_of_neg_of_pos (by linarith) hjpos
      have hmag:M/(2*d:ℝ) < |z j|:=by rwa [abs_of_pos hjpos]
      exact (not_le_of_gt hmag) (h i j hj.symm hi hprod)
    have hcard:(univ.erase i:Finset (Fin d)).card ≤ d:=by simpa using card_le_card (erase_subset i univ)
    have hshi:∑j∈univ.erase i,z j ≤ ∑j∈univ.erase i,M/(2*d:ℝ):=
      sum_le_sum (fun j hj=> hother j (mem_erase.mp hj).1)
    rw [sum_const,nsmul_eq_mul] at hshi
    have hcardR:((univ.erase i:Finset (Fin d)).card:ℝ) ≤ d:=by exact_mod_cast hcard
    have hhigh:(∑j∈univ.erase i,z j) ≤ M/2:=by
      have hmul:=mul_le_mul_of_nonneg_right hcardR hfrac.le
      have he:(d:ℝ)*(M/(2*d:ℝ))=M/2:=by field_simp [hdR.ne'];ring
      rw [he] at hmul
      exact hshi.trans hmul
    linarith [hsum.1]

lemma negative_div_eq_abs_ratio {a b:ℝ}(h:a*b < 0):
    -a/b=|a|/|b|:=by
  rcases mul_neg_iff.mp h with h|h
  · rw [abs_of_pos h.1,abs_of_neg h.2,div_neg,neg_div]
  · rw [abs_of_neg h.1,abs_of_pos h.2]

/-- Ordered detecting pair in the exact ratio window of source §6. -/
theorem dyadic_cancel_pair {d:ℕ}(hd:0 < d)(z:Fin d→ℝ)(M:ℝ)
    (hM:2 < M)(hmax:∀j,|z j| ≤ M)(hi:∃i,|z i|=M)
    (hs:|∑j,z j| ≤ 1):
    ∃i j:Fin d,i < j ∧ z j≠0 ∧ 1/(2*d:ℝ) ≤  -z i/z j ∧ -z i/z j ≤ 2*d:=by
  obtain ⟨i,j,hne,hiM,hopp,hjM⟩:=dyadic_cancel_opposite hd z M hM hmax hi hs
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  have hfrac:0 < M/(2*d:ℝ):=by positivity
  have hia:0 < |z i|:=by rw [hiM];linarith
  have hja:0 < |z j|:=hfrac.trans hjM
  have hia':M/(2*d:ℝ) ≤ |z i|:=by
    rw [hiM,div_le_iff₀ (by positivity:0 < (2*d:ℝ))]
    have hd1:1 ≤ (d:ℝ):=by exact_mod_cast hd
    nlinarith
  have hratio {a b:ℝ}(hneg:a*b < 0)
      (ha:M/(2*d:ℝ) ≤ |a|)(hb:M/(2*d:ℝ) ≤ |b|)
      (haM:|a| ≤ M)(hbM:|b| ≤ M):
      b≠0 ∧ 1/(2*d:ℝ) ≤  -a/b ∧ -a/b ≤ 2*d:=by
    have hbp:0 < |b|:=hfrac.trans_le hb
    refine ⟨abs_pos.mp hbp,?_,?_⟩
    rw [negative_div_eq_abs_ratio hneg,le_div_iff₀ hbp]
    calc
      1/(2*d:ℝ)*|b| ≤ 1/(2*d:ℝ)*M:=mul_le_mul_of_nonneg_left hbM (by positivity)
      _=M/(2*d:ℝ):=by ring
      _ ≤ |a|:=ha
    rw [negative_div_eq_abs_ratio hneg,div_le_iff₀ hbp]
    have H: M ≤ |b| * (2*d:ℝ):=(div_le_iff₀ (by positivity:0 < (2*d:ℝ))).mp hb
    rw [mul_comm] at H
    exact haM.trans H
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact ⟨i,j,hij,hratio hopp hia' hjM.le (hmax i) (hmax j)⟩
  · rw [mul_comm] at hopp
    exact ⟨j,i,hji,hratio hopp hjM.le hia' (hmax j) (hmax i)⟩

/-- The physical ratio and the dyadic coordinate ratio have only a factor-two discrepancy. -/
theorem dyadic_coordinate_ratio {d:ℕ}(hd:0 < d){w₁ w₂ t ξ₁ ξ₂:ℝ}{l:ℤ}
    (hw₁:0 < w₁)(hw₂:0 < w₂)(ht:0 < t)(hξ₂:ξ₂≠0)
    (hl: (2:ℝ)^l  <  w₂/w₁ ∧ w₂/w₁  ≤  (2:ℝ)^(l+1))
    (h:1/(2*d:ℝ) ≤  -(t*w₁*ξ₁)/(t*w₂*ξ₂) ∧ -(t*w₁*ξ₁)/(t*w₂*ξ₂) ≤ 2*d):
    1/(2*d:ℝ) ≤  (2:ℝ)^(-l)*(-ξ₁/ξ₂) ∧ (2:ℝ)^(-l)*(-ξ₁/ξ₂) ≤ 4*d:=by
  have hdR:0 < (d:ℝ):=by exact_mod_cast hd
  let r:ℝ:=-(t*w₁*ξ₁)/(t*w₂*ξ₂)
  let q:ℝ:=(2:ℝ)^(-l)*(w₂/w₁)
  have hr:0 ≤ r:=by exact (by positivity:0 ≤ 1/(2*d:ℝ)).trans h.1
  have hq1:1 ≤ q:=by
    have hlp:0 < (2:ℝ)^l:=by positivity
    dsimp [q]
    rw [zpow_neg,inv_mul_eq_div,le_div_iff₀ hlp,one_mul]
    exact hl.1.le
  have hq2:q ≤ 2:=by
    have hlp:0 < (2:ℝ)^l:=by positivity
    dsimp [q]
    rw [zpow_neg,inv_mul_eq_div,div_le_iff₀ hlp]
    have H:=hl.2
    rw [zpow_add₀ (by norm_num: (2:ℝ)≠0),zpow_one,mul_comm] at H
    exact H
  have he:r*q=(2:ℝ)^(-l)*(-ξ₁/ξ₂):=by
    dsimp [r,q]
    field_simp [ht.ne',hw₁.ne',hw₂.ne',hξ₂]
    ring
  rw [←he]
  constructor
  · exact h.1.trans (le_mul_of_one_le_right hr hq1)
  · calc
      r*q ≤ (2*d:ℝ)*2:=mul_le_mul h.2 hq2 (show 0 ≤ q by linarith) (by positivity)
      _=4*d:=by ring

end
end Directional
