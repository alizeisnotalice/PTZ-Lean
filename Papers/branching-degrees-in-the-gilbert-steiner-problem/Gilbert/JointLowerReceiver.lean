import Gilbert.OneLevelStar
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
open Set Filter
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs EqualLadder
set_option maxHeartbeats 1800000

def lambda (n p s:ℝ) : ℝ := s*((n/s)^(2*(1-p))-1)/(n^(2*(1-p))-1)

def fbudget (n p x:ℝ) := x^(2*p)-x^2*(n^(p-1))^2

lemma normalized_budget {n p x:ℝ} (hn:0<n) (hx:0 ≤ x) :
    fbudget n p x=n^(2*p)*((x/n)^(2*p)-(x/n)^2) := by
  unfold fbudget
  rw [Real.div_rpow hx hn.le,div_pow,mul_sub,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hn _).ne']
  have h : (n^(p-1))^2=n^(2*p)/n^2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,show (p-1)*((2:ℕ):ℝ)=2*p-2 by norm_num;ring,
      Real.rpow_sub hn,Real.rpow_two]
  rw [h]
  ring

lemma rpow_fraction_mono {r x y:ℝ} (hr:0 ≤ r) (hr':r ≤ 1) (hx:0 ≤ x) (hxy:x ≤ y) (hy:y<1) :
    (x^r-x)/(1-x) ≤ (y^r-y)/(1-y) := by
  have hx1 : x<1 := hxy.trans_lt hy
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx1.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx1.le)
  have hab : a+b=1 := by dsimp[a,b];field_simp [sub_ne_zero.mpr hx1.ne'] <;> ring
  have he : a*x+b*1=y := by dsimp[a,b];field_simp [sub_ne_zero.mpr hx1.ne'] <;> ring
  have c := Real.concaveOn_rpow hr hr'
  have H := c.2 (show x∈Ici (0:ℝ) from hx)
    (show (1:ℝ)∈Ici 0 by norm_num) ha hb hab
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at H
  rw [show a*x+b=y by simpa using he] at H
  apply (div_le_div_iff₀ (sub_pos.mpr hx1) (sub_pos.mpr hy)).mpr
  have h := mul_le_mul_of_nonneg_right H (sub_pos.mpr hx1).le
  dsimp [a,b] at h
  field_simp [sub_ne_zero.mpr hx1.ne'] at h
  nlinarith

lemma normalized_mono {r x y:ℝ} (hr:0 ≤ r) (hr':r ≤ 1)
    (hx:0<x) (hxy:x ≤ y) (hyn:y ≤ 1-x) :
    x^(1+r)-x^2 ≤ y^(1+r)-y^2 := by
  have hx1 : x<1 := by linarith
  have hy0 : 0<y := hx.trans_le hxy
  have hy1 : y<1 := by linarith
  have hm := rpow_fraction_mono hr hr' hx.le hxy hy1
  have h0 : 0 ≤ (x^r-x)/(1-x) :=
    div_nonneg (sub_nonneg.mpr (by
      have H := Real.rpow_le_rpow_of_exponent_ge hx hx1.le hr'
      rw [Real.rpow_one] at H; exact H)) (sub_nonneg.mpr hx1.le)
  have hg : x*(1-x) ≤ y*(1-y) := by nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith)]
  have hypos : 0 ≤ y*(1-y) := mul_nonneg hy0.le (sub_nonneg.mpr hy1.le)
  have H := mul_le_mul hg hm h0 hypos
  have eq (z:ℝ) (hz:0<z) (hz1:z<1) :
      z*(1-z)*((z^r-z)/(1-z))=z^(1+r)-z^2 := by
    rw [Real.rpow_add hz,Real.rpow_one]
    field_simp [sub_ne_zero.mpr hz1.ne'];ring
  rwa [eq x hx hx1,eq y hy0 hy1] at H

lemma budget_mono {n p s t:ℝ} (hp:1/2<p) (hp':p<1)
    (hs:0<s) (hst:s ≤ t) (ht:t ≤ n-s) :
    fbudget n p s ≤ fbudget n p t := by
  have hn:0<n := by linarith
  have h := normalized_mono (r:=2*p-1) (by linarith) (by linarith)
    (div_pos hs hn) (div_le_div_of_nonneg_right hst hn.le)
    (show t/n ≤ 1-s/n by rw [←div_self hn.ne',←sub_div];exact div_le_div_of_nonneg_right ht hn.le)
  rw [show 1+(2*p-1)=2*p by ring] at h
  rw [normalized_budget hn hs.le,normalized_budget hn (hs.trans_le hst).le]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)

lemma lambda_identity {n p s:ℝ} (hn:1<n) (hp:p<1) (hs:0<s) :
    (1-(n^(p-1))^2)*(s*lambda n p s)=fbudget n p s := by
  have hn0:0<n := by linarith
  let a := 2*(1-p)
  have ha:0<a := by dsimp[a];linarith
  have hna:1<n^a := Real.one_lt_rpow hn ha
  have h : (n^(p-1))^2 = (n^a)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le,show (p-1)*((2:ℕ):ℝ)= -a by dsimp[a];norm_num;ring,Real.rpow_neg hn0.le]
  change (1-(n^(p-1))^2)*(s*(s*((n/s)^a-1)/(n^a-1)))=fbudget n p s
  rw [fbudget,h,Real.div_rpow hn0.le hs.le]
  have hb : s^(2*p)=s^2/s^a := by
    rw [←Real.rpow_two,←Real.rpow_sub hs,show 2-a=2*p by dsimp[a];ring]
  rw [hb]
  field_simp [(sub_ne_zero.mpr hna.ne'),(Real.rpow_pos_of_pos hs a).ne',(Real.rpow_pos_of_pos hn0 a).ne']
  ring

/-- Exact signed subset receiver. No approximate inequality or restriction
on subset sizes besides the necessary antipodal signed mask. -/
theorem realized_lambda {k q:ℕ} (hk:0<k) (E:Fin k→Space q) (unit:∀ i,‖E i‖=1)
    {p μ:ℝ} (hp:1/2<p) (hp':p<1) (μ0:0 ≤ μ) (μ1:μ<1)
    (coh:∀ i j,i≠j→|⟪E i,E j⟫| ≤ μ)
    (test:∀ w:Word k,w.1.Nonempty→‖∑ i,wordCoeff w i • E i‖^2 ≤
        (w.1.card:ℝ)*lambda (2*(k:ℝ)) p w.1.card) :
    2*k∈equalMassCounts (q+1) p := by
  classical
  have card : Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  rw [←card]
  apply realized (anti E) (anti_norm E unit) (anti_injective E unit μ0 μ1 coh)
    (anti_sum_all E) (by rw [card];omega) (by linarith) hp'
  intro I
  let n := 2*(k:ℝ)
  let t := (I.card:ℝ)
  let s := ((mask I).1.card:ℝ)
  let b := n^(p-1)
  have eq : (Fintype.card (Fin k×Bool):ℝ)=n := by rw [card];push_cast; rfl
  dsimp only; rw [eq]
  change (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget n p t
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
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
