import Caloric.ActualEntropyProxy
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact monotone sum-integral enclosures for the actual renewal tails.
This proves the infinite tail comparison against the literal twelve
terms, not just the finite numerical approximation. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 500000
open Set Real Filter MeasureTheory

def affineDecay (c P a t:ℝ) : ℝ := (c+P*t)^(-a)

lemma affineDecay_nonneg {c P a:ℝ} (hc:0<c) (hP:0≤P) {t:ℝ} (ht:0≤t) :
    0≤affineDecay c P a t := by
  unfold affineDecay
  positivity

lemma affineDecay_antitone {c P a:ℝ} (hc:0<c) (hP:0≤P) (ha:0≤a) :
    AntitoneOn (affineDecay c P a) (Ici 0) := by
  intro x hx y hy hxy
  unfold affineDecay
  exact Real.rpow_le_rpow_of_nonpos (by linarith [mul_nonneg hP hx])
    (by linarith [mul_le_mul_of_nonneg_left hxy hP]) (neg_nonpos.2 ha)

lemma affineDecay_integrable {c P a:ℝ} (hc:0<c) (hP:1≤P) (ha:1<a) :
    IntegrableOn (affineDecay c P a) (Ioi 0) := by
  have hA : Continuous (fun t:ℝ=>c+P*t) := continuous_const.add (continuous_const.mul continuous_id)
  have hI : ContinuousOn (affineDecay c P a) (Icc 0 1) := by
    unfold affineDecay
    apply hA.continuousOn.rpow_const
    intro t ht
    exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hc (mul_nonneg (by linarith) ht.1)))
  have hNear := (hI.integrableOn_Icc (μ:=volume)).mono_set (show Ioc (0:ℝ) 1⊆Icc 0 1 from Ioc_subset_Icc_self)
  have hTail : IntegrableOn (affineDecay c P a) (Ioi 1) := by
    have hf : IntegrableOn (fun t:ℝ=>t^(-a)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    have hm : Measurable (affineDecay c P a) := by unfold affineDecay;fun_prop
    apply hf.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := zero_lt_one.trans ht
    have hPos := affineDecay_nonneg (a:=a) hc (by linarith : 0≤P) ht'.le
    rw [Real.norm_eq_abs,abs_of_nonneg hPos]
    unfold affineDecay
    exact Real.rpow_le_rpow_of_nonpos ht' (by nlinarith [mul_nonneg (sub_nonneg.2 hP) ht'.le]) (by linarith)
  have he : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h|h)
      · exact h.1
      · linarith
    · intro h
      by_cases ht:t≤1
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
  rw [←he]
  exact hNear.union hTail

lemma affineDecay_integral {c P a:ℝ} (hc:0<c) (hP:1≤P) (ha:1<a) :
    (∫ t in Ioi (0:ℝ),affineDecay c P a t)=c^(1-a)/(P*(a-1)) := by
  let F (t:ℝ) := (c+P*t)^(1-a)/(P*(1-a))
  have hP0 : 0<P := by linarith
  have ha1 : 1-a≠0 := by linarith
  have hDeriv (t:ℝ) (ht:t∈Ici 0) : HasDerivAt F (affineDecay c P a t) t := by
    have hD := ((hasDerivAt_id t).const_mul P).const_add c
    have hbase : 0<c+P*t := add_pos_of_pos_of_nonneg hc (mul_nonneg hP0.le ht)
    have h := ((hasDerivAt_rpow_const (p:=1-a) (Or.inl hbase.ne')).comp t hD).div_const (P*(1-a))
    unfold F affineDecay
    convert h using 1
    · rfl
    · rw [show 1-a-1= -a by ring]
      field_simp [hP0.ne',ha1] <;> ring
  have hAt : Tendsto (fun t:ℝ=>c+P*t) atTop atTop := by
    exact tendsto_atTop_add_const_left atTop c ((tendsto_const_mul_atTop_of_pos hP0).2 tendsto_id)
  have hPow : Tendsto (fun t:ℝ=>(c+P*t)^(1-a)) atTop (𝓝 0) := by
    have ht := tendsto_rpow_neg_atTop (by linarith : 0<a-1)
    convert ht.comp hAt using 1
    funext t; simp only [Function.comp_apply]; congr 1; ring
  have hLim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using hPow.div_const (P*(1-a))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv (affineDecay_integrable hc hP ha) hLim
  rw [h]
  unfold F
  simp only [mul_zero,add_zero,zero_sub,neg_div]
  field_simp [hP0.ne',ha1,ne_of_gt (sub_pos.2 ha)] <;> ring

lemma affineDecay_summable {c P a:ℝ} (hc:0<c) (hP:1≤P) (ha:1<a) :
    Summable (fun n:ℕ=>affineDecay c P a n) :=
  (affineDecay_antitone hc (by linarith) (by linarith)).summable_of_integrableOn_Ioi_zero
    (affineDecay_integrable hc hP ha) (fun t ht=>affineDecay_nonneg hc (by linarith) ht.le)

lemma affineDecay_tsum_bounds {c P a:ℝ} (hc:0<c) (hP:1≤P) (ha:1<a) :
    c^(1-a)/(P*(a-1))≤∑' n:ℕ,affineDecay c P a n ∧
    (∑' n:ℕ,affineDecay c P a (n+1:ℕ))≤c^(1-a)/(P*(a-1)) := by
  have hm := affineDecay_antitone (a:=a) hc (show 0≤P by linarith) (by linarith)
  have hi := affineDecay_integrable hc hP ha
  have hn (t:ℝ) (ht:t∈Ioi 0) := affineDecay_nonneg (a:=a) hc (by linarith : 0≤P) ht.le
  rw [←affineDecay_integral hc hP ha]
  exact ⟨hm.integral_le_tsum (affineDecay_summable hc hP ha) hn,
    hm.tsum_add_one_le_integral hi hn⟩

/-- The actual source uses r≥−1 including cap computation at r=−1. -/
theorem literal_renewal_tail_bounds {r:ℝ} (hr: -1≤r) :
    pairS 13 r≤∑' k:ℕ,pairPower (r+(k+1:ℕ)*pairSpacing) ∧
    (∑' k:ℕ,pairPower (r+(k+1:ℕ)*pairSpacing))≤pairS 12 r := by
  let f (k:ℕ) := pairPower (r+(k+1:ℕ)*pairSpacing)
  have hp : 0<pairSpacing := by norm_num [pairSpacing]
  have hPos (n:ℕ) (hn:1≤n) : 0<r+(n:ℝ)*pairSpacing := by
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    unfold pairSpacing
    linarith
  have he (n:ℕ) : f n=affineDecay (r+pairSpacing) pairSpacing (3/2) n := by
    unfold f affineDecay
    rw [pairPower_rpow (hPos (n+1) (by omega))]
    congr 1 <;> push_cast <;> ring
  have hs : Summable f := by
    rw [funext he]
    exact affineDecay_summable (by have h1 := hPos 1 le_rfl; norm_num at h1; linarith)
      (by norm_num [pairSpacing]) (by norm_num)
  have hSum := hs.sum_add_tsum_nat_add 12
  have hTail13 : (∑' i:ℕ,f (i+12))=
      ∑' i:ℕ,affineDecay (r+13*pairSpacing) pairSpacing (3/2) i := by
    apply tsum_congr
    intro i
    unfold f affineDecay
    rw [pairPower_rpow (hPos _ (by omega))]
    push_cast
    congr 1 <;> ring
  have hTail12 : (∑' i:ℕ,f (i+12))=
      ∑' i:ℕ,affineDecay (r+12*pairSpacing) pairSpacing (3/2) (i+1:ℕ) := by
    apply tsum_congr
    intro i
    unfold f affineDecay
    rw [pairPower_rpow (hPos _ (by omega))]
    push_cast
    congr 1 <;> ring
  have h13 := (affineDecay_tsum_bounds (c:=r+13*pairSpacing) (P:=pairSpacing) (a:=3/2)
    (by simpa using hPos 13 (by norm_num)) (by norm_num [pairSpacing]) (by norm_num)).1
  have h12 := (affineDecay_tsum_bounds (c:=r+12*pairSpacing) (P:=pairSpacing) (a:=3/2)
    (by simpa using hPos 12 (by norm_num)) (by norm_num [pairSpacing]) (by norm_num)).2
  have hInt (n:ℕ) (hn:1≤n) :
      (r+(n:ℝ)*pairSpacing)^(1-3/2:ℝ)/(pairSpacing*(3/2-1))=
        2/(pairSpacing*√(r+(n:ℝ)*pairSpacing)) := by
    have h0 := hPos n hn
    rw [show (1-3/2:ℝ)= -(1/2) by norm_num,Real.rpow_neg h0.le,←sqrt_eq_rpow]
    field_simp [hp.ne',ne_of_gt (sqrt_pos.2 h0)] <;> ring
  change pairS 13 r≤∑' n,f n ∧ (∑' n,f n)≤pairS 12 r
  rw [←hSum]
  unfold pairS
  change (∑ n ∈ Finset.range 12,f n)+2/(pairSpacing*√(r+(13:ℝ)*pairSpacing))≤_ ∧
    _≤(∑ n ∈ Finset.range 12,f n)+2/(pairSpacing*√(r+(12:ℝ)*pairSpacing))
  constructor
  · apply add_le_add le_rfl
    rw [hTail13]
    have hi := hInt 13 (by norm_num)
    simp only [Nat.cast_ofNat] at hi
    rw [hi] at h13
    exact h13
  · apply add_le_add le_rfl
    rw [hTail12]
    have hi := hInt 12 (by norm_num)
    simp only [Nat.cast_ofNat] at hi
    rw [hi] at h12
    exact h12

end Caloric.Actual
