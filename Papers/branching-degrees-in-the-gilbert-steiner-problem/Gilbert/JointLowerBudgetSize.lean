import Gilbert.JointLowerSize
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def sampleK (q k : ℕ) : ℕ := k+⌈(k:ℝ)/(q:ℝ)⌉₊
def gridM (q:ℕ) (ξ:ℝ) : ℕ := ⌈2*(q:ℝ)/ξ⌉₊+1

lemma sampleK_lower (q k:ℕ) : k≤sampleK q k := Nat.le_add_right ..

lemma sampleK_extra_bounds {q k:ℕ} (hq:0<q):
    (k:ℝ)/(q:ℝ)≤((sampleK q k-k:ℕ):ℝ) ∧
      ((sampleK q k-k:ℕ):ℝ)<(k:ℝ)/(q:ℝ)+1 := by
  unfold sampleK
  rw [Nat.add_sub_cancel_left]
  have H:=Nat.le_ceil ((k:ℝ)/(q:ℝ))
  have H':=((Nat.ceil_lt_add_one (show 0≤(k:ℝ)/(q:ℝ) by positivity)))
  exact ⟨H,H'⟩

lemma sampleK_upper {q k:ℕ} (hq:0<q):
    (sampleK q k:ℝ)≤(k:ℝ)+(k:ℝ)/q+1 := by
  have H:((⌈(k:ℝ)/(q:ℝ)⌉₊:ℕ):ℝ)<(k:ℝ)/(q:ℝ)+1:=Nat.ceil_lt_add_one (by positivity)
  unfold sampleK
  push_cast
  linarith

lemma sampleK_ratio_bound {q k:ℕ} (hq:0<q) (hk:0<k):
    1≤(sampleK q k:ℝ)/(k:ℝ) ∧ (sampleK q k:ℝ)/(k:ℝ)≤1+1/(q:ℝ)+1/(k:ℝ) := by
  have H:(k:ℝ)≤sampleK q k:=by exact_mod_cast sampleK_lower q k
  have hkR:(0:ℝ)<k:=by exact_mod_cast hk
  refine ⟨(one_le_div hkR).mpr H,(div_le_iff₀ hkR).mpr ?_⟩
  have h:=sampleK_upper (q:=q) (k:=k) hq
  have he:(1+1/(q:ℝ)+1/(k:ℝ))*(k:ℝ)=(k:ℝ)+(k:ℝ)/q+1:=by
    field_simp [hkR.ne',show (q:ℝ)≠0 by positivity] <;> ring
  rwa [he]

lemma gridM_bounds (q:ℕ) {ξ:ℝ} (hξ:0<ξ):
    0<gridM q ξ ∧ 2*(q:ℝ)/ξ≤(gridM q ξ:ℝ) ∧
      (gridM q ξ:ℝ)≤2*(q:ℝ)/ξ+2 := by
  unfold gridM
  have H:=Nat.le_ceil (2*(q:ℝ)/ξ)
  have H':=((Nat.ceil_lt_add_one (show 0≤2*(q:ℝ)/ξ by positivity)))
  constructor
  · omega
  · push_cast
    constructor<;>linarith

theorem target_eventually_pos (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0<a i) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    ∀ᶠ j in atTop,0<targetK (q j) c (a j):=by
  filter_upwards [target_superpoly q a hq ha ha0 hc 0 2 (by norm_num)] with j H
  norm_num at H
  unfold targetN at H
  push_cast at H
  by_contra! hn
  have hz:targetK (q j) c (a j)=0:=by omega
  rw [hz] at H
  norm_num at H

theorem targetK_superpoly (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c)
    (R:ℕ) (C:ℝ) (hC:0<C):
    ∀ᶠ j in atTop,C*(q j:ℝ)^R≤(targetK (q j) c (a j):ℝ):=by
  filter_upwards [target_superpoly q a hq ha ha0 hc R (2*C) (by positivity)] with j H
  unfold targetN at H
  push_cast at H
  linarith

theorem targetK_atTop (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>(targetK (q j) c (a j):ℝ)) atTop atTop:=by
  refine Filter.tendsto_atTop.mpr (fun C=>?_ )
  filter_upwards [targetK_superpoly q a hq ha ha0 hc 0 (|C|+1) (by positivity)] with j H
  simp only [pow_zero,mul_one] at H
  linarith [le_abs_self C]

theorem sampleK_ratio_tendsto (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>(sampleK (q j) (targetK (q j) c (a j)):ℝ)/(targetK (q j) c (a j):ℝ)) atTop (𝓝 1):=by
  have qT:Tendsto (fun j=>(q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  have hinv1:Tendsto (fun j=>(1:ℝ)/(q j:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop qT
  have hinv2:Tendsto (fun j=>(1:ℝ)/(targetK (q j) c (a j):ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (targetK_atTop q a hq ha ha0 hc)
  have H:Tendsto (fun j=>1+1/(q j:ℝ)+1/(targetK (q j) c (a j):ℝ)) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.add hinv1).add hinv2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)), target_eventually_pos q a hq ha ha0 hc] with j hj hk
    exact (sampleK_ratio_bound (by omega) hk).1
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)), target_eventually_pos q a hq ha ha0 hc] with j hj hk
    exact (sampleK_ratio_bound (by omega) hk).2

theorem target_rounded_ratio (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,0<a j) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0<c):
    Tendsto (fun j=>((targetN (q j) c (a j):ℝ)^(2*a j)-1)/(a j*((q j:ℝ)+1))) atTop (𝓝 c):=by
  have hqR:Tendsto (fun j=>(q j:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hq)
  have Hlow:Tendsto (fun j=>c-(c+4)/((q j:ℝ)+1)) atTop (𝓝 c):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hqR)
  have Hhigh:Tendsto (fun j=>c-c/((q j:ℝ)+1)) atTop (𝓝 c):=by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hqR)
  have ha1:∀ᶠ j in atTop,2*a j≤1:=by
    filter_upwards [ha0.eventually_lt_const (show 0<(1/2:ℝ) by norm_num)] with j H
    linarith
  have hpos:=target_eventually_pos q a hq ha ha0 hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Hlow Hhigh
  · filter_upwards [ha1,hpos] with j hj hk
    have H:1≤targetN (q j) c (a j):=by unfold targetN;omega
    have hN:=target_power_bounds (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc (ha j) hj H
    have hp:0<a j*((q j:ℝ)+1):=mul_pos (ha j) (by positivity)
    apply (le_div_iff₀ hp).mpr
    calc
      _=c*a j*q j-4*a j:=by field_simp;ring
      _≤_:=hN.1
  · filter_upwards [ha1,hpos] with j hj hk
    have H:1≤targetN (q j) c (a j):=by unfold targetN;omega
    have hN:=target_power_bounds (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc (ha j) hj H
    have hp:0<a j*((q j:ℝ)+1):=mul_pos (ha j) (by positivity)
    apply (div_le_iff₀ hp).mpr
    calc
      _≤c*a j*q j:=hN.2
      _=_:=by field_simp;ring
end
end GS.JointLower
