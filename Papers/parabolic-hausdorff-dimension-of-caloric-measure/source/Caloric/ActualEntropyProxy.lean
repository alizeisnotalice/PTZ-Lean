import Caloric.ActualPairRayScalar
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Lattice

/-! Actual scalar proxy in the published pair-contraction proof.
The separate finite appendix computation will instantiate the panel bound
with certified rational endpoints. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Finset MeasureTheory intervalIntegral

def pairSpacing : ℝ := 26
def pairWidth : ℝ := 1/2^18
def pairPower (r : ℝ) := (r*√r)⁻¹
def pairS (n : ℕ) (r : ℝ) :=
  (∑ k ∈ range 12, pairPower (r+((k+1:ℕ):ℝ)*pairSpacing))+
    2/(pairSpacing*√(r+(n:ℝ)*pairSpacing))
def pairEta : ℝ :=
  2*pairS 12 (-1)/(3*π)+16*pairWidth^2/π^3*(1/25^2+1/(26*25))
def pairCap : ℝ := (1-pairEta)⁻¹
def pairLo (r : ℝ) := exteriorJ r+(1-1/pairSpacing)*pairS 13 r/(3*π)
def pairHi (r : ℝ) := pairCap*(exteriorJ r+pairS 12 r/(3*π))
def pairPsi (u : ℝ) := (1+u)*log (1+u)+u*log u
def pairDrift (r : ℝ) := max 0 (-2-log (exteriorJ r*(1+exteriorJ r)))
def pairProxy (r : ℝ) := max (pairPsi (pairLo r)) (pairPsi (pairHi r))
def pairJitterCoeff : ℝ := 17/(12*π*pairSpacing^2*√pairSpacing)

lemma pairPower_rpow {r : ℝ} (hr : 0<r) : pairPower r=r^(-3/2:ℝ) := by
  unfold pairPower
  rw [sqrt_eq_rpow]
  have h : r*r^(1/2:ℝ)=r^(3/2:ℝ) := by
    calc
      _=r^(1:ℝ)*r^(1/2:ℝ) := by rw [rpow_one]
      _=_ := by rw [←rpow_add hr];norm_num
  rw [h,←rpow_neg hr.le]
  norm_num

lemma pairPower_pos {r : ℝ} (hr : 0<r) : 0<pairPower r := by
  unfold pairPower;positivity

lemma pairPower_antitone {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    pairPower y≤pairPower x := by
  unfold pairPower
  have hy := hx.trans_le hxy
  have hp : 0<x*√x := by positivity
  apply inv_anti₀ hp
  exact mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (sqrt_nonneg _) hy.le

lemma pairS_pos {n : ℕ} (hn : 1≤n) {r : ℝ} (hr : -1≤r) : 0<pairS n r := by
  unfold pairS
  have hs : 0≤∑ k ∈ range 12,pairPower (r+((k+1:ℕ):ℝ)*pairSpacing) := by
    apply sum_nonneg
    intro k hk
    apply (pairPower_pos _).le
    unfold pairSpacing
    push_cast
    have hk' : (0:ℝ)≤k := by positivity
    linarith
  have hD : 0<r+(n:ℝ)*pairSpacing := by
    unfold pairSpacing
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hp : 0<2/(pairSpacing*√(r+(n:ℝ)*pairSpacing)) := by
    unfold pairSpacing at *;positivity
  linarith

lemma pairS_antitone {n : ℕ} (hn : 1≤n) {r s : ℝ} (hr : -1≤r) (h : r≤s) :
    pairS n s≤pairS n r := by
  unfold pairS
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    apply pairPower_antitone
    · unfold pairSpacing
      push_cast
      have hk' : (0:ℝ)≤k := by positivity
      linarith
    · linarith
  · have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hP:0<pairSpacing := by norm_num [pairSpacing]
    have hD:0<r+(n:ℝ)*pairSpacing := by unfold pairSpacing;linarith
    have hD' : r+(n:ℝ)*pairSpacing≤s+(n:ℝ)*pairSpacing := by linarith
    exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (mul_pos hP (sqrt_pos.2 hD))
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hD') hP.le)

lemma pairS_lo_le_hi {r : ℝ} (hr : -1≤r) : pairS 13 r≤pairS 12 r := by
  unfold pairS
  apply add_le_add le_rfl
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have hD:0<r+(12:ℝ)*pairSpacing := by unfold pairSpacing;linarith
  have hD' : r+(12:ℝ)*pairSpacing≤r+(13:ℝ)*pairSpacing := by linarith
  exact div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (mul_pos hP (sqrt_pos.2 hD))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hD') hP.le)

lemma exteriorJ_pos {r : ℝ} (hr : 0<r) : 0<exteriorJ r := by
  unfold exteriorJ
  exact div_pos (sub_pos.2 (Real.arctan_lt_self (Real.rpow_pos_of_pos hr _))) pi_pos

lemma exteriorJ_eq_inv_sqrt {r : ℝ} (hr : 0<r) :
    exteriorJ r=((√r)⁻¹-arctan (√r)⁻¹)/π := by
  unfold exteriorJ
  rw [Real.sqrt_eq_rpow,←Real.rpow_neg hr.le]
  norm_num

lemma exteriorJ_antitone {r s : ℝ} (hr : 0<r) (h : r≤s) :
    exteriorJ s≤exteriorJ r := by
  have hA : AntitoneOn exteriorJ (Ioi (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      exact (exteriorJ_hasDerivAt hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (exteriorJ_hasDerivAt (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp : 0<x := interior_subset hx
      rw [(exteriorJ_hasDerivAt hp).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  exact hA hr (hr.trans_le h) h

lemma pairEta_nonneg : 0≤pairEta := by
  unfold pairEta
  have hs := pairS_pos (n:=12) (by norm_num) (r:=-1) (by norm_num)
  positivity

lemma pairCap_ge_one (he : pairEta<1) : 1≤pairCap := by
  unfold pairCap
  rw [←one_div]
  apply (le_div_iff₀ (by linarith : 0<1-pairEta)).2
  linarith [pairEta_nonneg]

lemma pairLo_pos {r : ℝ} (hr : 0<r) : 0<pairLo r := by
  unfold pairLo
  have hs := pairS_pos (n:=13) (by norm_num) (r:=r) (by linarith)
  exact add_pos_of_pos_of_nonneg (exteriorJ_pos hr)
    (div_nonneg (mul_nonneg (by norm_num [pairSpacing]) hs.le) (by positivity))

lemma pairLo_le_hi (he:pairEta<1) {r : ℝ} (hr : 0<r) : pairLo r≤pairHi r := by
  have hS := pairS_lo_le_hi (r:=r) (by linarith)
  have hs := pairS_pos (n:=13) (by norm_num) (r:=r) (by linarith)
  have hs' := pairS_pos (n:=12) (by norm_num) (r:=r) (by linarith)
  have hj := exteriorJ_pos hr
  have hC := pairCap_ge_one he
  have hp : 0≤3*π := by positivity
  have h1 : (1-1/pairSpacing)*pairS 13 r≤pairS 12 r := by
    calc
      _≤1*pairS 13 r := mul_le_mul_of_nonneg_right (by norm_num [pairSpacing]) hs.le
      _≤_ := by simpa using hS
  have hB : 0≤exteriorJ r+pairS 12 r/(3*π) := add_nonneg hj.le (div_nonneg hs'.le hp)
  have h2 : exteriorJ r+pairS 12 r/(3*π)≤pairCap*(exteriorJ r+pairS 12 r/(3*π)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hB
  have h1' : (1-1/pairSpacing)*pairS 13 r/(3*π)≤pairS 12 r/(3*π) := div_le_div_of_nonneg_right h1 hp
  unfold pairLo pairHi
  exact (add_le_add le_rfl h1').trans h2

lemma pairLo_antitone {r s : ℝ} (hr : 0<r) (h : r≤s) : pairLo s≤pairLo r := by
  unfold pairLo
  exact add_le_add (exteriorJ_antitone hr h)
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pairS_antitone (n:=13) (by norm_num) (by linarith) h)
        (by norm_num [pairSpacing])) (by positivity))

lemma pairHi_antitone (he:pairEta<1) {r s : ℝ} (hr : 0<r) (h : r≤s) : pairHi s≤pairHi r := by
  unfold pairHi
  exact mul_le_mul_of_nonneg_left
    (add_le_add (exteriorJ_antitone hr h)
      (div_le_div_of_nonneg_right (pairS_antitone (n:=12) (by norm_num) (by linarith) h)
        (by positivity))) ((zero_le_one.trans (pairCap_ge_one he)))

lemma pairDrift_monotone {r s : ℝ} (hr : 0<r) (h : r≤s) : pairDrift r≤pairDrift s := by
  unfold pairDrift
  have hj := exteriorJ_antitone hr h
  have h1 := exteriorJ_pos hr
  have h2 := exteriorJ_pos (hr.trans_le h)
  have hh : exteriorJ s*(1+exteriorJ s)≤exteriorJ r*(1+exteriorJ r) :=
    mul_le_mul hj (by linarith) (by linarith) h1.le
  have hl := Real.log_le_log (by positivity) hh
  exact max_le_max le_rfl (by linarith)

lemma pairPsi_convex : ConvexOn ℝ (Ici (0:ℝ)) pairPsi := by
  refine ⟨convex_Ici 0,?_⟩
  intro x hx y hy a b ha hb hab
  have h := Real.convexOn_mul_log
  have hx0 : 0≤x := hx
  have hy0 : 0≤y := hy
  have h1 := h.2 (x:=1+x) (y:=1+y) (by change 0≤1+x;linarith)
    (by change 0≤1+y;linarith) ha hb hab
  have h2 := h.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold pairPsi
  have hE : 1+(a*x+b*y)=a*(1+x)+b*(1+y) := by linarith
  rw [hE]
  linarith

lemma pairProxy_panel (he:pairEta<1) {v w r : ℝ}
    (hv : 0<v) (hvw : v≤w) (hr : r∈Icc v w) :
    pairProxy r≤max (pairPsi (pairLo w)) (pairPsi (pairHi v)) := by
  have hR := hv.trans_le hr.1
  have hL := pairLo_antitone hR hr.2
  have hU := pairHi_antitone he hv hr.1
  have hLU := pairLo_le_hi he hR
  have hx : pairLo r∈Icc (pairLo w) (pairHi v) := ⟨hL,hLU.trans hU⟩
  have hy : pairHi r∈Icc (pairLo w) (pairHi v) := ⟨hL.trans hLU,hU⟩
  have h0 : pairLo w∈Ici (0:ℝ) := (pairLo_pos (hv.trans_le hvw)).le
  have h1 : pairHi v∈Ici (0:ℝ) := (pairLo_pos hv).le.trans (pairLo_le_hi he hv)
  exact max_le (pairPsi_convex.le_max_of_mem_Icc h0 h1 hx)
    (pairPsi_convex.le_max_of_mem_Icc h0 h1 hy)

lemma exteriorJ_continuousOn : ContinuousOn exteriorJ (Ioi (0:ℝ)) := by
  intro x hx
  exact (exteriorJ_hasDerivAt hx).continuousAt.continuousWithinAt

lemma pairS_continuousOn {n:ℕ} (hn:1≤n) : ContinuousOn (pairS n) (Ioi (0:ℝ)) := by
  change ContinuousOn (fun r : ℝ=>(∑ k ∈ range 12,pairPower (r+((k+1:ℕ):ℝ)*pairSpacing))+
    2/(pairSpacing*√(r+(n:ℝ)*pairSpacing))) (Ioi 0)
  apply ContinuousOn.add
  · let G (k:ℕ) (r:ℝ) := pairPower (r+((k+1:ℕ):ℝ)*pairSpacing)
    have hG (k:ℕ) (hk:k∈range 12) : ContinuousOn (G k) (Ioi (0:ℝ)) := by
      have hA : Continuous (fun r:ℝ=>r+((k+1:ℕ):ℝ)*pairSpacing) :=
        continuous_id.add continuous_const
      unfold G pairPower
      apply ContinuousOn.inv₀ (hA.continuousOn.mul (continuous_sqrt.comp hA).continuousOn)
      intro r hr
      change 0<r at hr
      have hp : 0<r+((k+1:ℕ):ℝ)*pairSpacing := by unfold pairSpacing;positivity
      exact mul_ne_zero hp.ne' (sqrt_pos.2 hp).ne'
    have hS : ContinuousOn (fun r => ∑ k ∈ range 12,G k r) (Ioi (0:ℝ)) :=
      continuousOn_finsetSum (range 12) hG
    exact hS
  · have hA : Continuous (fun r:ℝ=>r+(n:ℝ)*pairSpacing) :=
      continuous_id.add continuous_const
    apply continuousOn_const.div (continuous_const.continuousOn.mul (continuous_sqrt.comp hA).continuousOn)
    intro r hr
    change 0<r at hr
    have hp : 0<r+(n:ℝ)*pairSpacing := by unfold pairSpacing;positivity
    have hP : 0<pairSpacing := by norm_num [pairSpacing]
    exact mul_ne_zero hP.ne' (sqrt_pos.2 hp).ne'

lemma pairPsi_continuous : Continuous pairPsi := by
  unfold pairPsi
  exact (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add Real.continuous_mul_log

lemma pairLo_continuousOn : ContinuousOn pairLo (Ioi (0:ℝ)) := by
  unfold pairLo
  exact exteriorJ_continuousOn.add ((continuousOn_const.mul (pairS_continuousOn (n:=13) (by norm_num))).div_const _)

lemma pairHi_continuousOn : ContinuousOn pairHi (Ioi (0:ℝ)) := by
  unfold pairHi
  exact continuousOn_const.mul (exteriorJ_continuousOn.add ((pairS_continuousOn (n:=12) (by norm_num)).div_const _))

lemma pairProxy_continuousOn : ContinuousOn pairProxy (Ioi (0:ℝ)) :=
  (pairPsi_continuous.comp_continuousOn pairLo_continuousOn).sup
    (pairPsi_continuous.comp_continuousOn pairHi_continuousOn)

lemma pairDrift_continuousOn : ContinuousOn pairDrift (Ioi (0:ℝ)) := by
  unfold pairDrift
  apply continuousOn_const.sup
  apply continuousOn_const.sub
  apply ContinuousOn.log
    (exteriorJ_continuousOn.mul (continuousOn_const.add exteriorJ_continuousOn))
  intro r hr
  have hp := exteriorJ_pos hr
  exact mul_ne_zero hp.ne' (by linarith : 1+exteriorJ r≠0)

lemma pairProxy_integrable {v w : ℝ} (hv : 0<v) (h : v≤w) :
    IntervalIntegrable pairProxy volume v w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  exact pairProxy_continuousOn.mono fun r hr=>hv.trans_le hr.1

lemma pairDrift_integrable {v w : ℝ} (hv : 0<v) (h : v≤w) :
    IntervalIntegrable pairDrift volume v w := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  exact pairDrift_continuousOn.mono fun r hr=>hv.trans_le hr.1

theorem actual_proxy_panel_integral (he:pairEta<1) {v w : ℝ}
    (hv : 0<v) (h : v≤w) :
    (∫ r in v..w,pairProxy r)≤
      (w-v)*max (pairPsi (pairLo w)) (pairPsi (pairHi v)) := by
  have hi := intervalIntegral.integral_mono_on h (pairProxy_integrable hv h)
    (intervalIntegrable_const (μ:=volume) (a:=v) (b:=w))
    (fun r hr=>pairProxy_panel he hv h hr)
  simpa using hi

theorem actual_drift_panel_integral {v w : ℝ} (hv : 0<v) (h : v≤w) :
    (∫ r in v..w,pairDrift r)≤(w-v)*pairDrift w := by
  have hi := intervalIntegral.integral_mono_on h (pairDrift_integrable hv h)
    (intervalIntegrable_const (μ:=volume) (a:=v) (b:=w))
    (fun r hr=>pairDrift_monotone (hv.trans_le hr.1) hr.2)
  simpa using hi

end Caloric.Actual
