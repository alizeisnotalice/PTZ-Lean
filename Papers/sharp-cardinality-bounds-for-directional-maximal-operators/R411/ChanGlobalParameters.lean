import R411.ChanCutParameters
import R411.Exponents
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace R411
open Set Filter Metric
open scoped Topology Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def chanNetExponent (d k:ℕ) := 3+(2*d+3)*(2*k)

lemma chanNetGrowth_pow2 {d k s N:ℕ}
    (hb:3  ≤  2^s) (hd:d+2  ≤  2^s) (hN:N  ≤  2^s) :
    8*chanPatternCap (d+1) k N  ≤  2^(chanNetExponent d k*s) := by
  let b:ℕ:=2^s
  have hb' : 0 < b := by dsimp[b];positivity
  have hP : 2*N+1  ≤  b^2 := by
    change N  ≤  b at hN
    nlinarith [show 3  ≤  b from hb,Nat.mul_le_mul_left 2 hN]
  have hC : (d+2)*(2*N+1)^(d+1)  ≤  b^(2*d+3) := by
    calc
      _  ≤  b*(b^2)^(d+1) := Nat.mul_le_mul hd (Nat.pow_le_pow_left hP _)
      _=b^(2*d+3) := by rw [←pow_mul,←pow_succ'];congr 1
  have H : 8*chanPatternCap (d+1) k N  ≤  b^3*(b^(2*d+3))^(2*k) := by
    unfold chanPatternCap
    apply Nat.mul_le_mul
    · calc
        8=2^3 := rfl
        _  ≤  b^3 := Nat.pow_le_pow_left (by omega) _
    · apply Nat.pow_le_pow_left
      exact hC
  refine H.trans_eq ?_
  calc
    _=b^(chanNetExponent d k) := by
      change b^3*(b^(2*d+3))^(2*k)=b^(chanNetExponent d k)
      rw [←pow_mul b (2*d+3) (2*k),←pow_add b 3 ((2*d+3)*(2*k))]; rfl
    _=2^(chanNetExponent d k*s) := by dsimp[b]; rw [←pow_mul,mul_comm]

lemma chanPow2_rpow (s:ℕ) (t:ℝ) :
    ((2:ℝ)^s)^t=Real.exp (Real.log 2*(s:ℝ)*t) := by
  rw [←Real.rpow_natCast_mul (by norm_num : 0  ≤  (2:ℝ)),Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  congr 1
  ring

lemma chanPow2_weighted_decay {t:ℝ} (ht:0 < t) :
    Tendsto (fun s:ℕ=>(s:ℝ)*((2:ℝ)^s)^(-t)) atTop (𝓝 0) := by
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2*t) (mul_pos hLog ht)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  convert H using 1
  ext s
  simp only [Function.comp_apply,Real.rpow_one,chanPow2_rpow]
  congr 1
  ring

lemma chanPow2_decay {t:ℝ} (ht:0 < t) :
    Tendsto (fun s:ℕ=>((2:ℝ)^s)^(-t)) atTop (𝓝 0) := by
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (Real.log 2*t) (mul_pos hLog ht)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  convert H using 1
  ext s
  simp only [Function.comp_apply,Real.rpow_zero,one_mul,chanPow2_rpow]
  congr 1
  ring

lemma chanBoundaryCoeff_closed {d b:ℕ} (hd:2  ≤  d) (hb:0 < b) {K:ℝ} (hK:0 < K) :
    (b:ℝ)*chanBoundaryCoeff d b K/(b:ℝ)^(β d)=
      2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)*(b:ℝ)^(-(β d-α0 d))+(b:ℝ)^(-β d) := by
  have hbR:0 < (b:ℝ) := by exact_mod_cast hb
  have hdEq:((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1  ≤  d),Nat.cast_one]
  have hExp : 1-((d-1:ℕ):ℝ)⁻¹-β d=-(β d-α0 d) := by rw [α0,hdEq,one_div];ring
  unfold chanBoundaryCoeff
  rw [Real.div_rpow (by positivity) hbR.le,mul_add,mul_inv_cancel₀ hbR.ne',add_div]
  have H : (b:ℝ)*(2*((8*K)^(((d-1:ℕ):ℝ)⁻¹)/(b:ℝ)^(((d-1:ℕ):ℝ)⁻¹)))/(b:ℝ)^(β d) =
      2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)*((b:ℝ)^(1-((d-1:ℕ):ℝ)⁻¹-β d)) := by
    rw [Real.rpow_sub hbR,Real.rpow_sub hbR,Real.rpow_one]
    ring
  rw [H,hExp,Real.rpow_neg hbR.le (β d),one_div]

/-- Fixed b can absorb the lower-dimensional boundary penalty without
loss in the leading exponent. Choose b=2^s, while sample size exponent
m grows only linearly in s. All constants depend only on d and the
bounded-facet arrangement constant, and not on the points or weights. -/
theorem chanRefinement_parameters {d:ℕ} (hd:2  ≤  d) (k:ℕ) {K B:ℝ}
    (hK:0 < K) (hB:0 < B) :
    ∃ b m p:ℕ, 4  ≤  b ∧ d  ≤  m ∧ K  ≤  (b:ℝ)/4 ∧
      (∀ N  ≤  b,8*chanPatternCap (d+1) k N  ≤  2^m) ∧
      Real.exp B*(16*(m:ℝ)*B*chanBoundaryCoeff d b K)  ≤  (p:ℝ)/(b:ℝ) ∧
      (p:ℝ)  ≤  (b:ℝ)^(β d)/2 := by
  let M:=chanNetExponent d k
  have hM:0 < M:=by dsimp[M,chanNetExponent];omega
  have hβ:0 < β d := (tree_exponents_order hd).1.trans (tree_exponents_order hd).2.1
  have hGap:0 < β d-α0 d := sub_pos.mpr ((α0_lt_γ hd).trans (tree_exponents_order hd).2.1)
  let b (s:ℕ):ℕ:=2^s
  let m (s:ℕ):ℕ:=M*s
  let T (s:ℕ):ℝ:=(b s:ℝ)*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)
  let p (s:ℕ):ℕ:=⌈T s⌉₊
  have hbn : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro s
    change s ≤ 2^s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      have H:0 < (2:ℕ)^s := by positivity
      omega
  have hmn : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro s
    change s ≤ M*s
    simpa using (Nat.mul_le_mul_right s (show 1 ≤ M by omega))
  have hT0 : Tendsto (fun s:ℕ=>(T s+1)/(b s:ℝ)^(β d)) atTop (𝓝 0) := by
    let C:ℝ:=Real.exp B*16*(M:ℝ)*B
    let D:ℝ:=2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)
    have h1 := (chanPow2_weighted_decay hGap).const_mul (C*D)
    have h2 := (chanPow2_weighted_decay hβ).const_mul C
    have h3 := chanPow2_decay hβ
    convert ((h1.add h2).add h3) using 1
    · ext s
      let Q:ℝ := b s
      have hQ:0 < Q := by dsimp[Q,b];positivity
      have HE:=chanBoundaryCoeff_closed hd (show 0 < b s by dsimp[b];positivity) hK
      dsimp only [T]
      rw [add_div]
      change Q*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)/Q^(β d)+1/Q^(β d)=_
      rw [show Q*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)/Q^(β d) =
          Real.exp B*16*(m s:ℝ)*B*(Q*chanBoundaryCoeff d (b s) K/Q^(β d)) by ring]
      rw [HE,one_div,←Real.rpow_neg hQ.le]
      dsimp[m,b,Q,C,D]
      push_cast
      ring
    · ring_nf
  have hTarget : ∀ᶠ s in atTop,(T s+1)/(b s:ℝ)^(β d) < 1/2 :=
    hT0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hBreal : Tendsto (fun s=>(b s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hbn
  obtain ⟨s,hs,hmd,hKb,hTp⟩ := (hbn.eventually (eventually_ge_atTop (max 4 (d+2))) |>.and
    ((hmn.eventually (eventually_ge_atTop d)).and ((hBreal.eventually (eventually_ge_atTop (4*K))).and hTarget))).exists
  have hbs:4  ≤  b s := (le_max_left _ _).trans hs
  have hbs0:0 < (b s:ℝ) := by exact_mod_cast (show 0 < b s by omega)
  have hTs:0  ≤  T s := by dsimp[T,chanBoundaryCoeff];positivity
  refine ⟨b s,m s,p s,hbs,hmd,by linarith,?_,?_,?_⟩
  · intro N hN
    exact chanNetGrowth_pow2 (show 3 ≤ 2^s from (show 3 ≤ b s by omega)) ((le_max_right _ _).trans hs) hN
  · apply (le_div_iff₀ hbs0).mpr
    have H: T s  ≤  p s := Nat.le_ceil _
    dsimp[T] at H
    convert H using 1 <;> ring
  · have H : (p s:ℝ) < T s+1 := Nat.ceil_lt_add_one hTs
    have HH := (div_lt_iff₀ (Real.rpow_pos_of_pos hbs0 _)).mp hTp
    linarith
end
end R411
