import R339.CSWZNonstickyScalar
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3500000

lemma dyScale_neg_depth_mono {j h:ℕ}{a e:ℝ}(H:a*(j:ℝ)≤e*(h:ℝ)):
    dyScale j^(-a)≤dyScale h^(-e):=by
  simpa only [baseScale,one_mul] using baseScale_rpow_depth_mono (B:=1) (by norm_num) H

lemma dyScale_neg_pow_nat (j d:ℕ)(a:ℝ):(dyScale j^(-a))^d=dyScale j^(-((d:ℝ)*a)):=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (dyScale_pos j).le]
  congr 1
  ring

lemma actual_finite_positive_budget (A:Finset ℝ)(hA:∀x∈A,0<x):
    ∃b:ℝ,0<b∧∀x∈A,b≤x:=by
  by_cases h:A.Nonempty
  · exact ⟨A.min' h,hA _ (Finset.min'_mem A h),fun x hx=>Finset.min'_le A x hx⟩
  · exact ⟨1,by norm_num,fun x hx=>(h ⟨x,hx⟩).elim⟩

lemma actual_depth_threshold {a:ℝ}(ha:0<a)(R:ℝ):
    ∀ᶠ j:ℕ in atTop,R≤a*(j:ℝ):=by
  obtain ⟨N,hN⟩:=exists_nat_gt (R/a)
  filter_upwards [eventually_ge_atTop N] with j hj
  have H: R/a ≤ (j:ℝ):=hN.le.trans (by exact_mod_cast hj)
  simpa only [mul_comm] using (div_le_iff₀ ha).mp H

/-- Exact loss powers of the two actual slablet branches, with fixed
positive dimensional constants paid from an arbitrary dyadic reserve. -/
theorem actual_nonsticky_loss_powers (k m j:ℕ){a K:ℝ}(ha:0<a)(hK:0≤K)(hKb:K≤dyScale j^(-a))
    (hSmall:(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-a))
    (hLarge:(2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-a))
    (hEight:8≤dyScale j^(-a)):
    let L:=dyScale j^(-a)
    L^4*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-(5*a))∧
    (2*K)^2*((L*L)*(2*K)*K)≤dyScale j^(-(7*a))∧
    (2*K)^2*((2*K)*(K*(L*L)))≤dyScale j^(-(7*a))∧
    L^3*K^2*(2*K)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)≤dyScale j^(-(13*a)):=by
  let L:=dyScale j^(-a)
  have hL:0<L:=Real.rpow_pos_of_pos (dyScale_pos j) _
  have hPow:∀d:ℕ,L^d=dyScale j^(-((d:ℝ)*a)):=fun d=>dyScale_neg_pow_nat j d a
  have hSp:(2*K)^2*((L*L)*(2*K)*K)≤dyScale j^(-(7*a)):=by
    calc
      _=8*L^2*K^4:=by ring
      _≤8*L^2*L^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKb 4) (by positivity)
      _=8*L^6:=by ring
      _≤L*L^6:=mul_le_mul_of_nonneg_right hEight (by positivity)
      _=L^7:=by ring
      _=_:=by rw [hPow];norm_num
  refine ⟨?_,hSp,?_,?_⟩
  · calc
      _≤L^4*L:=mul_le_mul_of_nonneg_left hSmall (by positivity)
      _=L^5:=by ring
      _=_:=by rw [hPow];norm_num
  · convert hSp using 1 <;> ring
  · calc
      _=L^3*K^9*((2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*(((4*m+5:ℕ)^k:ℝ)^2)):=by ring
      _≤L^3*L^9*L:=mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK hKb 9) (by positivity)) hLarge (by positivity) (by positivity)
      _=L^13:=by ring
      _=_:=by rw [hPow];norm_num
end
end R339.CSWZ
