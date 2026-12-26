import R324.ActualPathGaugeSumLp
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longAtomNormC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  (pathSumLoss kind p)^(1/p)*(longDecayC kind p q)^(1/p)*
    (2*(3+(1-(ENNReal.ofReal (1/2:ℝ))^(2*shortDecayExponent p/p))⁻¹+
    (1-annularHighRatio^(2*shortDecayExponent p/p))⁻¹))
lemma longAtomNormC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    longAtomNormC kind p q≠⊤:=by
  have hu:0<2*shortDecayExponent p/p:=by have:=shortDecayExponent_pos hp;positivity
  have h1:(ENNReal.ofReal (1/2:ℝ))^(2*shortDecayExponent p/p)<1:=by
    rw [←ENNReal.one_rpow (2*shortDecayExponent p/p)]
    exact ENNReal.rpow_lt_rpow (by norm_num) hu
  have h2:annularHighRatio^(2*shortDecayExponent p/p)<1:=by
    rw [←ENNReal.one_rpow (2*shortDecayExponent p/p)]
    apply ENNReal.rpow_lt_rpow _ hu
    unfold annularHighRatio
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  unfold longAtomNormC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (pathSumLoss_finite kind hp))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (longDecayC_finite kind hp hq)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,
      ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h1))⟩,ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt h2))⟩))

/-- Uniform all-p finite offset synthesis, with only linear angular atom
cost m+1, including the real jump threshold. -/
theorem actual_doubleSummedOffset_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S H:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>∑h∈H,doubleLocalizedTail K S h (l i) f x))^p)≤
      (longAtomNormC kind p q*((m:ℝ≥0∞)+1))^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let a:=fun (h:H) x i=>doubleLocalizedTail K S h.1 (l i) f x
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let C:=longDecayC kind p q
  let u:=shortDecayExponent p/p
  have hu:0<u:=div_pos (shortDecayExponent_pos hp) (by linarith)
  have hu1:u≤1:=div_le_one (by linarith:0<p) |>.2 ((shortDecayExponent_le_one hp).trans hp.le)
  let c:=fun (h:H)=>C^(1/p)*(doubleLongDecayFactor m h.1)^u*J^(1/p)
  have hc:∀h,c h≠⊤:=fun h=>ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (longDecayC_finite kind hp hq))
      (ENNReal.rpow_ne_top_of_nonneg hu.le (doubleLongDecayFactor_finite _ _)))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundedData_power_finite hf hp))
  have hm:∀h i,Measurable (fun x=>a h x i):=fun h i=>(doubleLocalizedTotal_boundedData hmK hK (S.filter (fun j=>l i≤j)) _ hf).1
  have hBudget:∀h v,0<v→(∫⁻x,pathNorm kind q v (a h x)^p)≤(c h)^p:=by
    intro h v hv
    have hI:=actual_doubleLocalized_interpolated_Lp hmK hK hZero m hLA hAtom kind S l hl h.1 hf hp hq hv
    simp_rw [longGaugePow_eq_pathNorm _ _ _ _ hq (by linarith:0<p)] at hI
    unfold a c
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul]
    have he:1/p*p=1:=by field_simp [ne_of_gt (by linarith:0<p)]
    have hU:u*p=shortDecayExponent p:=by unfold u;field_simp [ne_of_gt (by linarith:0<p)]
    simp only [he,ENNReal.rpow_one,hU]
    exact hI
  have hS:=actual_pathSumReceiver_Lp volume a hm kind c hc hp hq hlam hBudget
  have hEq:∀x i,∑h:H,a h x i=∑h∈H,doubleLocalizedTail K S h (l i) f x:=fun x i=>
    Finset.sum_attach H (fun h:ℤ=>doubleLocalizedTail K S h (l i) f x)
  simp_rw [hEq] at hS
  refine hS.trans ?_
  have hCsum:∑h:H,c h=C^(1/p)*(∑h∈H,(doubleLongDecayFactor m h)^u)*J^(1/p):=by
    unfold c
    rw [←Finset.sum_mul,←Finset.mul_sum]
    congr 2
    exact Finset.sum_attach H (fun h:ℤ=>(doubleLongDecayFactor m h)^u)
  rw [hCsum]
  have hBsum:∑h∈H,(doubleLongDecayFactor m h)^u≤
      2*(3+(1-(ENNReal.ofReal (1/2:ℝ))^(2*u))⁻¹+(1-annularHighRatio^(2*u))⁻¹)*((m:ℝ≥0∞)+1):=
    (doubleLong_power_sum m H hu hu1).trans ((mul_le_mul_left' (longRootBudget_linear m (by positivity:0<2*u)) _).trans_eq (by ring))
  refine (mul_le_mul_left' (ENNReal.rpow_le_rpow (mul_le_mul_right' (mul_le_mul_left' hBsum _) _) (by linarith:0≤p)) _).trans_eq ?_
  unfold longAtomNormC u C
  have he:1/p*p=1:=by field_simp [ne_of_gt (by linarith:0<p)]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,he,ENNReal.rpow_one,
    show 2*(shortDecayExponent p/p)=2*shortDecayExponent p/p by ring]
  ring
end
end R324
