import R324.ActualShortOffsetRawLp
import R324.ActualBalancedInterpolation
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma shortOffsetFactor_ne_zero (m:ℕ)(h:ℤ):shortOffsetFactor m h≠0:=by
  unfold shortOffsetFactor
  split_ifs
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  · norm_num
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt (ENNReal.ofReal_pos.mpr (zpow_pos shortQReal_pos _)))
lemma shortOffsetFactor_ne_top (m:ℕ)(h:ℤ):shortOffsetFactor m h≠⊤:=by
  unfold shortOffsetFactor
  split_ifs
  · exact ENNReal.ofReal_ne_top
  · norm_num
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) ENNReal.ofReal_ne_top
def shortInterpolationCoeff (r p s:ℝ)(Cr Cs:ℝ≥0∞):ℝ≥0∞:=
  ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹+
  ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹
def shortDecayExponent (p:ℝ):ℝ:=
  if p<2 then (p-(p+1)/2)/(2-(p+1)/2) else if 2<p then (2*p-p)/(2*p-2) else 1
def shortDecayC (p:ℝ):ℝ≥0∞:=
  if p<2 then shortInterpolationCoeff ((p+1)/2) p 2 (shortOffsetUniversalRawC ((p+1)/2)) 1024
  else if 2<p then shortInterpolationCoeff 2 p (2*p) 1024 (shortOffsetUniversalRawC (2*p))
  else 1024
lemma shortDecayExponent_pos {p:ℝ}(hp:1<p):0<shortDecayExponent p:=by
  unfold shortDecayExponent
  split_ifs with h h'
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)
  · norm_num

lemma shortOffsetUniversalRawC_finite {p:ℝ}(hp:1<p):shortOffsetUniversalRawC p≠⊤:=by
  unfold shortOffsetUniversalRawC
  apply ENNReal.mul_ne_top _ _
  · split_ifs with h h'
    · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
      have hq:1<p/2:=by linarith
      exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
    · have hq:1<p/(p-1)/2:=by
        rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
        linarith
      apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
      refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
      exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
    · norm_num
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (heatAdaptiveLpC_ne_top p)

lemma shortInterpolationCoeff_finite (r p s:ℝ){Cr Cs:ℝ≥0∞}(hCr:Cr≠⊤)(hCs:Cs≠⊤):shortInterpolationCoeff r p s Cr Cs≠⊤:=by
  unfold shortInterpolationCoeff
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCr) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCs) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top⟩
lemma shortDecayC_finite {p:ℝ}(hp:1<p):shortDecayC p≠⊤:=by
  unfold shortDecayC
  split_ifs
  · exact shortInterpolationCoeff_finite _ _ _ (shortOffsetUniversalRawC_finite (by linarith)) (by norm_num)
  · exact shortInterpolationCoeff_finite _ _ _ (by norm_num) (shortOffsetUniversalRawC_finite (by linarith))
  · norm_num

theorem actual_short_offset_interpolated_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hA:circularEnergyL1 K≤1)
    (hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m)(S:Finset ℤ)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,(∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) (heatDifference (j-h) f) x)^2)^(p/2))≤
      shortDecayC p*(shortOffsetFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let T:=shortOffsetOperator K S h
  let d:=shortOffsetFactor m h
  have hmT:∀g,BoundedData volume g→Measurable (T g):=fun g hg=>shortOffsetOperator_measurable hmK S h hg.1
  have hpT:∀g,BoundedData volume g→∀x,0≤T g x:=fun g _=>shortOffsetOperator_nonnegative K S h g
  have hsT:∀g k,BoundedData volume g→BoundedData volume k→∀x,T (g+k) x≤2*(T g x+T k x):=
    fun g k hg hk=>shortOffsetOperator_coarse_sublinear hmK hK S h hg hk
  have hRaw:∀q:ℝ,1<q→∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((T g x)^q))≤
      shortOffsetUniversalRawC q*(∫⁻x,ENNReal.ofReal (‖g x‖^q)):=by
    intro q hq g hg
    exact (actual_short_offset_raw_Lp hmK hK S h hg hq).trans (mul_le_mul_right' (shortOffsetRawC_le_universal hK hA hq) _)
  have h2:∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((T g x)^(2:ℝ)))≤
      (1024*d)*(∫⁻x,ENNReal.ofReal (‖g x‖^(2:ℝ))) :=by
    intro g hg
    have hB:=actual_short_offset_L2_bounded hmK hK hZero m 1 hA (by simpa using hAtom) S h hg.1 hg.2.2.choose_spec.2
    simp only [mul_one] at hB
    unfold T
    simp_rw [shortOffsetOperator_power hmK hK S h hg 2 (by norm_num)]
    norm_num
    simpa [d,Real.rpow_two] using hB
  simp_rw [←shortOffsetOperator_power hmK hK S h hf p (by linarith:0<p)]
  change (∫⁻x,ENNReal.ofReal ((T f x)^p))≤_
  by_cases hP:p<2
  · have hr:1<(p+1)/2:=by linarith
    have hI:=actual_balanced_sublinear T hmT hpT hsT (r:=(p+1)/2) (p:=p) (s:=2)
      (by linarith) (by linarith) hP hp (shortOffsetUniversalRawC ((p+1)/2)) 1024 d
      (shortOffsetFactor_ne_zero m h) (shortOffsetFactor_ne_top m h) false
      (by simpa using hRaw ((p+1)/2) hr) (by simpa using h2) hf
    simpa [shortDecayC,shortDecayExponent,hP,shortInterpolationCoeff,d] using hI
  · by_cases hQ:2<p
    · have hI:=actual_balanced_sublinear T hmT hpT hsT (r:=2) (p:=p) (s:=2*p)
        (by norm_num) hQ (by linarith) hp 1024 (shortOffsetUniversalRawC (2*p)) d
        (shortOffsetFactor_ne_zero m h) (shortOffsetFactor_ne_top m h) true
        (by simpa using h2) (by simpa using hRaw (2*p) (by linarith)) hf
      simpa [shortDecayC,shortDecayExponent,hP,hQ,shortInterpolationCoeff,d] using hI
    · have he:p=2:=by linarith
      subst p
      simpa [shortDecayC,shortDecayExponent,d] using h2 f hf
end
end R324
