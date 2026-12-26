import R324.ActualLongRawUniformC
import R324.ActualLongPathGauge
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longDecayC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  if p<2 then shortInterpolationCoeff ((p+1)/2) p 2 (longRawC kind ((p+1)/2) q unitReferenceKernel) (doubleLongDecayC2 q)
  else if 2<p then shortInterpolationCoeff 2 p (2*p) (doubleLongDecayC2 q) (longRawC kind (2*p) q unitReferenceKernel)
  else doubleLongDecayC2 q
lemma longDecayC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):longDecayC kind p q≠⊤:=by
  have h2:doubleLongDecayC2 q≠⊤:=ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  unfold longDecayC
  split_ifs
  · exact shortInterpolationCoeff_finite _ _ _ (longRawC_reference_finite _ (by linarith) hq) h2
  · exact shortInterpolationCoeff_finite _ _ _ h2 (longRawC_reference_finite _ (by linarith) hq)
  · exact h2
lemma actual_longGauge_raw {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(hLA:annularL1 K≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^p))≤
      longRawC kind p q unitReferenceKernel*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  simp_rw [longGauge_moment _ _ _ _ hq (by linarith:0<p)]
  refine le_trans ?_ (mul_le_mul_right' (longRawC_reference_le kind hK hLA hp) _)
  obtain ⟨hM,hV,hJ⟩:=actual_doubleLong_raw_MVJ hmK hK S l hl h hf hp hq hlam
  unfold longGaugeSq longRawC
  split_ifs
  · exact hM
  · simpa [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring] using hV
  · exact hJ
lemma actual_longGauge_decay2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {q lam:ℝ}(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^(2:ℝ)))≤
      doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^(2:ℝ))) :=by
  simp_rw [longGauge_moment _ _ _ _ hq (by norm_num:0<(2:ℝ)),show (2:ℝ)/2=1 by norm_num,ENNReal.rpow_one,Real.rpow_two]
  obtain ⟨hM,hV,hJ⟩:=actual_doubleLocalized_decay_L2 hmK hK hZero m hLA hAtom S h l hl hq hlam hf
  unfold longGaugeSq
  split_ifs
  · exact hM
  · exact hV
  · exact hJ

-- Actual all-p interpolation, with a half-threshold *input* jump
-- envelope. This is not an assumed sublinear norm for jump counts.
theorem actual_doubleLocalized_interpolated_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,ENNReal.ofReal ((longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) f x))^p))≤
      longDecayC kind p q*(doubleLongDecayFactor m h)^(shortDecayExponent p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let T:=fun (g:Plane→ℂ) x=>longGauge kind q lam (fun i=>doubleLocalizedTail K S h (l i) g x)
  let U:=fun (g:Plane→ℂ) x=>longGauge kind q (lam/2) (fun i=>doubleLocalizedTail K S h (l i) g x)
  let d:=doubleLongDecayFactor m h
  have hm:∀u:ℝ,∀g,BoundedData volume g→Measurable (fun x=>longGauge kind q u (fun i=>doubleLocalizedTail K S h (l i) g x)):=by
    intro u g hg
    apply longGauge_measurable
    intro i
    unfold doubleLocalizedTail
    exact (doubleLocalizedTotal_boundedData hmK hK _ _ hg).1
  have hpos:∀u:ℝ,∀g:Plane→ℂ,BoundedData volume g→∀x,0≤longGauge kind q u (fun i=>doubleLocalizedTail K S h (l i) g x):=
    fun u g _ x=>longGauge_nonneg _ _ _ _
  have hsub:∀g k,BoundedData volume g→BoundedData volume k→∀x,T (g+k) x≤2*(U g x+U k x):=by
    intro g k hg hk x
    unfold T U
    simp_rw [doubleLocalizedTail_add_bounded hmK hK S h _ hg hk]
    exact longGauge_split kind q lam _ _ hq
  have hRaw:∀r:ℝ,1<r→∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((U g x)^r))≤
      longRawC kind r q unitReferenceKernel*(∫⁻x,ENNReal.ofReal (‖g x‖^r)):=
    fun r hr g hg=>actual_longGauge_raw hmK hK hLA kind S l hl h hg hr hq (by positivity)
  have h2:∀g,BoundedData volume g→(∫⁻x,ENNReal.ofReal ((U g x)^(2:ℝ)))≤
      (doubleLongDecayC2 q*d)*(∫⁻x,ENNReal.ofReal (‖g x‖^(2:ℝ))) :=
    fun g hg=>actual_longGauge_decay2 hmK hK hZero m hLA hAtom kind S l hl h hg hq (by positivity)
  change (∫⁻x,ENNReal.ofReal ((T f x)^p))≤_
  by_cases hP:p<2
  · have hr:1<(p+1)/2:=by linarith
    have hI:=actual_balanced_split T U (hm lam) (hpos lam) (hm (lam/2)) (hpos (lam/2)) hsub
      (r:=(p+1)/2) (p:=p) (s:=2) (by linarith) (by linarith) hP hp
      (longRawC kind ((p+1)/2) q unitReferenceKernel) (doubleLongDecayC2 q) d
      (doubleLongDecayFactor_ne_zero m h) (doubleLongDecayFactor_finite m h) false
      (by simpa using hRaw ((p+1)/2) hr) (by simpa using h2) hf
    simpa [longDecayC,shortDecayExponent,hP,shortInterpolationCoeff,d] using hI
  · by_cases hQ:2<p
    · have hI:=actual_balanced_split T U (hm lam) (hpos lam) (hm (lam/2)) (hpos (lam/2)) hsub
        (r:=2) (p:=p) (s:=2*p) (by norm_num) hQ (by linarith) hp
        (doubleLongDecayC2 q) (longRawC kind (2*p) q unitReferenceKernel) d
        (doubleLongDecayFactor_ne_zero m h) (doubleLongDecayFactor_finite m h) true
        (by simpa using h2) (by simpa using hRaw (2*p) (by linarith)) hf
      simpa [longDecayC,shortDecayExponent,hP,hQ,shortInterpolationCoeff,d] using hI
    · have he:p=2:=by linarith
      subst p
      simpa [longDecayC,shortDecayExponent,d,T] using
        actual_longGauge_decay2 hmK hK hZero m hLA hAtom kind S l hl h hf hq hlam
end
end R324
