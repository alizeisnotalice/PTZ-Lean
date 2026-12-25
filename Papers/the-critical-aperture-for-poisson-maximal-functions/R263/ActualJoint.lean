import R263.ActualKernel

namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

lemma heatKernel_pos {d:ℕ} {s:ℝ} (hs:0<s) (x z:Space d) :
    0<heatKernel d s x z := by
  rw [heatKernel_exp _ _ _ hs]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

lemma heatKernel_power_bridge {d:ℕ} (q s:ℝ) (hs:0<s) (x y z:Space d) :
    heatKernel d s y z ^ q * heatKernel d s x z ^ (1-q) =
    exp ((q^2-q)*radiusSq (y-x)/(4*s)) *
      heatKernel d s (q • y+(1-q) • x) z := by
  simp_rw [heatKernel_exp _ _ _ hs]
  let C:ℝ:=(4*Real.pi*s)^(-(d:ℝ)/2)
  have hC:0<C:=Real.rpow_pos_of_pos (by positivity) _
  change (C*exp (-radiusSq (z-y)/(4*s)))^q*(C*exp (-radiusSq (z-x)/(4*s)))^(1-q)=
    exp ((q^2-q)*radiusSq (y-x)/(4*s))*(C*exp (-radiusSq (z-(q • y+(1-q) • x))/(4*s)))
  rw [Real.mul_rpow hC.le (exp_nonneg _),Real.mul_rpow hC.le (exp_nonneg _),← Real.exp_mul,← Real.exp_mul]
  rw [show C^q*exp (-radiusSq (z-y)/(4*s)*q)*(C^(1-q)*exp (-radiusSq (z-x)/(4*s)*(1-q))) =
      (C^q*C^(1-q))*exp (-radiusSq (z-y)/(4*s)*q + -radiusSq (z-x)/(4*s)*(1-q)) by rw [Real.exp_add]; ring,
      ← Real.rpow_add hC,add_sub_cancel,Real.rpow_one]
  rw [show exp ((q^2-q)*radiusSq (y-x)/(4*s))*(C*exp (-radiusSq (z-(q • y+(1-q) • x))/(4*s)))=
      C*exp (((q^2-q)*radiusSq (y-x)/(4*s))+ -radiusSq (z-(q • y+(1-q) • x))/(4*s)) by rw [Real.exp_add]; ring]
  have hsum:q*radiusSq (z-y)+(1-q)*radiusSq (z-x)=
      radiusSq (z-(q • y+(1-q) • x))+(q-q^2)*radiusSq (y-x) := by
    unfold radiusSq
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  congr 2
  calc
    _ = -(q*radiusSq (z-y)+(1-q)*radiusSq (z-x))/(4*s) := by ring
    _ = _ := by rw [hsum]; ring

lemma heatDensity_power_bridge {d:ℕ} (q s:ℝ) (hs:0<s) (x y z:Space d) :
    heatDensity s y z ^ q * heatDensity s x z ^ (1-q) =
      ENNReal.ofReal (exp ((q^2-q)*radiusSq (y-x)/(4*s))) *
      heatDensity s (q • y+(1-q) • x) z := by
  unfold heatDensity
  rw [ENNReal.ofReal_rpow_of_pos (heatKernel_pos hs y z),
      ENNReal.ofReal_rpow_of_pos (heatKernel_pos hs x z),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (heatKernel_nonneg _ _ _) _),
      heatKernel_power_bridge q s hs x y z,ENNReal.ofReal_mul (exp_nonneg _)]

def jointDensity {d:ℕ} (t:ℝ) (x:Space d) (v:ℝ×Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (k t v.1)*heatDensity v.1 x v.2
def jointMeasure (d:ℕ) : Measure (ℝ×Space d) :=
  (volume.restrict (Ioi (0:ℝ))).prod volume
lemma jointDensity_meas {d:ℕ} (t:ℝ) (x:Space d):
    Measurable (jointDensity t x) := jointDensity_measurable t x

lemma joint_spatial_integral {d:ℕ} {t c a s:ℝ} (ht:0<t) (hc:0<c) (hs:0<s)
    (x y:Space d) :
    (∫⁻ z, jointDensity t y (s,z)^conjExp a*jointDensity (c*t) x (s,z)^(1-conjExp a)) =
      ENNReal.ofReal ((k t s)^conjExp a*(k (c*t) s)^(1-conjExp a)*
        exp ((conjExp a^2-conjExp a)*radiusSq (y-x)/(4*s))) := by
  let q:=conjExp a
  have hpoint (z:Space d) :
      jointDensity t y (s,z)^q*jointDensity (c*t) x (s,z)^(1-q) =
      ENNReal.ofReal ((k t s)^q*(k (c*t) s)^(1-q)*
        exp ((q^2-q)*radiusSq (y-x)/(4*s))) *
        heatDensity s (q • y+(1-q) • x) z := by
    change (ENNReal.ofReal (k t s)*heatDensity s y z)^q*(ENNReal.ofReal (k (c*t) s)*heatDensity s x z)^(1-q)=_
    have hy:heatDensity s y z≠⊤:=ENNReal.ofReal_ne_top
    have hx:heatDensity s x z≠⊤:=ENNReal.ofReal_ne_top
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hy,ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hx]
    rw [show ENNReal.ofReal (k t s)^q*heatDensity s y z^q*
        (ENNReal.ofReal (k (c*t) s)^(1-q)*heatDensity s x z^(1-q))=
        (ENNReal.ofReal (k t s)^q*ENNReal.ofReal (k (c*t) s)^(1-q))*
          (heatDensity s y z^q*heatDensity s x z^(1-q)) by ac_rfl,
      heatDensity_power_bridge q s hs x y z,
      ENNReal.ofReal_rpow_of_pos (k_pos ht hs),
      ENNReal.ofReal_rpow_of_pos (k_pos (mul_pos hc ht) hs)]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (k_nonneg ht.le hs) _),
      ← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (k_nonneg ht.le hs) _)
        (Real.rpow_nonneg (k_nonneg (mul_pos hc ht).le hs) _))]
  change (∫⁻ z,jointDensity t y (s,z)^q*jointDensity (c*t) x (s,z)^(1-q))=_
  rw [lintegral_congr hpoint]
  rw [lintegral_const_mul _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ hs,mul_one]

lemma joint_moment_bound {d:ℕ} {a c α t:ℝ} (ha:1<a) (hc:0<c) (ht:0<t)
    (hD:0<discriminant a c α) (x y:Space d) (hxy:radius (y-x)≤α*t) :
    ∫⁻ v, jointDensity t y v^conjExp a * jointDensity (c*t) x v^(1-conjExp a) ∂jointMeasure d ≤
      ENNReal.ofReal (c^(1-conjExp a)/√(discriminant a c α)) := by
  unfold jointMeasure
  rw [lintegral_prod _ (((jointDensity_meas t y).pow_const _).mul ((jointDensity_meas _ x).pow_const _)).aemeasurable]
  calc
    _ = ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal ((k t s)^conjExp a*(k (c*t) s)^(1-conjExp a)*
        exp ((conjExp a^2-conjExp a)*radiusSq (y-x)/(4*s))) := by
      exact setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun s hs=>joint_spatial_integral ht hc hs x y)
    _ ≤ ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal ((c^(1-conjExp a)/√(discriminant a c α))*
        k (√(discriminant a c α)*t) s) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply ENNReal.ofReal_le_ofReal
      rw [← radius_sq]
      exact joint_moment_integrand_le ha hc ht hs hD (radius_nonneg _) hxy
    _ = _ := by
      have hpos:0<√(discriminant a c α)*t:=by positivity
      have hnn:0≤c^(1-conjExp a)/√(discriminant a c α):=by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_k hpos).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs=>mul_nonneg hnn (k_nonneg hpos.le hs)),
        integral_const_mul,integral_k hpos,mul_one]

end
end R263
