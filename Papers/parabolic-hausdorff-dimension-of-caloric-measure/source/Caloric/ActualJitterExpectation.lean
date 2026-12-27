import Caloric.ActualExteriorJitter

/-! Actual expected deficit of the exterior comparison kernel.  The
pointwise series uses actual Palm gaps and the mean is taken with respect
to their actual probability measure, not an abstract moment hypothesis. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset

lemma actual_pairPower_nat_summable : Summable (fun k:ℕ=>pairPower (k+1:ℕ)) := by
  have h (k:ℕ) : pairPower (k+1:ℕ)=affineDecay 1 1 (3/2) k := by
    rw [pairPower_rpow (by positivity)]
    unfold affineDecay
    push_cast
    congr 1 <;> ring
  simp_rw [h]
  exact affineDecay_summable (by norm_num) (by norm_num) (by norm_num)

lemma actual_pairPower_nat_sum_bound : (∑' k:ℕ,pairPower (k+1:ℕ))≤17/6 := by
  let f (k:ℕ) := pairPower (k+1:ℕ)
  have h2 : (4/3:ℝ)≤√2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have h3 : (5/3:ℝ)≤√3 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hA : f 1≤3/8 := by
    change ((2:ℝ)*√2)⁻¹≤3/8
    rw [←one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hB : f 2≤1/5 := by
    change ((3:ℝ)*√3)⁻¹≤1/5
    rw [←one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hC : f 0=1 := by norm_num [f,pairPower]
  have hD : f 3=1/8 := by norm_num [f,pairPower]
  have hTail : (∑' k:ℕ,f (k+4))≤1 := by
    have h := (affineDecay_tsum_bounds (c:=4) (P:=1) (a:=3/2)
      (by norm_num) (by norm_num) (by norm_num)).2
    have he (k:ℕ) : f (k+4)=affineDecay 4 1 (3/2) (k+1:ℕ) := by
      unfold f affineDecay
      rw [pairPower_rpow (by positivity)]
      push_cast
      congr 1 <;> ring
    simp_rw [he]
    have hE : (4:ℝ)^(1-3/2:ℝ)/(1*(3/2-1))=1 := by
      rw [show (1-3/2:ℝ)= -(1/2) by norm_num,Real.rpow_neg (by norm_num : 0≤(4:ℝ)),←sqrt_eq_rpow]
      norm_num
    simpa only [hE] using h
  change (∑' k:ℕ,f k)≤17/6
  rw [←actual_pairPower_nat_summable.sum_add_tsum_nat_add 4]
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,
    zero_add]
  change f 0+f 1+f 2+f 3+(∑' i:ℕ,f (i+4))≤17/6
  linarith

def actualExteriorJitterTerm (r:ℝ) (ω:RenewalSample) (k:ℕ) : ℝ :=
  exteriorJ (r+(k+1:ℕ)*pairSpacing)-
    exteriorJ (r+(k+1:ℕ)*pairSpacing+olderPalmExcess ω (k+1))

lemma actualExteriorJitterTerm_nonneg {r:ℝ} (hr:0<r) (ω:RenewalSample) (k:ℕ) :
    0≤actualExteriorJitterTerm r ω k := by
  exact (exteriorJ_shift_error (by unfold pairSpacing;positivity :0<r+(k+1:ℕ)*pairSpacing)
    (olderPalmExcess_nonneg ω (k+1))).1

lemma actualExteriorJitterTerm_upper {r:ℝ} (hr:0<r) (ω:RenewalSample) (k:ℕ) :
    actualExteriorJitterTerm r ω k≤olderPalmExcess ω (k+1)/
      (2*π*((k+1:ℕ)*pairSpacing)^(5/2:ℝ)) := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have hpos : 0<((k+1:ℕ):ℝ)*pairSpacing := by positivity
  have h := (exteriorJ_shift_error (by positivity :0<r+(k+1:ℕ)*pairSpacing)
    (olderPalmExcess_nonneg ω (k+1))).2
  apply h.trans
  apply div_le_div_of_nonneg_left (olderPalmExcess_nonneg _ _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity :0≤2*π)
  exact rpow_le_rpow hpos.le (by linarith) (by norm_num)

lemma actualExteriorJitterTerm_summable {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    Summable (actualExteriorJitterTerm r ω) := by
  let f (k:ℕ) := pairPower (r+(k+1:ℕ)*pairSpacing)/(3*π)
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have he (k:ℕ) : f k=affineDecay (r+pairSpacing) pairSpacing (3/2) k/(3*π) := by
    unfold f affineDecay
    rw [pairPower_rpow (by positivity)]
    congr 2 <;> push_cast <;> ring
  have hs:Summable f := by
    have hEq : f=(fun k:ℕ=>affineDecay (r+pairSpacing) pairSpacing (3/2) k/(3*π)) := funext he
    rw [hEq]
    exact (affineDecay_summable (by positivity) (by norm_num [pairSpacing])
      (by norm_num)).div_const _
  refine Summable.of_nonneg_of_le (fun k=>actualExteriorJitterTerm_nonneg hr ω k) ?_ hs
  intro k
  unfold actualExteriorJitterTerm f
  have hA := exteriorJ_upper (by positivity :0<r+(k+1:ℕ)*pairSpacing)
  have hB := exteriorJ_pos (by linarith [olderPalmExcess_nonneg ω (k+1),show (0:ℝ)≤(k+1:ℕ)*pairSpacing by positivity] :0<r+(k+1:ℕ)*pairSpacing+olderPalmExcess ω (k+1))
  linarith

def actualExteriorJitter (r:ℝ) (ω:RenewalSample) : ℝ :=
  ∑' k:ℕ,actualExteriorJitterTerm r ω k

lemma actualExteriorJitter_nonneg {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    0≤actualExteriorJitter r ω := by
  exact tsum_nonneg fun k=>actualExteriorJitterTerm_nonneg hr ω k

lemma actualExteriorJitter_measurable {r:ℝ} (hr:0<r) : Measurable (actualExteriorJitter r) := by
  have he (ω:RenewalSample) : actualExteriorJitter r ω=
      (∑' k:ℕ,ENNReal.ofReal (actualExteriorJitterTerm r ω k)).toReal := by
    rw [←ENNReal.ofReal_tsum_of_nonneg (actualExteriorJitterTerm_nonneg hr ω)
      (actualExteriorJitterTerm_summable hr ω),ENNReal.toReal_ofReal]
    · rfl
    · exact tsum_nonneg fun k=>actualExteriorJitterTerm_nonneg hr ω k
  rw [show actualExteriorJitter r=(fun ω=>(∑' k:ℕ,ENNReal.ofReal (actualExteriorJitterTerm r ω k)).toReal) from funext he]
  apply ENNReal.measurable_toReal.comp
  apply Measurable.tsum
  intro k
  apply ENNReal.measurable_ofReal.comp
  have hJ:Measurable exteriorJ := by unfold exteriorJ;fun_prop
  unfold actualExteriorJitterTerm
  exact measurable_const.sub (hJ.comp (measurable_const.add (olderPalmExcess_measurable (k+1))))

lemma actualExteriorJitter_expectedTerm {r:ℝ} (hr:0<r) (k:ℕ) :
    (∫⁻ω,ENNReal.ofReal (actualExteriorJitterTerm r ω k) ∂renewalPalm)≤
      ENNReal.ofReal (pairPower (k+1:ℕ)/(2*π*pairSpacing^(5/2:ℝ))) := by
  let D:ℝ := 2*π*((k+1:ℕ)*pairSpacing)^(5/2:ℝ)
  have hD:0<D := by unfold D pairSpacing;positivity
  calc
    _≤∫⁻ω,ENNReal.ofReal (olderPalmExcess ω (k+1)/D) ∂renewalPalm := by
      apply lintegral_mono
      intro ω
      apply ENNReal.ofReal_le_ofReal
      exact actualExteriorJitterTerm_upper hr ω k
    _=ENNReal.ofReal D⁻¹*(k+1:ℕ) := by
      simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.2 hD.le)]
      let F (ω:RenewalSample) := ENNReal.ofReal (olderPalmExcess ω (k+1))
      have hF : Measurable F := ENNReal.measurable_ofReal.comp (olderPalmExcess_measurable (k+1))
      change (∫⁻ω,ENNReal.ofReal D⁻¹*F ω ∂renewalPalm)=ENNReal.ofReal D⁻¹*(k+1:ℕ)
      rw [lintegral_const_mul _ hF]
      change ENNReal.ofReal D⁻¹*(∫⁻ω,ENNReal.ofReal (olderPalmExcess ω (k+1))∂renewalPalm)=_
      rw [olderPalmExcess_mean]
    _=ENNReal.ofReal (pairPower (k+1:ℕ)/(2*π*pairSpacing^(5/2:ℝ))) := by
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (inv_nonneg.2 hD.le)]
      congr 1
      have hk:0<((k+1:ℕ):ℝ) := by positivity
      have hP:0<pairSpacing := by norm_num [pairSpacing]
      unfold D
      rw [Real.mul_rpow hk.le hP.le,pairPower_rpow hk,show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hk.le]
      have hpow : ((k+1:ℕ):ℝ)^(5/2:ℝ)=((k+1:ℕ):ℝ)^(3/2:ℝ)*(k+1:ℕ) := by
        calc
          _=((k+1:ℕ):ℝ)^(3/2+1:ℝ):=by congr 1;norm_num
          _=_:=by rw [rpow_add hk,rpow_one]
      rw [hpow]
      field_simp [pi_ne_zero,ne_of_gt (rpow_pos_of_pos hk _),ne_of_gt (rpow_pos_of_pos hP _),hk.ne'] <;> ring

/-- Actual E_* Z ≤ literal coefficient. Every term comes from a genuine
older Palm gap and the pointwise full series is summable. -/
theorem actual_exterior_jitter_mean {r:ℝ} (hr:0<r) :
    (∫⁻ω,ENNReal.ofReal (actualExteriorJitter r ω) ∂renewalPalm)≤ENNReal.ofReal pairJitterCoeff := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have hD:0<2*π*pairSpacing^(5/2:ℝ) := by positivity
  unfold actualExteriorJitter
  simp_rw [ENNReal.ofReal_tsum_of_nonneg (actualExteriorJitterTerm_nonneg hr _)
    (actualExteriorJitterTerm_summable hr _)]
  rw [lintegral_tsum]
  · apply (ENNReal.tsum_le_tsum (actualExteriorJitter_expectedTerm hr)).trans
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>div_nonneg (pairPower_pos (by positivity)).le hD.le)
      (actual_pairPower_nat_summable.div_const _),tsum_div_const]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_of_nonneg_right actual_pairPower_nat_sum_bound hD.le).trans_eq
    unfold pairJitterCoeff
    have hE : pairSpacing^(5/2:ℝ)=pairSpacing^2*√pairSpacing := by
      rw [sqrt_eq_rpow,←rpow_natCast,←rpow_add hP];norm_num
    rw [hE]
    ring
  · intro k
    apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    have hJ:Measurable exteriorJ := by unfold exteriorJ;fun_prop
    unfold actualExteriorJitterTerm
    exact measurable_const.sub (hJ.comp (measurable_const.add (olderPalmExcess_measurable (k+1))))

end Caloric.Actual
