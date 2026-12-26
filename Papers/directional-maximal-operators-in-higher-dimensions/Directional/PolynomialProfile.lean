import Directional.DyadicProbability
namespace Directional
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

def unitRadius:PosRadius:=⟨1,by norm_num⟩
def polynomialProfile (s:ℝ):ℝ≥0∞:=ENNReal.ofReal ((1+|s|)^2)⁻¹
lemma polynomialProfile_measurable:Measurable polynomialProfile:=by
  unfold polynomialProfile
  fun_prop

def dyadicDensity (k:ℕ)(s:ℝ):ℝ≥0∞:=
  (Icc (-(2:ℝ)^k) ((2:ℝ)^k)).indicator
    (fun _=> dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹) s
lemma dyadicDensity_measurable (k:ℕ):Measurable (dyadicDensity k):=
  measurable_const.indicator measurableSet_Icc

lemma dyadicDensity_coeff (k:ℕ):
    dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹=
      ENNReal.ofReal (1/(4*((2:ℝ)^k)^2)):=by
  have he:dyadicProbWeight k=ENNReal.ofReal (((2:ℝ)⁻¹)^(k+1)):=by
    unfold dyadicProbWeight
    rw [ENNReal.ofReal_pow (by norm_num:0 ≤ (2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0 < (2:ℝ)),ENNReal.ofReal_ofNat]
  rw [he,←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*(2:ℝ)^k),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [inv_pow,pow_succ]
  field_simp
   <;>  ring

/-- Every physical point is charged to one actual dyadic interval.
The precise factor 16 comes from the normalized interval probability
and the geometric weights, not from a dimension-dependent overlap. -/
lemma polynomialProfile_le_density (s:ℝ):polynomialProfile s ≤ 16*(∑'k,dyadicDensity k s):=by
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt |s| (by norm_num:1 < (2:ℝ))
  have hex:∃k:ℕ,|s| ≤ (2:ℝ)^k:=⟨N,hN.le⟩
  let k:=Nat.find hex
  have hk:|s| ≤ (2:ℝ)^k:=Nat.find_spec hex
  have h2:(2:ℝ)^k ≤ 2*(1+|s|):=by
    cases h:k with
    |zero =>  rw [pow_zero];linarith [abs_nonneg s]
    |succ j => 
      have hlt:j < k:=by rw [h];omega
      have hprev:¬ |s| ≤ (2:ℝ)^j:=Nat.find_min hex hlt
      rw [pow_succ]
      linarith [lt_of_not_ge hprev,abs_nonneg s]
  have hmem:s∈Icc (-(2:ℝ)^k) ((2:ℝ)^k):=abs_le.mp hk
  refine le_trans ?_ (mul_le_mul_left' (ENNReal.le_tsum (f:=fun j=> dyadicDensity j s) k) _)
  rw [dyadicDensity,indicator_of_mem hmem,dyadicDensity_coeff,polynomialProfile,
    ←ENNReal.ofReal_ofNat,
    ←ENNReal.ofReal_mul (by norm_num:0 ≤ (16:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have hP:0 < (2:ℝ)^k:=by positivity
  have hS:0 < 1+|s|:=by linarith [abs_nonneg s]
  have hSq:((2:ℝ)^k)^2 ≤ (2*(1+|s|))^2:=pow_le_pow_left₀ hP.le h2 _
  change ((1+|s|)^2)⁻¹ ≤ 16*(1/(4*((2:ℝ)^k)^2))
  rw [←one_div,mul_one_div,div_le_div_iff₀ (by positivity:0 < (1+|s|)^2) (by positivity:0 < 4*((2:ℝ)^k)^2)]
  nlinarith [hSq]

lemma dyadicDensity_integral (k:ℕ){h:ℝ → ℝ≥0∞}(hm:Measurable h):
    (∫⁻s,dyadicDensity k s*h s)=dyadicProbWeight k*(∫⁻s,h s ∂boxProbability (dyadicExpand unitRadius k)):=by
  unfold dyadicDensity
  let A:=Icc (-(2:ℝ)^k) ((2:ℝ)^k)
  let c:=dyadicProbWeight k*(ENNReal.ofReal (2*(2:ℝ)^k))⁻¹
  have he:∀s:ℝ,A.indicator (fun _=> c) s*h s=A.indicator (fun s=> c*h s) s:=by
    intro s
    by_cases hs:s∈A  <;>  simp [hs]
  change (∫⁻s,A.indicator (fun _=> c) s*h s)=_
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Icc,lintegral_const_mul _ hm]
  unfold boxProbability dyadicExpand unitRadius c
  simp only [mul_one,lintegral_smul_measure,smul_eq_mul]
  ring

theorem polynomialProfile_lintegral {h:ℝ → ℝ≥0∞}(hm:Measurable h):
    (∫⁻s,polynomialProfile s*h s) ≤ 16*(∫⁻s,h s ∂dyadicProbability unitRadius):=by
  refine (lintegral_mono (fun s=> mul_le_mul_right' (polynomialProfile_le_density s) _)).trans ?_
  have he:∀s:ℝ,16*(∑'k,dyadicDensity k s)*h s=16*(∑'k,dyadicDensity k s*h s):=by
    intro s;rw [mul_assoc,ENNReal.tsum_mul_right]
  simp_rw [he]
  rw [lintegral_const_mul _ (Measurable.ennreal_tsum (fun k=> (dyadicDensity_measurable k).mul hm)),
    lintegral_tsum (fun k=> ((dyadicDensity_measurable k).mul hm).aemeasurable)]
  simp_rw [dyadicDensity_integral _ hm]
  unfold dyadicProbability
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  exact le_rfl

lemma boxProbability_scale (r:PosRadius)(k:ℕ):
    Measure.map (fun s:ℝ=> r.val*s) (boxProbability (dyadicExpand unitRadius k))=
      boxProbability (dyadicExpand r k):=by
  unfold boxProbability
  rw [Measure.map_smul]
  have hp:0 < r.val:=r.property
  let a:ℝ:=(2:ℝ)^k
  have ha:0 < a:=by unfold a;positivity
  have he:(volume:Measure ℝ).map (fun s=> r.val*s)=ENNReal.ofReal r.val⁻¹•volume:=by
    rw [Real.map_volume_mul_left hp.ne',abs_of_pos (inv_pos.mpr hp)]
  have hpre:(fun s:ℝ=> r.val*s) ⁻¹' Icc (-a*r.val) (a*r.val)=Icc (-a) a:=by
    ext s
    change (-a*r.val ≤ r.val*s ∧ r.val*s ≤ a*r.val)↔(-a ≤ s ∧ s ≤ a)
    simp_rw [mul_comm r.val s,mul_le_mul_right hp]
  have hmap:Measure.map (fun s:ℝ=> r.val*s) (volume.restrict (Icc (-a) a))=
      ENNReal.ofReal r.val⁻¹ • (volume.restrict (Icc (-a*r.val) (a*r.val))):=by
    rw [←hpre,←Measure.restrict_map (show Measurable (fun s:ℝ=>r.val*s) from measurable_const.mul measurable_id) measurableSet_Icc,he,
      Measure.restrict_smul]
  change (ENNReal.ofReal (2*(a*1)))⁻¹ • Measure.map (fun s:ℝ=> r.val*s) (volume.restrict (Icc (-(a*1)) (a*1)))=_
  rw [mul_one,hmap,smul_smul]
  have hmul:(ENNReal.ofReal (2*a))⁻¹*ENNReal.ofReal r.val⁻¹=(ENNReal.ofReal (2*(a*r.val)))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*a),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_inv_of_pos (by positivity:0 < 2*(a*r.val))]
    congr 1
    rw [mul_inv]
    ring
  rw [hmul]
  simp [dyadicExpand,a,neg_mul]
theorem dyadicProbability_scale (r:PosRadius):
    Measure.map (fun s:ℝ=> r.val*s) (dyadicProbability unitRadius)=dyadicProbability r:=by
  ext s hs
  unfold dyadicProbability
  have hm:Measurable (fun s:ℝ=> r.val*s):=measurable_const.mul measurable_id
  rw [Measure.map_apply hm hs,Measure.sum_apply _ (hs.preimage hm),Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1
  rw [←Measure.map_apply hm hs,boxProbability_scale r k]

end
end Directional
