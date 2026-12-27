import Caloric.ActualReleaseJointDensity
import Caloric.ActualReleaseMass

/-! Literal adjacent and displaced exterior rays and the actual
bounded pocket contribution to each physical release endpoint.
All terms are jointly measurable genuine density representatives. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

def exteriorReleaseFlux (h r d:ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi 0,ENNReal.ofReal (releaseGaussian h (u+d))*ENNReal.ofReal (rayDensity u r)

def pocketReleaseRightFlux (a b x:ℝ) (h:ℝ≥0) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo a b,releasePDF x h z*pocketRightSafe a b (lineSpaceTime z) r

def pocketReleaseLeftFlux (a b x:ℝ) (h:ℝ≥0) (r:ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioo a b,releasePDF x h z*pocketLeftSafe a b (lineSpaceTime z) r

lemma releaseGaussian_nonneg (h z:ℝ) : 0≤releaseGaussian h z := by
  unfold releaseGaussian;positivity

lemma releaseGaussian_displace_mono {h u d:ℝ} (hh:0<h) (hu:0≤u) (hd:0≤d) :
    releaseGaussian h (u+d)≤releaseGaussian h u := by
  unfold releaseGaussian
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hu hd,sq_nonneg d]

lemma rayDensity_nonneg_at {u r:ℝ} (hu:0≤u) : 0≤rayDensity u r := by
  unfold rayDensity
  split_ifs <;> positivity

lemma exteriorRelease_integrable {h:ℝ≥0} (hh:0<h) {r:ℝ} (hr:0<r) :
    IntegrableOn (fun u=>releaseGaussian (h:ℝ) u*rayDensity u r) (Ioi 0) := by
  have h0 : Integrable (releaseGaussian (h:ℝ)) :=
    (integrable_gaussianPDFReal 0 (2*h)).congr (ae_of_all _ (fun u=>(releaseGaussian_actual_pdf hh u).symm))
  have hB := (h0.const_mul (1/(2*r))).integrableOn (s:=Ioi (0:ℝ))
  have hM : Measurable (fun u=>releaseGaussian (h:ℝ) u) := by unfold releaseGaussian;fun_prop
  have hR : Measurable (fun u:ℝ=>rayDensity u r) := by
    unfold rayDensity
    simp only [if_pos hr]
    fun_prop
  apply hB.mono' (hM.mul hR).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hG := releaseGaussian_nonneg (h:ℝ) u
  have hR := rayDensity_nonneg_at hu.le (r:=r)
  change ‖releaseGaussian (h:ℝ) u*rayDensity u r‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hG hR)]
  rw [mul_comm (1/(2*r))]
  exact mul_le_mul_of_nonneg_left (rayDensity_half_inverse hu.le hr) hG

theorem exteriorReleaseFlux_adjacent {h:ℝ≥0} (hh:0<h) {r:ℝ} (hr:0<r) :
    exteriorReleaseFlux (h:ℝ) r 0=ENNReal.ofReal (exteriorB (h:ℝ) r) := by
  unfold exteriorReleaseFlux
  simp only [add_zero]
  have hE : (∫⁻ u in Ioi 0,ENNReal.ofReal (releaseGaussian (h:ℝ) u)*ENNReal.ofReal (rayDensity u r))=
    ∫⁻ u in Ioi 0,ENNReal.ofReal (releaseGaussian (h:ℝ) u*rayDensity u r) := by
    apply lintegral_congr
    intro u
    rw [ENNReal.ofReal_mul (releaseGaussian_nonneg _ _)]
  rw [hE,←ofReal_integral_eq_lintegral_ofReal (exteriorRelease_integrable hh hr)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (releaseGaussian_nonneg _ _) (rayDensity_nonneg_at hu.le))]
  change ENNReal.ofReal (exteriorAttemptDensity (h:ℝ) r)=_
  exact congrArg ENNReal.ofReal (exteriorAttemptDensity_eq (show 0<(h:ℝ) from hh) hr)

theorem exteriorReleaseFlux_bound {h:ℝ≥0} (hh:0<h) {r d:ℝ} (hr:0<r) (hd:0≤d) :
    exteriorReleaseFlux (h:ℝ) r d≤ENNReal.ofReal (exteriorB (h:ℝ) r) := by
  rw [←exteriorReleaseFlux_adjacent hh hr]
  unfold exteriorReleaseFlux
  apply setLIntegral_mono' measurableSet_Ioi
  intro u hu
  rw [add_zero]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (releaseGaussian_displace_mono hh hu.le hd)) _

theorem pocketReleaseRightFlux_bound {a b x:ℝ} {h:ℝ≥0} (hh:0<h) (r:ℝ) :
    pocketReleaseRightFlux a b x h r≤pocketDensityEnvelope a b r := by
  unfold pocketReleaseRightFlux
  have hPDF : Measurable (releasePDF x h) := by
    unfold releasePDF releaseGaussian;fun_prop
  calc
    _≤∫⁻ z in Ioo a b,releasePDF x h z*pocketDensityEnvelope a b r :=
      lintegral_mono (fun z=>mul_le_mul_right (pocketRightSafe_bound _ _ _ _) _)
    _=(∫⁻ z in Ioo a b,releasePDF x h z)*pocketDensityEnvelope a b r :=
      lintegral_mul_const _ hPDF
    _≤1*pocketDensityEnvelope a b r := by
      apply mul_le_mul_left
      rw [show (∫⁻ z in Ioo a b,releasePDF x h z)=gaussianReal x (2*h) (Ioo a b) by
        simp_rw [releasePDF_gaussian hh,←gaussianReal_apply x (v:=2*h) (by positivity)]]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    _=_ := one_mul _

theorem pocketReleaseLeftFlux_bound {a b x:ℝ} {h:ℝ≥0} (hh:0<h) (r:ℝ) :
    pocketReleaseLeftFlux a b x h r≤pocketDensityEnvelope a b r := by
  unfold pocketReleaseLeftFlux
  have hPDF : Measurable (releasePDF x h) := by
    unfold releasePDF releaseGaussian;fun_prop
  calc
    _≤∫⁻ z in Ioo a b,releasePDF x h z*pocketDensityEnvelope a b r :=
      lintegral_mono (fun z=>mul_le_mul_right (pocketLeftSafe_bound _ _ _ _) _)
    _=(∫⁻ z in Ioo a b,releasePDF x h z)*pocketDensityEnvelope a b r :=
      lintegral_mul_const _ hPDF
    _≤1*pocketDensityEnvelope a b r := by
      apply mul_le_mul_left
      rw [show (∫⁻ z in Ioo a b,releasePDF x h z)=gaussianReal x (2*h) (Ioo a b) by
        simp_rw [releasePDF_gaussian hh,←gaussianReal_apply x (v:=2*h) (by positivity)]]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    _=_ := one_mul _

set_option maxHeartbeats 400000 in
/-- Both physical right-ray contributions after shifting the release
placement. For x=b this is adjacent; x=a is precisely displaced by
the width b-a. -/
theorem releaseRightFlux_split {a b:ℝ} (hab:a<b) (x:ℝ) (h:ℝ≥0) (r:ℝ) :
    releaseRightDensityLeb a b x h r=
      exteriorReleaseFlux (h:ℝ) r (b-x)+pocketReleaseRightFlux a b x h r := by
  let E (z:ℝ) := releasePDF x h z*ENNReal.ofReal (rayDensity (z-b) r)
  let G (z:ℝ) := (lineSpaceTime z,r)
  let K := (fun w:SpaceTime 1×ℝ=>pocketRightSafe a b w.1 w.2)∘G
  let F := releasePDF x h * K
  have hPDF : Measurable (releasePDF x h) := by unfold releasePDF releaseGaussian;fun_prop
  have hE : Measurable E := hPDF.mul
    (joint_rayDensity_measurable.comp ((measurable_id.sub_const b).prodMk measurable_const))
  have hG : Measurable G := lineSpaceTime_measurable.prodMk measurable_const
  have hK : Measurable K := (pocketRightSafe_measurable a b).comp hG
  have hF : Measurable F := hPDF.mul hK
  have he (z:ℝ) : releasePDF x h z*staticPairRightDensity a b (lineSpaceTime z) r=
      (Ioi b).indicator E z+(Ioo a b).indicator F z := by
    change releasePDF x h z*(if b<z then ENNReal.ofReal (rayDensity (z-b) r) else if a<z∧z<b then pocketRightSafe a b (lineSpaceTime z) r else 0)=_
    by_cases hR:b<z
    · have hN:z∉Ioo a b := fun h=>hR.not_ge h.2.le
      simp [hR,hN,E,F,K,G]
    · by_cases hI:z∈Ioo a b
      · simp [hR,hI,hI.1,hI.2,E,F,K,G]
      · have hI' : ¬(a<z∧z<b) := hI
        simp [hR,hI,hI',E,F,K,G]
  unfold releaseRightDensityLeb
  simp_rw [he]
  rw [lintegral_add_left (hE.indicator measurableSet_Ioi),
    lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioo]
  change (∫⁻ z in Ioi b,E z)+pocketReleaseRightFlux a b x h r=_
  congr 1
  have hP := measurePreserving_add_left (volume:Measure ℝ) b
  have hpre : (fun u:ℝ=>b+u) ⁻¹' Ioi b=Ioi 0 := by ext u;simp
  have hm : (∫⁻ z in Ioi b,E z)=∫⁻ u in Ioi 0,E (b+u) := by
    rw [←hpre,←lintegral_map hE hP.measurable] 
    rw [←Measure.restrict_map hP.measurable measurableSet_Ioi,hP.map_eq]
  rw [hm]
  unfold exteriorReleaseFlux
  apply lintegral_congr
  intro u
  unfold E releasePDF
  rw [add_sub_cancel_left,show b+u-x=u+(b-x) by ring]

lemma lineSpaceTime_neg (z:ℝ) :
    lineSpaceTime (-z)=(-(lineSpaceTime z).1,(lineSpaceTime z).2) := by
  apply Prod.ext
  · ext i
    rfl
  · rfl

lemma releasePDF_reflect (x:ℝ) (h:ℝ≥0) (z:ℝ) :
    releasePDF (-x) h (-z)=releasePDF x h z := by
  unfold releasePDF releaseGaussian
  rw [show (-z- -x)^2=(z-x)^2 by ring]

lemma pocketLeftSafe_reflect (a b z r:ℝ) :
    pocketLeftSafe a b (lineSpaceTime z) r=
      pocketRightSafe (-b) (-a) (lineSpaceTime (-z)) r := by
  rw [lineSpaceTime_neg]
  unfold pocketLeftSafe pocketRightSafe pocketLeftJointDensity pocketDensityEnvelope
  rw [show -a- -b=b-a by ring]

lemma staticPairDensity_reflect (a b z r:ℝ) :
    staticPairLeftDensity a b (lineSpaceTime z) r=
      staticPairRightDensity (-b) (-a) (lineSpaceTime (-z)) r := by
  change (if z<a then ENNReal.ofReal (rayDensity (a-z) r) else if a<z∧z<b then pocketLeftSafe a b (lineSpaceTime z) r else 0)=
    (if -a< -z then ENNReal.ofReal (rayDensity (-z- -a) r) else if -b< -z∧ -z< -a then pocketRightSafe (-b) (-a) (lineSpaceTime (-z)) r else 0)
  by_cases hz:z<a
  · have hz' : -a< -z := by linarith
    simp only [if_pos hz,if_pos hz',show -z- -a=a-z by ring]
  · have hz' : ¬ -a< -z := by intro h;apply hz;linarith
    simp only [if_neg hz,if_neg hz']
    by_cases h:a<z∧z<b
    · have h' : -b< -z∧ -z< -a := by constructor <;> linarith [h.1,h.2]
      simp only [if_pos h,if_pos h']
      exact pocketLeftSafe_reflect a b z r
    · have h' : ¬(-b< -z∧ -z< -a) := by intro hh;apply h;constructor <;> linarith [hh.1,hh.2]
      simp only [if_neg h,if_neg h']

lemma releaseLeftDensityLeb_reflect (a b x:ℝ) (h:ℝ≥0) (r:ℝ) :
    releaseLeftDensityLeb a b x h r=releaseRightDensityLeb (-b) (-a) (-x) h r := by
  unfold releaseLeftDensityLeb releaseRightDensityLeb
  have hM : Measurable (fun z:ℝ=>releasePDF (-x) h z*
      staticPairRightDensity (-b) (-a) (lineSpaceTime z) r) :=
    (releasePDF_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      ((staticPairRightDensity_measurable (-b) (-a)).comp
        (lineSpaceTime_measurable.prodMk measurable_const))
  have hP := Measure.measurePreserving_neg (volume:Measure ℝ)
  have hEq : (∫⁻z,releasePDF (-x) h z*staticPairRightDensity (-b) (-a) (lineSpaceTime z) r)=
      ∫⁻z,releasePDF (-x) h (-z)*staticPairRightDensity (-b) (-a) (lineSpaceTime (-z)) r := by
    rw [←lintegral_map hM hP.measurable,hP.map_eq]
  rw [hEq]
  apply lintegral_congr
  intro z
  rw [releasePDF_reflect,staticPairDensity_reflect]

lemma pocketReleaseLeftFlux_reflect (a b x:ℝ) (h:ℝ≥0) (r:ℝ) :
    pocketReleaseLeftFlux a b x h r=pocketReleaseRightFlux (-b) (-a) (-x) h r := by
  unfold pocketReleaseLeftFlux pocketReleaseRightFlux
  let G (z:ℝ) := (lineSpaceTime z,r)
  let K := (fun w:SpaceTime 1×ℝ=>pocketRightSafe (-b) (-a) w.1 w.2)∘G
  let F := releasePDF (-x) h * K
  have hG : Measurable G := lineSpaceTime_measurable.prodMk measurable_const
  have hK : Measurable K := (pocketRightSafe_measurable (-b) (-a)).comp hG
  have hM : Measurable F := (releasePDF_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hK
  have hP := Measure.measurePreserving_neg (volume:Measure ℝ)
  have he : (fun z:ℝ=>-z) ⁻¹' Ioo (-b) (-a)=Ioo a b := by
    ext z; simp [and_comm]
  have hEq : (∫⁻z in Ioo (-b) (-a),F z)=∫⁻z in Ioo a b,F (-z) := by
    rw [←he,←lintegral_map hM hP.measurable,←Measure.restrict_map hP.measurable measurableSet_Ioo,hP.map_eq]
  change (∫⁻ z in Ioo a b,releasePDF x h z*pocketLeftSafe a b (lineSpaceTime z) r)=∫⁻z in Ioo (-b) (-a),F z
  rw [hEq]
  apply lintegral_congr
  intro z
  unfold F K G
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [releasePDF_reflect,pocketLeftSafe_reflect]

theorem releaseLeftFlux_split {a b:ℝ} (hab:a<b) (x:ℝ) (h:ℝ≥0) (r:ℝ) :
    releaseLeftDensityLeb a b x h r=
      exteriorReleaseFlux (h:ℝ) r (x-a)+pocketReleaseLeftFlux a b x h r := by
  rw [releaseLeftDensityLeb_reflect,releaseRightFlux_split (neg_lt_neg hab),
    ←pocketReleaseLeftFlux_reflect,show -a- -x=x-a by ring]

theorem actual_release_total_density_bound {a b x:ℝ} (hab:a<b) (hx:x∈Icc a b)
    {h:ℝ≥0} (hh:0<h) {r:ℝ} (hr:0<r) :
    releaseLeftDensityLeb a b x h r+releaseRightDensityLeb a b x h r≤
      2*ENNReal.ofReal (exteriorB (h:ℝ) r)+2*pocketDensityEnvelope a b r := by
  rw [releaseLeftFlux_split hab,releaseRightFlux_split hab]
  have hL := exteriorReleaseFlux_bound hh hr (sub_nonneg.2 hx.1)
  have hR := exteriorReleaseFlux_bound hh hr (sub_nonneg.2 hx.2)
  have hc := add_le_add (add_le_add hL (pocketReleaseLeftFlux_bound hh r (a:=a) (b:=b) (x:=x)))
    (add_le_add hR (pocketReleaseRightFlux_bound hh r (a:=a) (b:=b) (x:=x)))
  exact hc.trans_eq (by ring)

end Caloric.Actual
