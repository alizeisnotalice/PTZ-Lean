import R210.RadialTestInput
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def radialDiskProfile(L:ℝ):ℝ→ℂ:=(Iic 1).indicator fun t=>↑(radialHat L t)
def radialDiskValue(L r:ℝ):ℝ:=bk*(∫t in (0:ℝ)..1,t*radialHat L t*bessel0 (t*r))
lemma radialDiskProfile_measurable {L:ℝ}(hL:1≤L):Measurable (radialDiskProfile L):=
  (Complex.continuous_ofReal.comp (radialHat_continuous L hL)).measurable.indicator measurableSet_Iic
lemma diskSymbol_compact:CompactFrequency diskSymbol:=⟨1,fun x hx=>by
  change (closedBall (0:Plane) 1).indicator (fun _=>(1:ℂ)) x=0
  rw [indicator_of_notMem hx]⟩

lemma actual_radial_disk_value (L:ℝ)(hL:1≤L)(x:Plane):
    pointwiseT diskSymbol ((radialInput_memLp L 2).toLp (radialInput L)) x=↑(radialDiskValue L ‖x‖):=by
  let f:=radialInput L
  let hf2:=radialInput_memLp L 2
  have hF:=R248.Actual.actualFourier_forward_ae (radialInput_integrable L) hf2
  have hEq: (fun ξ:Plane=>diskSymbol ξ*F (hf2.toLp f) ξ)=ᵐ[volume] fun ξ:Plane=>radialDiskProfile L ‖ξ‖:=by
    filter_upwards [hF] with ξ hx
    rw [←hx,radialInput_fourier L hL]
    by_cases h:‖ξ‖≤1
    · have hB:ξ∈closedBall (0:Plane) 1:=by simpa using h
      simp [diskSymbol,radialDiskProfile,hB,h]
    · have hB:ξ∉closedBall (0:Plane) 1:=by simpa using h
      simp [diskSymbol,radialDiskProfile,hB,h]
  have hI:Integrable (fun ξ:Plane=>radialDiskProfile L ‖ξ‖):=
    (compact_frequency_integrable diskSymbol diskSymbol_compact (hf2.toLp f)).congr hEq
  unfold pointwiseT
  have he:𝓕⁻ (fun ξ=>diskSymbol ξ*F (hf2.toLp f) ξ) x=𝓕⁻ (fun ξ:Plane=>radialDiskProfile L ‖ξ‖) x:=by
    rw [Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
    exact integral_congr_ae (hEq.mono fun ξ h=>congrArg (fun z:ℂ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • z) h)
  change 𝓕⁻ (fun ξ=>diskSymbol ξ*F (hf2.toLp f) ξ) x=_
  rw [he,radial_inverse_formula _ (radialDiskProfile_measurable hL) hI]
  have hD:EqOn (fun s:ℝ=>(s:ℂ)*radialDiskProfile L s*bessel0 (s*‖x‖))
      ((Iic 1).indicator fun s:ℝ=>(s:ℂ)*radialHat L s*bessel0 (s*‖x‖)) (Ioi 0):=by
    intro s hs
    by_cases H:s∈Iic (1:ℝ) <;> simp [radialDiskProfile,H]
  rw [setIntegral_congr_fun measurableSet_Ioi hD,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,show Iic (1:ℝ)∩Ioi 0=Ioc 0 1 by ext y;simp [and_comm],
    ←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
  unfold radialDiskValue
  push_cast
  congr 1
  have HH:(fun s:ℝ=>(s:ℂ)*radialHat L s*bessel0 (s*‖x‖))=
      fun s=>((s*radialHat L s*bessel0 (s*‖x‖):ℝ):ℂ):=by funext s;push_cast;rfl
  rw [HH,intervalIntegral.integral_ofReal]

lemma radialDiskValue_fubini {L:ℝ}(hL:1≤L)(r:ℝ):
    radialDiskValue L r=∫s in Real.sqrt L..L,s*bessel1 s*
      (bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)):=by
  have ha:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans hL),by nlinarith⟩
  let g:ℝ×ℝ→ℝ:=fun p=> bk^2*p.1*bessel1 p.1*bessel0 (p.1*p.2)*p.2*bessel0 (p.2*r)
  have hg:Continuous g:=by
    unfold g
    have H1:Continuous (fun p:ℝ×ℝ=>bessel1 p.1):=bessel1_continuous.comp continuous_fst
    have H2:Continuous (fun p:ℝ×ℝ=>bessel0 (p.1*p.2)):=bessel0_continuous.comp (continuous_fst.mul continuous_snd)
    have H3:Continuous (fun p:ℝ×ℝ=>bessel0 (p.2*r)):=bessel0_continuous.comp (continuous_snd.mul continuous_const)
    fun_prop
  have hInt:IntegrableOn g (Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1) ((volume:Measure ℝ).prod volume):=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hs1:(∫s in Real.sqrt L..L,∫t in (0:ℝ)..1,g (s,t))=
      ∫p in Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1,g p ∂((volume:Measure ℝ).prod volume):=by
    rw [intervalIntegral.integral_of_le ha]
    simp_rw [intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    exact (setIntegral_prod g hInt).symm
  have hs2:(∫t in (0:ℝ)..1,∫s in Real.sqrt L..L,g (s,t))=
      ∫p in Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1,g p ∂((volume:Measure ℝ).prod volume):=by
    rw [intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    simp_rw [intervalIntegral.integral_of_le ha]
    rw [←setIntegral_prod_swap]
    have hI:IntegrableOn (fun p:ℝ×ℝ=>g p.swap) (Ioc (0:ℝ) 1 ×ˢ Ioc (Real.sqrt L) L) ((volume:Measure ℝ).prod volume):=by
      simp only [IntegrableOn,←Measure.prod_restrict] at hInt ⊢
      exact hInt.swap
    exact (setIntegral_prod _ hI).symm
  have he1:(∫s in Real.sqrt L..L,∫t in (0:ℝ)..1,g (s,t))=
      ∫s in Real.sqrt L..L,s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)):=by
    apply intervalIntegral.integral_congr
    intro s _
    have he:(fun t:ℝ=>g (s,t))=fun t=> (s*bessel1 s*bk^2)*(bessel0 (r*t)*bessel0 (s*t)*t):=by
      funext t
      unfold g
      simp only [show t*r=r*t by ring]
      ring
    change (∫t in (0:ℝ)..1,g (s,t))=s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t))
    rw [he,intervalIntegral.integral_const_mul]
    ring
  have he2:(∫t in (0:ℝ)..1,∫s in Real.sqrt L..L,g (s,t))=radialDiskValue L r:=by
    unfold radialDiskValue radialHat
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have he:(fun s:ℝ=>g (s,t))=fun s=> (bk^2*t*bessel0 (t*r))*(s*bessel1 s*bessel0 (s*t)):=by
      funext s;unfold g;ring
    change (∫s in Real.sqrt L..L,g (s,t))=bk*(t*(bk*(∫s in Real.sqrt L..L,s*bessel1 s*bessel0 (s*t)))*bessel0 (t*r))
    rw [he,intervalIntegral.integral_const_mul]
    ring
  rw [←he1,←he2,hs1,hs2]

def radialMainIntegral (L r:ℝ):ℝ:=∫s in Real.sqrt L..L,s^2*bessel1 s^2/(s^2-r^2)
def radialErrorIntegral (L r:ℝ):ℝ:=∫s in Real.sqrt L..L,s*bessel0 s*bessel1 s/(s^2-r^2)

lemma radial_den_pos {L r s:ℝ}(hr:0<r)(hrs:r<Real.sqrt L)(hs:Real.sqrt L≤s):0<s^2-r^2:=by nlinarith [mul_pos (show 0<s-r by linarith) (show 0<s+r by linarith)]

lemma radial_main_error_integrable {L r:ℝ}(hL:1≤L)(hr:0<r)(hrs:r<Real.sqrt L):
    IntervalIntegrable (fun s=>s^2*bessel1 s^2/(s^2-r^2)) volume (Real.sqrt L) L ∧
    IntervalIntegrable (fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) volume (Real.sqrt L) L:=by
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL,by nlinarith⟩
  have hD:∀s∈Icc (Real.sqrt L) L,s^2-r^2≠0:=fun s hs=>(radial_den_pos hr hrs hs.1).ne'
  constructor <;> (apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hSL];refine ContinuousOn.div ?_ (by fun_prop) hD)
  · exact ((continuous_id.pow 2).mul (bessel1_continuous.pow 2)).continuousOn
  · exact ((continuous_id.mul bessel0_continuous).mul bessel1_continuous).continuousOn

theorem radial_disk_two_terms {L r:ℝ}(hL:1≤L)(hr:0<r)(hrs:r<Real.sqrt L):
    radialDiskValue L r=bk*bessel0 r*radialMainIntegral L r-bk*r*bessel1 r*radialErrorIntegral L r:=by
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL,by nlinarith⟩
  obtain ⟨hI,hJ⟩:=radial_main_error_integrable hL hr hrs
  rw [radialDiskValue_fubini hL]
  unfold radialMainIntegral radialErrorIntegral
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (hI.const_mul _) (hJ.const_mul _)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hSL] at hs
  have hs0:0<s:=hr.trans (hrs.trans_le hs.1)
  have hLr:r<s:=hrs.trans_le hs.1
  change s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t))=bk*bessel0 r*(s^2*bessel1 s^2/(s^2-r^2))-bk*r*bessel1 r*(s*bessel0 s*bessel1 s/(s^2-r^2))
  rw [radial_disk_Wronskian hr hs0 hLr]
  field_simp [(radial_den_pos hr hrs hs.1).ne']
  ring
end
end R210.Actual
