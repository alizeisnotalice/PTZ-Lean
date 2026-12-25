import R210.RadialFourier
import R210.RadialBesselLogBounds
import R210.ActualLpTools
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma bessel1_abs_le_one (s:ℝ):|bessel1 s|≤1:=by
  unfold bessel1
  rw [abs_div,abs_of_pos bk_pos]
  apply (div_le_iff₀ bk_pos).mpr
  rw [one_mul]
  have H:=intervalIntegral.norm_integral_le_integral_norm (f:=fun θ=>Real.cos θ*Real.sin (bk*s*Real.cos θ)) (μ:=volume)
    (by linarith [Real.pi_pos]:-Real.pi≤Real.pi)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  have HH:=intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]:-Real.pi≤Real.pi)
    (by apply Continuous.intervalIntegrable;fun_prop:IntervalIntegrable (fun θ=>‖Real.cos θ*Real.sin (bk*s*Real.cos θ)‖) volume (-Real.pi) Real.pi)
    (continuous_const.intervalIntegrable _ _) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine HH.trans_eq ?_
  simp [intervalIntegral.integral_const,bk]
  ring

def radialProfile (L:ℝ):ℝ→ℂ:=(Ioc (Real.sqrt L) L).indicator fun s=>↑(bessel1 s)
def radialInput (L:ℝ)(x:Plane):ℂ:=radialProfile L ‖x‖
def radialHat (L t:ℝ):ℝ:=bk*(∫s in Real.sqrt L..L,s*bessel1 s*bessel0 (s*t))

lemma radialProfile_measurable(L:ℝ):Measurable (radialProfile L):=
  (Complex.continuous_ofReal.comp bessel1_continuous).measurable.indicator measurableSet_Ioc
lemma radialInput_measurable(L:ℝ):Measurable (radialInput L):=(radialProfile_measurable L).comp continuous_norm.measurable
lemma radialInput_memLp (L:ℝ)(p:ℝ≥0∞):MemLp (radialInput L) p volume:=by
  let S:Set Plane:={x|Real.sqrt L<‖x‖∧‖x‖≤L}
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hSub:S⊆closedBall (0:Plane) L:=fun x hx=>by simpa using hx.2
  haveI:IsFiniteMeasure (volume.restrict S):=⟨by rw [Measure.restrict_apply_univ];exact (measure_mono hSub).trans_lt measure_closedBall_lt_top⟩
  let g:=fun x:Plane=>(bessel1 ‖x‖:ℂ)
  have hG:Measurable g:=(Complex.continuous_ofReal.comp (bessel1_continuous.comp continuous_norm)).measurable
  have hG1:∀x:Plane,‖g x‖≤1:=fun x=>by simpa [g,Complex.norm_real,Real.norm_eq_abs] using bessel1_abs_le_one ‖x‖
  have HM:MemLp g p (volume.restrict S):=MemLp.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall hG1)
  have he:radialInput L=S.indicator g:=by
    funext x
    by_cases h:x∈S
    · simp [radialInput,radialProfile,S,g,h,show ‖x‖∈Ioc (Real.sqrt L) L from h]
    · rw [indicator_of_notMem h]
      change radialProfile L ‖x‖=0
      unfold radialProfile
      rw [indicator_of_notMem (show ‖x‖∉Ioc (Real.sqrt L) L from h)]
  rw [he,memLp_indicator_iff_restrict hS]
  exact HM
lemma radialInput_integrable (L:ℝ):Integrable (radialInput L) volume:=memLp_one_iff_integrable.mp (radialInput_memLp L 1)
lemma radialInput_fourier (L:ℝ)(hL:1≤L)(x:Plane):
    𝓕 (radialInput L) x=↑(radialHat L ‖x‖):=by
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hs:0<Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  rw [show radialInput L=fun x:Plane=>radialProfile L ‖x‖ from rfl,
    radial_forward_formula (radialProfile L) (radialProfile_measurable L) (radialInput_integrable L) x]
  have hI:EqOn (fun s:ℝ=>(s:ℂ)*radialProfile L s*bessel0 (s*‖x‖))
      ((Ioc (Real.sqrt L) L).indicator fun s:ℝ=>(s:ℂ)*bessel1 s*bessel0 (s*‖x‖)) (Ioi 0):=by
    intro s hs
    by_cases h:s∈Ioc (Real.sqrt L) L <;> simp [radialProfile,h]
  rw [setIntegral_congr_fun measurableSet_Ioi hI,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (Real.sqrt L) L⊆Ioi 0 from fun s h=>hs.trans h.1),←intervalIntegral.integral_of_le hSL]
  unfold radialHat
  push_cast
  congr 1
  have he:(fun s:ℝ=>(s:ℂ)*bessel1 s*bessel0 (s*‖x‖))=fun s=>((s*bessel1 s*bessel0 (s*‖x‖):ℝ):ℂ):=by funext s;push_cast;rfl
  rw [he,intervalIntegral.integral_ofReal]

lemma radialHat_even (L t:ℝ):radialHat L (-t)=radialHat L t:=by simp [radialHat,mul_neg,bessel0_even]

def radialAxis(t:ℝ):Plane:=!₂[t,0]
lemma radialAxis_norm(t:ℝ):‖radialAxis t‖=|t|:=by
  have H:‖radialAxis t‖^2=t^2:=by rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [radialAxis,Real.norm_eq_abs,sq_abs]
  have he:‖radialAxis t‖^2=|t|^2:=H.trans (sq_abs t).symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h=>by linarith [norm_nonneg (radialAxis t),abs_nonneg t])
lemma radialAxis_cont:Continuous radialAxis:=by
  have he:radialAxis=fun t=>polarPlane t 0:=by
    funext t
    apply PiLp.ext;intro i;fin_cases i
    · simp [radialAxis,polarPlane_coord0]
    · simp [radialAxis,polarPlane_coord1]
  rw [he]
  have H:Continuous (fun t:ℝ=>(t,(0:ℝ))):=continuous_id.prodMk continuous_const
  change Continuous ((fun p:ℝ×ℝ=>polarPlane p.1 p.2) ∘ (fun t:ℝ=>(t,(0:ℝ))))
  exact Continuous.comp polarPlane_cont H
lemma radialHat_continuous (L:ℝ)(hL:1≤L):Continuous (radialHat L):=by
  have hF:Continuous (𝓕 (radialInput L)):=VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner (radialInput_integrable L)
  have he:radialHat L=fun t=>(𝓕 (radialInput L) (radialAxis t)).re:=by
    funext t
    rw [radialInput_fourier L hL,Complex.ofReal_re,radialAxis_norm]
    rcases le_or_gt 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht,radialHat_even]
  rw [he]
  exact Complex.continuous_re.comp (hF.comp radialAxis_cont)

lemma radial_input_moment (L:ℝ)(hL:1≤L)(k:ℕ)(hk:0<k):
    (∫x:Plane,‖radialInput L x‖^k)=bk*(∫s in Real.sqrt L..L,s* |bessel1 s|^k):=by
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hs:0<Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hSL:Real.sqrt L≤L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  change (∫x:Plane,‖radialProfile L ‖x‖‖^k)=_
  rw [radial_integral (fun s=>‖radialProfile L s‖^k)]
  congr 1
  have hEq:EqOn (fun s:ℝ=>s*‖radialProfile L s‖^k)
      ((Ioc (Real.sqrt L) L).indicator fun s=>s* |bessel1 s|^k) (Ioi 0):=by
    intro s hs'
    by_cases h:s∈Ioc (Real.sqrt L) L <;> simp [radialProfile,h,Complex.norm_real,Real.norm_eq_abs,hk.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (Real.sqrt L) L⊆Ioi 0 from fun s h=>hs.trans h.1),←intervalIntegral.integral_of_le hSL]

end
end R210.Actual
