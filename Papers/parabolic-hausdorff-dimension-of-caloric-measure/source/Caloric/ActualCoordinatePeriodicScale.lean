import Caloric.ActualPeriodicCoordinateGauge
import Caloric.ActualRenewalTailScale

/-! Actual source copies (x_i−a)/ℓ, t/ℓ² for arbitrary positive
ℓ in arbitrary dimension, exact probability and gauge-null
transfer with two physical clocks. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

theorem actualParabolicDenormalize_dist {n:ℕ}{d:ℝ≥0}(hd:0<d)(x y:SpaceTime n):
    dist (actualParabolicDenormalize d x) (actualParabolicDenormalize d y)=√(d:ℝ)*dist x y:=by
  rw [parabolic_dist,parabolic_dist]
  unfold actualParabolicDenormalize
  simp only [timeValue_make,Prod.fst,Prod.snd,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),←mul_sub,abs_mul,abs_of_nonneg (show 0≤(d:ℝ) from d.2),
    sqrt_mul (show 0≤(d:ℝ) from d.2)]
  exact (mul_max_of_nonneg _ _ (sqrt_nonneg _)).symm

def actualParabolicDilation {n:ℕ}{d:ℝ≥0}(hd:0<d):SpaceTime n→ᵈSpaceTime n where
  toFun:=actualParabolicDenormalize d
  edist_eq':=by
    let r:ℝ≥0:=Real.toNNReal √(d:ℝ)
    have hr:0<r:=Real.toNNReal_pos.mpr (sqrt_pos.2 hd)
    refine ⟨r,hr.ne',?_⟩
    intro x y
    rw [edist_dist,edist_dist,actualParabolicDenormalize_dist hd,ENNReal.ofReal_mul (sqrt_nonneg _)]
    rfl

theorem actualParabolicDilation_surjective {n:ℕ}{d:ℝ≥0}(hd:0<d):
    Surjective (actualParabolicDilation (n:=n) hd):=
  fun y=>⟨actualParabolicNormalize d y,actualParabolicDenormalize_normalize hd y⟩

theorem actualParabolicDilation_map_gauge_ac {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {s A:ℝ}(hs:0≤s)(hA:0≤A)(ν:Measure (SpaceTime n))(hν:ν≪sourceGaugeHausdorff s A):
    Measure.map (actualParabolicDenormalize d) ν≪sourceGaugeHausdorff s A:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  rw [Measure.map_apply (actualParabolicDenormalize_continuous d).measurable hE]
  apply hν
  have hD:∀x:SpaceTime n,actualParabolicDenormalize d (actualParabolicNormalize d x)=x:=
    actualParabolicDenormalize_normalize hd
  have hN:∀x:SpaceTime n,actualParabolicNormalize d (actualParabolicDenormalize d x)=x:=
    actualParabolicNormalize_denormalize hd
  let e:=actualParabolicDilation (n:=n) (d:=d⁻¹) (inv_pos.mpr hd)
  have he:∀x:SpaceTime n,e x=actualParabolicNormalize d x:=by
    intro x
    apply Prod.ext
    · change √((d⁻¹:ℝ≥0):ℝ)•x.1=(√(d:ℝ))⁻¹•x.1
      rw [NNReal.coe_inv,Real.sqrt_inv]
    · change timeMake (((d⁻¹:ℝ≥0):ℝ)*timeValue x.2)=timeMake (timeValue x.2/(d:ℝ))
      rw [NNReal.coe_inv,div_eq_mul_inv,mul_comm]
  have hSet:e '' E=actualParabolicDenormalize d ⁻¹' E:=by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change actualParabolicDenormalize d (e y)∈E
      rwa [he,hD]
    · intro hx
      refine ⟨actualParabolicDenormalize d x,hx,?_⟩
      rw [he,hN]
  rw [←hSet]
  exact actualSourceGauge_dilation_image_null hs hA e (actualParabolicDilation_surjective (inv_pos.mpr hd)) h0

theorem actualForwardScaled_caloric {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    caloricMeasure (wienerMeasure n) .forward (actualParabolicNormalize d ⁻¹' Ω) z=
      Measure.map (actualParabolicDenormalize d)
        (caloricMeasure (wienerMeasure n) .forward Ω (actualParabolicNormalize d z)):=by
  let U:=actualParabolicNormalize d ⁻¹' Ω
  have hU:IsOpen U:=hΩ.preimage (actualParabolicNormalize_continuous d)
  have hEq:actualParabolicNormalizedDomain d U=Ω:=by
    ext x
    change actualParabolicNormalize d (actualParabolicDenormalize d x)∈Ω↔_
    rw [actualParabolicNormalize_denormalize hd]
  have h:=actualPhysicalHitKernel_parabolic_scale hd hU z
  rw [actualPhysicalHitKernel_caloric,actualPhysicalHitKernel_caloric,hEq] at h
  rw [←h,Measure.map_map (actualParabolicDenormalize_continuous d).measurable (actualParabolicNormalize_continuous d).measurable]
  have hech:actualParabolicDenormalize (n:=n) d∘actualParabolicNormalize d=id:=
    funext (actualParabolicDenormalize_normalize hd)
  rw [hech,Measure.map_id]

theorem actualForwardScaled_hitBy {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n)(R:ℝ≥0):
    wienerMeasure n {p|exitTime .forward (actualParabolicNormalize d ⁻¹' Ω) z p≤(d*R:ℝ≥0)}=
      wienerMeasure n {p|exitTime .forward Ω (actualParabolicNormalize d z) p≤R}:=by
  let U:=actualParabolicNormalize d ⁻¹' Ω
  have hU:IsOpen U:=hΩ.preimage (actualParabolicNormalize_continuous d)
  have hEq:actualParabolicNormalizedDomain d U=Ω:=by
    ext x
    change actualParabolicNormalize d (actualParabolicDenormalize d x)∈Ω↔_
    rw [actualParabolicNormalize_denormalize hd]
  let E:={p|exitTime .forward Ω (actualParabolicNormalize d z) p≤(R:ℝ≥0∞)}
  have hE:MeasurableSet E:=measurableSet_le (exitTime_measurable hΩ _) measurable_const
  have he:{p|exitTime .forward U z p≤(d*R:ℝ≥0)}=spatialPathScale d ⁻¹' E:=by
    ext p
    change exitTime .forward U z p≤(d*R:ℝ≥0)↔_
    rw [actualParabolicExit_sublevel hd hU,hEq]
    rfl
  rw [he,←Measure.map_apply (spatialPathScale_measurable d) hE,actual_wiener_scale (wienerLaw_actual n) hd.ne']

end Caloric.Actual

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1600000

def actualPeriodicAxisShift {n:ℕ}(i:Fin (n+1))(a:ℝ):Spatial (n+1):=
  WithLp.toLp 2 (fun j=>if j=i then a else 0)

def actualSourceScaledPeriodic {n:ℕ}(i:Fin (n+1))(d:ℝ≥0)(a:ℝ)(D:Set (SpaceTime 1)):
    Set (SpaceTime (n+1)):=
  actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 ⁻¹'
    (actualParabolicNormalize d ⁻¹' (actualCoordinateProject i ⁻¹' actualPeriodicObstacle D))

/-- Literal original coordinate expression; d=ℓ² is the
true Wiener clock scale, not an independent displacement parameter. -/
theorem actualSourceScaledPeriodic_membership {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}
    (hd:0<d)(a:ℝ)(D:Set (SpaceTime 1))(z:SpaceTime (n+1)):
    z∈actualSourceScaledPeriodic i d a D↔
      (renewalScalarPoint ((z.1 i-a)/√(d:ℝ)),timeMake (timeValue z.2/(d:ℝ)))∈actualPeriodicObstacle D:=by
  unfold actualSourceScaledPeriodic
  simp only [mem_preimage]
  have hEq:actualCoordinateProject i (actualParabolicNormalize d (actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 z))=
      (renewalScalarPoint ((z.1 i-a)/√(d:ℝ)),timeMake (timeValue z.2/(d:ℝ))):=by
    apply Prod.ext
    · apply congrArg renewalScalarPoint
      change (√(d:ℝ))⁻¹*(z.1 i+ -((actualPeriodicAxisShift i a) i))=_
      rw [show (actualPeriodicAxisShift i a) i=a by simp [actualPeriodicAxisShift]]
      ring
    · change timeMake ((timeValue z.2+0)/(d:ℝ))=_
      rw [add_zero]
  rw [hEq]

theorem actualSourceScaledPeriodic_closed {n:ℕ}(i:Fin (n+1))(d:ℝ≥0)(a:ℝ)
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    IsClosed (actualSourceScaledPeriodic i d a D):=
  (((actualPeriodicObstacle_closed hD hX hT).preimage (actualCoordinateProject_continuous i)).preimage
    (actualParabolicNormalize_continuous d)).preimage (actualBlockTranslate_continuous _ _)

theorem actualSourceScaledPeriodic_symmetry {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)(D:Set (SpaceTime 1)):
    timeReflect '' actualSourceScaledPeriodic i d a D=actualSourceScaledPeriodic i d a D:=by
  have hInv:∀y:SpaceTime 1,timeReflect y∈actualPeriodicObstacle D↔y∈actualPeriodicObstacle D:=by
    intro y
    constructor
    · intro hy
      have h:timeReflect y∈actualPeriodicObstacle D:=hy
      have h2:timeReflect (timeReflect y)∈timeReflect '' actualPeriodicObstacle D:=mem_image_of_mem _ h
      rwa [actualPeriodicObstacle_timeReflect,timeReflect_involutive] at h2
    · intro hy
      have h:timeReflect y∈timeReflect '' actualPeriodicObstacle D:=mem_image_of_mem _ hy
      rwa [actualPeriodicObstacle_timeReflect] at h
  have hRefl:∀z:SpaceTime (n+1),timeReflect z∈actualSourceScaledPeriodic i d a D↔z∈actualSourceScaledPeriodic i d a D:=by
    intro z
    rw [actualSourceScaledPeriodic_membership i hd,actualSourceScaledPeriodic_membership i hd]
    change (renewalScalarPoint ((z.1 i-a)/√(d:ℝ)),timeMake (-timeValue z.2/(d:ℝ)))∈_↔_
    rw [neg_div]
    exact hInv (renewalScalarPoint ((z.1 i-a)/√(d:ℝ)),timeMake (timeValue z.2/(d:ℝ)))
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hRefl y).2 hy
  · intro hz
    exact ⟨timeReflect z,(hRefl z).2 hz,timeReflect_involutive z⟩

theorem actualSourceScaledPeriodic_forward_gauge {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (ν:Clock→Measure (SpaceTime 1))(σ:Clock→ℕ→Measure (SpaceTime 1))
    (hν:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪ν c)
    (hExh:∀c:Clock,ν c≪Measure.sum (σ c)){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hσ:∀c:Clock,∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ →
      σ c N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r))
    {z:SpaceTime (n+1)}(hz:z∉actualSourceScaledPeriodic i d a D):
    caloricMeasure (wienerMeasure (n+1)) .forward (actualSourceScaledPeriodic i d a D)ᶜ z≪sourceGaugeHausdorff (s+n) A:=by
  let P:=actualCoordinateProject i
  let U:=P⁻¹' (actualPeriodicObstacle D)ᶜ
  let T:=actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0
  let R:=actualBlockTranslate (actualPeriodicAxisShift i a) 0
  let N:=actualParabolicNormalize (n:=n+1) d
  have hU:IsOpen U:=(actualPeriodicObstacle_closed hD hX hT).isOpen_compl.preimage (actualCoordinateProject_continuous i)
  have hU':IsOpen (N⁻¹' U):=hU.preimage (actualParabolicNormalize_continuous d)
  have hY:P (N (T z))∉actualPeriodicObstacle D:=hz
  have hAC:=actualPeriodicCoordinate_caloric_gauge i hD hX hT ν σ hν hExh hs hA hσ .forward hY
  have hScale:=actualForwardScaled_caloric hd hU (T z)
  have hScaled:caloricMeasure (wienerMeasure (n+1)) .forward (N⁻¹' U) (T z)≪sourceGaugeHausdorff (s+n) A:=by
    rw [hScale]
    exact actualParabolicDilation_map_gauge_ac hd (by positivity) hA _ hAC
  have hL:=actualBlockTranslate_caloric (-(actualPeriodicAxisShift i a)) 0 .forward (wienerMeasure (n+1)) hU' z
  change Measure.map T (caloricMeasure (wienerMeasure (n+1)) .forward (T⁻¹' (N⁻¹' U)) z)=_ at hL
  have hMap:caloricMeasure (wienerMeasure (n+1)) .forward (T⁻¹' (N⁻¹' U)) z=
      Measure.map R (caloricMeasure (wienerMeasure (n+1)) .forward (N⁻¹' U) (T z)):=by
    rw [←hL,Measure.map_map (actualBlockTranslate_continuous _ _).measurable (actualBlockTranslate_continuous _ _).measurable]
    have hRT:R∘T=id:=by
      funext y
      change actualBlockTranslate (actualPeriodicAxisShift i a) 0 (actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 y)=y
      simpa only [neg_zero] using actualBlockTranslate_inverse' (actualPeriodicAxisShift i a) 0 y
    rw [hRT,Measure.map_id]
  change caloricMeasure (wienerMeasure (n+1)) .forward (T⁻¹' (N⁻¹' U)) z≪_
  rw [hMap]
  exact actualGauge_map_preserves_ac _ (actualBlockTranslate_isometry _ _) (fun y=>⟨T y,by simpa [R,T] using actualBlockTranslate_inverse' (actualPeriodicAxisShift i a) 0 y⟩) _ hScaled

theorem actualSourceScaledPeriodic_gauge {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (ν:Clock→Measure (SpaceTime 1))(σ:Clock→ℕ→Measure (SpaceTime 1))
    (hν:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪ν c)
    (hExh:∀c:Clock,ν c≪Measure.sum (σ c)){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hσ:∀c:Clock,∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ →
      σ c N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r))
    (c:Clock){z:SpaceTime (n+1)}(hz:z∉actualSourceScaledPeriodic i d a D):
    caloricMeasure (wienerMeasure (n+1)) c (actualSourceScaledPeriodic i d a D)ᶜ z≪sourceGaugeHausdorff (s+n) A:=by
  let C:=actualSourceScaledPeriodic i d a D
  cases c
  · have hC:=actualSourceScaledPeriodic_closed i d a hD hX hT
    have hSym:timeReflect '' C=C:=actualSourceScaledPeriodic_symmetry i hd a D
    have hSym':timeReflect '' Cᶜ=Cᶜ:=by rw [image_compl_eq timeReflect_involutive.bijective,hSym]
    have hzR:timeReflect z∉C:=by
      intro h
      have hIm:timeReflect (timeReflect z)∈timeReflect '' C:=mem_image_of_mem _ h
      rw [timeReflect_involutive,hSym] at hIm
      exact hz hIm
    have h:=reflection_caloricMeasure (wienerMeasure (n+1)) .forward hC.isOpen_compl (timeReflect z)
    rw [hSym',timeReflect_involutive] at h
    change caloricMeasure (wienerMeasure (n+1)) .backward Cᶜ z=_ at h
    change caloricMeasure (wienerMeasure (n+1)) .backward Cᶜ z≪_
    rw [h]
    exact actualGauge_map_preserves_ac _ timeReflect_isometry timeReflect_involutive.surjective _
      (actualSourceScaledPeriodic_forward_gauge i hd a hD hX hT ν σ hν hExh hs hA hσ hzR)
  · exact actualSourceScaledPeriodic_forward_gauge i hd a hD hX hT ν σ hν hExh hs hA hσ hz

end Caloric.Actual

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

/-- Exact original scale transfer of a genuine uniform fourteen-unit
forward obstacle hit probability. The same-path coordinate identity
and true Wiener scaling supply all dimensions and both clocks. -/
theorem actualSourceScaledPeriodic_fourteen {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBase:∀z:SpaceTime 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14})
    (c:Clock)(z:SpaceTime (n+1)):
    (1/8192:ℝ≥0∞)≤wienerMeasure (n+1)
      {p|exitTime c (actualSourceScaledPeriodic i d a D)ᶜ z p≤(d*14:ℝ≥0)}:=by
  let U:=actualCoordinateProject i ⁻¹' (actualPeriodicObstacle D)ᶜ
  let T:=actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0
  let N:=actualParabolicNormalize (n:=n+1) d
  let C:=actualSourceScaledPeriodic i d a D
  have hΩ:IsOpen (actualPeriodicObstacle D)ᶜ:=(actualPeriodicObstacle_closed hD hX hT).isOpen_compl
  have hU:IsOpen U:=hΩ.preimage (actualCoordinateProject_continuous i)
  have hForward:∀y:SpaceTime (n+1),(1/8192:ℝ≥0∞)≤wienerMeasure (n+1)
      {p|exitTime .forward Cᶜ y p≤(d*14:ℝ≥0)}:=by
    intro y
    change _≤wienerMeasure (n+1) {p|exitTime .forward (T⁻¹' (N⁻¹' U)) y p≤(d*14:ℝ≥0)}
    change _≤wienerMeasure (n+1) {p|exitTime .forward (actualBlockTranslate (-(actualPeriodicAxisShift i a)) 0 ⁻¹' (N⁻¹' U)) y p≤(d*14:ℝ≥0)}
    simp_rw [actualBlockTranslate_exitTime]
    rw [actualForwardScaled_hitBy hd hU (T y) 14,actualCoordinate_hitBy_eq i .forward hΩ (N (T y)) 14]
    exact hBase _
  cases c
  · have hSym:timeReflect '' C=C:=actualSourceScaledPeriodic_symmetry i hd a D
    have hSym':timeReflect '' Cᶜ=Cᶜ:=by rw [image_compl_eq timeReflect_involutive.bijective,hSym]
    have h:=hForward (timeReflect z)
    apply h.trans
    apply measure_mono
    intro p hp
    have he:=reflection_exitTime .backward Cᶜ z p
    rw [hSym'] at he
    change exitTime .backward Cᶜ z p≤(d*14:ℝ≥0)
    rwa [←he]
  · exact hForward z

end Caloric.Actual
