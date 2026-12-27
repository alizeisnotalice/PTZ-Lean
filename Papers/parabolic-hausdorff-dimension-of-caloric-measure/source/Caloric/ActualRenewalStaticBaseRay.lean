import Caloric.ActualRenewalStaticBase
import Caloric.ActualPointReturn
import Caloric.ActualRenewalPhysicalCantor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds

/-! True initial right-of-carrier static entrance law, with no
clock. The Cantor carrier has rightmost point zero. Every
continuous trajectory starting at (1,0) must cross zero before
touching another point of the carrier. Exact Borel law and
the source initial energy follow from the real ray law. Draft
until kernel checking. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

theorem renewalPhysicalCantor_zero (ρ:ℝ):renewalScalarPoint 0∈renewalPhysicalCantor ρ:=by
  rw [renewalPhysicalCantor,renewalScalarPoint_image_coord]
  exact ⟨fun _=>false,by simp [cantorValue,digit,renewalScalarPoint_coordinate]⟩

theorem renewalPhysicalCantor_nonpositive {ρ:ℝ}(hρ:0≤ρ){x:Spatial 1}
    (hx:x∈renewalPhysicalCantor ρ):x 0≤0:=by
  rw [renewalPhysicalCantor,renewalScalarPoint_image_coord] at hx
  obtain ⟨e,he⟩:=hx
  rw [←he]
  unfold cantorValue
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (tsum_nonneg (fun i=>mul_nonneg (digit_mem_Icc (e i)).1 (pow_nonneg hρ i)))

def renewalRightPole :SpaceTime 1:=(renewalScalarPoint 1,timeMake 0)

theorem actualStaticExit_eq_zero_return {C:Set (Spatial 1)}(hC:IsClosed C)
    (h0:renewalScalarPoint 0∈C)(hLeft:∀x∈C,x 0≤0)
    (p:SpatialPath 1)(hp:p 0=0):
    exitTime .forward (actualStaticCarrierDomain C) renewalRightPole p=
      pointReturnTime (renewalScalarPoint 0) renewalRightPole p:=by
  let τ:=exitTime .forward (actualStaticCarrierDomain C) renewalRightPole p
  let σ:=pointReturnTime (renewalScalarPoint 0) renewalRightPole p
  have hD:=actualStaticCarrierDomain_open hC
  have hP:=pointReturnDomain_open (renewalScalarPoint 0)
  have hle:τ≤σ:=actual_exitTime_domain_mono hD hP (fun z hz he=>hz (he.symm ▸ h0)) _ _
  apply le_antisymm hle
  by_cases h:τ=⊤
  · rw [h];exact le_top
  · have hHit:τ.toNNReal∈hitTimes .forward (actualStaticCarrierDomain C) renewalRightPole p:=
      (exitTime_isLeast hD h).1
    have hLeftHit:(trajectory .forward renewalRightPole p τ.toNNReal).1 0≤0:=
      hLeft _ (by change ¬(trajectory .forward renewalRightPole p τ.toNNReal).1∉C at hHit;exact not_not.mp hHit)
    let F:ℝ≥0→ℝ:=fun t=>(trajectory .forward renewalRightPole p t).1 0
    have hF:Continuous F:=(PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp
      (continuous_trajectory .forward renewalRightPole p).fst
    have hInit:F 0=1:=by rw [show F 0=(trajectory .forward renewalRightPole p 0).1 0 from rfl,
      trajectory_zero _ _ _ hp];rfl
    have hMem:(0:ℝ)∈Icc (F τ.toNNReal) (F 0):=⟨hLeftHit,by rw [hInit];norm_num⟩
    obtain ⟨s,hs,hFs⟩:=intermediate_value_Icc' (show 0≤τ.toNNReal from zero_le) hF.continuousOn hMem
    have hAt:(trajectory .forward renewalRightPole p s).1=renewalScalarPoint 0:=by
      rw [←renewalScalarPoint_coord_inverse ((trajectory .forward renewalRightPole p s).1)]
      exact congrArg renewalScalarPoint hFs
    have hu:σ≤(τ.toNNReal:ℝ≥0∞):=(exitTime_le_iff_hit hP renewalRightPole p τ.toNNReal).2
      ⟨s,hs.2,by simpa [hitTimes,pointReturnDomain] using hAt⟩
    rwa [ENNReal.coe_toNNReal h] at hu

theorem actualStaticRightPole_ray_elapsed {C:Set (Spatial 1)}(hC:IsClosed C)
    (h0:renewalScalarPoint 0∈C)(hLeft:∀x∈C,x 0≤0):
    (fun p=>exitTime .forward (actualStaticCarrierDomain C) renewalRightPole p)
      =ᵐ[wienerMeasure 1]
      (fun p=>exitTime .forward (rayDomain (0:Fin 1) 1) (rayPole 1) (-p)):=by
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
  have hp':(-p) 0=0:=by simp [hp]
  rw [actualStaticExit_eq_zero_return hC h0 hLeft p hp]
  have hRef:=pointReturnTime_reflect (renewalScalarPoint 0) renewalRightPole p
  have hPos:(-renewalRightPole.1:Spatial 1) 0<(-renewalScalarPoint 0:Spatial 1) 0:=by
    simp [renewalRightPole,renewalScalarPoint_coordinate]
  have hRay:=ray_to_point_return (x:= -renewalScalarPoint 0)
    (z:=(-renewalRightPole.1,renewalRightPole.2)) hp' hPos
  have hb:(-renewalScalarPoint 0:Spatial 1) 0-(-renewalRightPole.1:Spatial 1) 0=1:=by
    simp [renewalRightPole,renewalScalarPoint_coordinate]
  rw [hb,hRef] at hRay
  exact hRay

theorem actualStaticRightPole_time_law {C:Set (Spatial 1)}(hC:IsClosed C)
    (h0:renewalScalarPoint 0∈C)(hLeft:∀x∈C,x 0≤0):
    (actualStaticBaseScalar hC (Measure.dirac renewalRightPole)).fst=
      (volume:Measure ℝ).withDensity (fun t=>ENNReal.ofReal (rayDensity 1 t)):=by
  let D:=actualStaticCarrierDomain C
  let P:=wienerMeasure 1
  let T:SpatialPath 1→ℝ≥0∞:=fun p=>exitTime .forward D renewalRightPole p
  let S:SpatialPath 1→ℝ≥0∞:=fun p=>exitTime .forward (rayDomain (0:Fin 1) 1) (rayPole 1) p
  have hT:Measurable T:=exitTime_measurable (actualStaticCarrierDomain_open hC) renewalRightPole
  have hS:Measurable S:=exitTime_measurable (rayDomain_open (0:Fin 1) 1) (rayPole 1)
  have hFin:∀ᵐp∂P,T p≠⊤:=by
    have h:=actual_point_return_finite (renewalScalarPoint 0) renewalRightPole
    filter_upwards [h,wiener_zero_ae (wienerLaw_actual 1)] with p hp hz
    change exitTime .forward (actualStaticCarrierDomain C) renewalRightPole p≠⊤
    rw [actualStaticExit_eq_zero_return hC h0 hLeft p hz]
    exact hp
  have hRestr:P.restrict (finiteExitSet .forward D renewalRightPole)=P:=
    Measure.restrict_eq_self_of_ae_mem hFin
  have hRayRestr:P.restrict (finiteExitSet .forward (rayDomain (0:Fin 1) 1) (rayPole 1))=P:=
    Measure.restrict_eq_self_of_ae_mem
      (actual_ray_hit_finite_ae (wienerLaw_actual 1) (0:Fin 1) (by norm_num:0<(1:ℝ)))
  have hReport:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  have hRec:Measurable (fun p:SpatialPath 1=>actualPhysicalExitRecord D (renewalRightPole,p)):=
    (actualPhysicalExitRecord_measurable (actualStaticCarrierDomain_open hC)).comp (measurable_const.prodMk measurable_id)
  have hTime:Prod.fst∘renewalPhysicalReport renewalScalarReportCoord∘
      (fun p:SpatialPath 1=>actualPhysicalExitRecord D (renewalRightPole,p))=
        (fun p=>(T p).toReal):=by
    funext p
    simp [Function.comp_def,renewalPhysicalReport,actualPhysicalExitRecord,T,trajectory,
      clockTime,renewalRightPole,ENNReal.coe_toNNReal_eq_toReal]
  unfold actualStaticBaseScalar actualStaticBaseHit
  rw [Measure.dirac_bind (Kernel.measurable _) _,actualPhysicalHitKernel_measure,hRestr]
  change Measure.map Prod.fst (Measure.map (renewalPhysicalReport renewalScalarReportCoord)
    (Measure.map (fun p=>actualPhysicalExitRecord D (renewalRightPole,p)) P))=_
  rw [Measure.map_map measurable_fst hReport,Measure.map_map (measurable_fst.comp hReport) hRec,Function.comp_assoc,hTime]
  have hEq: (fun p=>(T p).toReal)=ᵐ[P](fun p=>(S (-p)).toReal):=
    (actualStaticRightPole_ray_elapsed hC h0 hLeft).mono (fun p h=>congrArg ENNReal.toReal h)
  rw [Measure.map_congr hEq]
  change Measure.map ((ENNReal.toReal∘S)∘(fun p:SpatialPath 1=>-p)) P=_
  rw [←Measure.map_map (ENNReal.measurable_toReal.comp hS) spatialPath_neg_measurable,
    actual_wiener_neg (wienerLaw_actual 1)]
  have hDens:=actual_ray_hitting_density (wienerLaw_actual 1) (0:Fin 1) (by norm_num:0<(1:ℝ))
  rw [rayHitTimeLaw,hRayRestr] at hDens
  exact hDens

theorem renewalRayOne_density_le_four (t:ℝ):rayDensity 1 t≤4:=by
  by_cases ht:0<t
  · have hD:0<4*π*t^3:=by positivity
    have hS:0<√(4*π*t^3):=sqrt_pos.2 hD
    have hx:0≤1/(2*t):=by positivity
    have he:=Real.pow_div_factorial_le_exp (1/(2*t)) hx 3
    norm_num at he
    have hE: 1/(48*t^3)≤Real.exp (1/(2*t)):=by
      have hh:t⁻¹*(1/2:ℝ)=1/(2*t):=by ring
      rw [hh,show (1/(2*t))^3/6=1/(48*t^3) by field_simp [ht.ne'];ring] at he
      exact he
    have hExp:Real.exp (-1/(2*t))≤48*t^3:=by
      rw [show (-1:ℝ)/(2*t)=-(1/(2*t)) by ring,Real.exp_neg]
      calc
        (Real.exp (1/(2*t)))⁻¹≤(1/(48*t^3))⁻¹:=by
          simpa only [one_div] using one_div_le_one_div_of_le (show 0<1/(48*t^3) by positivity) hE
        _=48*t^3:=by simp [one_div]
    have hsq:rayDensity 1 t^2=Real.exp (-1/(2*t))/(4*π*t^3):=by
      rw [rayDensity,if_pos ht,mul_pow,div_pow,sq_sqrt hD.le,one_pow,
        ←Real.exp_nat_mul]
      ring_nf
    have hB:rayDensity 1 t^2≤16:=by
      rw [hsq]
      apply (div_le_iff₀ hD).2
      have hp:3<π:=Real.pi_gt_three
      nlinarith [mul_le_mul_of_nonneg_right hp.le (pow_nonneg ht.le 3)]
    nlinarith [rayDensity_nonneg (b:=1) one_pos.le t]
  · simp [rayDensity,ht]

/-- The exact actual level-zero measure for the manuscript carrier.
For every 1≤q≤2 its energy is at most four, since the density
is at most four and has total mass one. -/
theorem actualRenewalBase_density_energy {ρ q:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)(hq:1≤q)(hq2:q≤2):
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ hρ1).isClosed
    let f:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (rayDensity 1 t)
    (actualStaticBaseScalar hC (Measure.dirac renewalRightPole)).fst=(volume:Measure ℝ).withDensity f ∧
      (∫⁻t,f t^q∂volume)≤4:=by
  intro C hC f
  have hLaw:=actualStaticRightPole_time_law hC (renewalPhysicalCantor_zero ρ)
    (fun x hx=>renewalPhysicalCantor_nonpositive hρ hx)
  refine ⟨hLaw,?_⟩
  have hMeas:Measurable f:=ENNReal.measurable_ofReal.comp (rayDensity_measurable 1)
  have hMass:(∫⁻t,f t∂volume)≤1:=by
    have hM:(volume.withDensity f) univ=∫⁻t,f t∂volume:=by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (actualStaticBaseScalar hC (Measure.dirac renewalRightPole)).fst=volume.withDensity f at hLaw
    rw [←hM,←hLaw,
      Measure.fst_apply MeasurableSet.univ,preimage_univ]
    unfold actualStaticBaseScalar
    rw [Measure.map_apply (renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable)
      MeasurableSet.univ,preimage_univ]
    exact (actualStaticBaseHit_mass_le hC (Measure.dirac renewalRightPole)).trans_eq (by simp)
  calc
    _≤∫⁻t,(4:ℝ≥0∞)*f t∂volume:=by
      apply lintegral_mono
      intro t
      have ht:f t≤4:=by
        change ENNReal.ofReal (rayDensity 1 t)≤4
        simpa using ENNReal.ofReal_le_ofReal (renewalRayOne_density_le_four t)
      calc
        f t^q=f t^(q-1)*f t:=by
          rw [←show f t^(q-1)*f t^(1:ℝ)=f t^(q-1)*f t from by rw [ENNReal.rpow_one],
            ←ENNReal.rpow_add_of_nonneg _ _ (by linarith:0≤q-1) zero_le_one]
          congr 1
          ring
        _≤4*f t:=by
          apply mul_le_mul_left
          calc
            _≤(4:ℝ≥0∞)^(q-1):=ENNReal.rpow_le_rpow ht (by linarith)
            _≤4^ (1:ℝ):=ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _=4:=ENNReal.rpow_one _
    _=4*(∫⁻t,f t∂volume):=lintegral_const_mul _ hMeas
    _≤4:=by simpa using mul_le_mul_right hMass (4:ℝ≥0∞)

end Caloric.Actual
