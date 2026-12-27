import Caloric.ActualAllPoleStaticRay

/-! Actual all-pole reference time-density bound. The source
entrance's distance squared cancels BOTH adjacent free-ray
density singularities; the true static hit is a finite kernel,
so its RN time density exists and has energy ≤96^θ. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1700000

theorem actualStaticTimeTest_eq_group {C:Set (Spatial 1)}(hC:IsClosed C)
    (y:Spatial 1)(g:ℝ→ℝ≥0∞)(hg:Measurable g):
    (∫⁻z,g (timeValue z.2)∂actualPhysicalHitKernel (actualStaticCarrierDomain_open hC) (y,timeMake 0))=
      ∫⁻p,staticGroupTest C C y g p∂wienerMeasure 1:=by
  have hF:Measurable (fun z:SpaceTime 1=>g (timeValue z.2)):=
    hg.comp (continuous_timeValue.measurable.comp measurable_snd)
  rw [actualPhysicalHitKernel_test _ _ _ hF]
  apply lintegral_congr
  intro p
  let T:=renewalCompactReturnTime C (y,timeMake 0) p
  have hTime:timeValue (actualPhysicalExitRecord (actualStaticCarrierDomain C) ((y,timeMake 0),p)).2=T.toReal:=by
    simp [actualPhysicalExitRecord,trajectory,clockTime,T,renewalCompactReturnTime,
      renewalCompactReturnDomain,actualStaticCarrierDomain,ENNReal.coe_toNNReal_eq_toReal]
  change (if T≠⊤ then g (timeValue (actualPhysicalExitRecord (actualStaticCarrierDomain C) ((y,timeMake 0),p)).2) else 0)=_
  rw [hTime]
  by_cases hT:T≠⊤
  · have hX:=staticContactPoint_mem hC y p hT
    unfold staticGroupTest
    change (if T≠⊤ then g T.toReal else 0)=(if T≠⊤∧staticContactPoint C y p∈C then g T.toReal else 0)
    rw [if_pos hT,if_pos ⟨hT,hX⟩]
  · unfold staticGroupTest
    change (if T≠⊤ then g T.toReal else 0)=(if T≠⊤∧staticContactPoint C y p∈C then g T.toReal else 0)
    rw [if_neg hT,if_neg (fun h=>hT h.1)]

theorem allPoleWeightedStaticTest_bound {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (g:ℝ→ℝ≥0∞)(hg:Measurable g):
    let Z:=allPoleEntranceZ C
    ∀y:Spatial 1,allPoleEntranceWeight C y*
      (∫⁻z,g (timeValue z.2)∂actualPhysicalHitKernel (actualStaticCarrierDomain_open hC.isClosed) (y,timeMake 0))
      ≤(Z⁻¹*8)*(ENNReal.ofReal (heatKernel y 1))*(∫⁻t,g t∂volume):=by
  intro Z y
  rw [actualStaticTimeTest_eq_group hC.isClosed y g hg]
  by_cases hy:y∈C
  · simp [allPoleEntranceWeight,allPoleEntranceRaw_mem_zero C hy]
  · have h:=staticAllPoleTest_uniform hC hCn hy hg
    have hDist:0 < infDist y C:=(infDist_pos_iff_notMem_closure hCn).1 (by simpa [hC.isClosed.closure_eq] using hy)
    have hw:allPoleEntranceWeight C y*ENNReal.ofReal (8/(infDist y C)^2)≤
        (Z⁻¹*8)*(ENNReal.ofReal (heatKernel y 1)):=by
      unfold allPoleEntranceWeight allPoleEntranceRaw
      change (Z⁻¹*ENNReal.ofReal (heatKernel y 1*min 1 ((infDist y C)^2)))*
        ENNReal.ofReal (8/(infDist y C)^2)≤_
      rw [mul_assoc,←ENNReal.ofReal_mul (by exact mul_nonneg (heatKernel_nonneg y 1) (le_min zero_le_one (sq_nonneg _)) :0≤heatKernel y 1*min 1 ((infDist y C)^2))]
      rw [show (heatKernel y 1*min 1 ((infDist y C)^2))*(8/(infDist y C)^2)=
        heatKernel y 1*(min 1 ((infDist y C)^2)*(8/(infDist y C)^2)) by ring]
      have he:min 1 ((infDist y C)^2)*(8/(infDist y C)^2)≤8:=by
        calc
          _≤(infDist y C)^2*(8/(infDist y C)^2):=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _=8:=by field_simp [hDist.ne']
      have hb:heatKernel y 1*(min 1 ((infDist y C)^2)*(8/(infDist y C)^2))≤
          heatKernel y 1*8:=mul_le_mul_of_nonneg_left he (heatKernel_nonneg _ _)
      change Z⁻¹*ENNReal.ofReal (heatKernel y 1*(min 1 ((infDist y C)^2)*(8/(infDist y C)^2)))≤_
      calc
        _≤Z⁻¹*ENNReal.ofReal (heatKernel y 1*8):=mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _
        _=_:=by rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _),show ENNReal.ofReal (8:ℝ)=8 by norm_num];ac_rfl
    calc
      _≤allPoleEntranceWeight C y*(ENNReal.ofReal (8/(infDist y C)^2)*∫⁻t,g t∂volume):=
        mul_le_mul_right h _
      _≤_:=by rw [←mul_assoc];exact mul_le_mul_left hw _

theorem actualAllPoleInitial_time_test {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (hLeft:∀x∈C,x 0≤0)(g:ℝ→ℝ≥0∞)(hg:Measurable g):
    (∫⁻t,g t∂(actualStaticBaseScalar hC.isClosed (allPoleEntranceLaw C)).fst)≤96*∫⁻t,g t∂volume:=by
  let η:=allPoleEntranceLaw C
  letI:IsProbabilityMeasure η:=allPoleEntranceLaw_probability hCn hLeft
  let D:=actualStaticCarrierDomain C
  let κ:=actualPhysicalHitKernel (actualStaticCarrierDomain_open hC.isClosed)
  let F:SpaceTime 1→ℝ≥0∞:=fun z=>g (timeValue z.2)
  have hF:Measurable F:=hg.comp (continuous_timeValue.measurable.comp measurable_snd)
  have hReport:=renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable
  unfold actualStaticBaseScalar actualStaticBaseHit
  rw [Measure.fst,Measure.map_map measurable_fst hReport]
  have hMap:Prod.fst∘renewalPhysicalReport renewalScalarReportCoord=(fun z:SpaceTime 1=>timeValue z.2):=rfl
  have hTime:Measurable (fun z:SpaceTime 1=>timeValue z.2):=continuous_timeValue.measurable.comp measurable_snd
  rw [hMap,lintegral_map hg hTime]
  change (∫⁻z,F z∂η.bind κ)≤_
  rw [Measure.lintegral_bind (Kernel.measurable κ).aemeasurable hF.aemeasurable]
  let Q:SpaceTime 1→ℝ≥0∞:=fun x=>∫⁻z,F z∂κ x
  have hQ:Measurable Q:=(hF.comp measurable_snd : Measurable (fun v:SpaceTime 1×SpaceTime 1=>F v.2)).lintegral_kernel_prod_right'
  let V:Spatial 1→ℝ≥0∞:=fun y=>Q (y,timeMake 0)
  have hV:Measurable V:=hQ.comp (measurable_id.prodMk measurable_const)
  change (∫⁻z,Q z∂η)≤_
  unfold η allPoleEntranceLaw
  have hEntrance:Measurable (fun x:Spatial 1=>(x,timeMake 0)):=measurable_id.prodMk measurable_const
  rw [lintegral_map hQ hEntrance]
  change (∫⁻y,V y∂volume.withDensity (allPoleEntranceWeight C))≤_
  rw [lintegral_withDensity_eq_lintegral_mul _ (allPoleEntranceWeight_measurable C) hV]
  let Z:=allPoleEntranceZ C
  have hZ:Z⁻¹≤12:=by
    have h:=ENNReal.inv_le_inv.mpr (allPoleEntranceZ_lower hCn hLeft).le
    change Z⁻¹≤(ENNReal.ofReal (1/12:ℝ))⁻¹ at h
    simpa [ENNReal.ofReal_inv_of_pos (by norm_num:0<(1/12:ℝ))] using h
  have hHeat:Measurable (fun y:Spatial 1=>ENNReal.ofReal (heatKernel y 1)):=
    ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp (measurable_id.prodMk measurable_const))
  let I:=∫⁻t,g t∂volume
  calc
    _≤∫⁻y,(Z⁻¹*8)*(ENNReal.ofReal (heatKernel y 1))*I∂volume:=
      lintegral_mono (allPoleWeightedStaticTest_bound hC hCn g hg)
    _=∫⁻y,((Z⁻¹*8)*I)*ENNReal.ofReal (heatKernel y 1)∂volume:=by
      apply lintegral_congr
      intro y
      ac_rfl
    _=(Z⁻¹*8)*I:=by
      have hHeatMass:(∫⁻y:Spatial 1,ENNReal.ofReal (heatKernel y 1)∂volume)=1:=
        heatKernel_lintegral_one (n:=1) (t:=1) (by norm_num)
      rw [lintegral_const_mul _ hHeat,hHeatMass,mul_one]
    _≤96*I:=mul_le_mul_left (show Z⁻¹*8≤96 from (mul_le_mul_left hZ 8).trans_eq (by norm_num)) _

theorem actualAllPoleInitial_density {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (hLeft:∀x∈C,x 0≤0):
    let P:Measure ℝ:=(actualStaticBaseScalar hC.isClosed (allPoleEntranceLaw C)).fst
    ∃f:ℝ→ℝ≥0∞,Measurable f∧P=(volume:Measure ℝ).withDensity f∧
      (∀ᵐt∂volume,f t≤96)∧(∫⁻t,f t∂volume)≤1:=by
  intro P
  letI:IsProbabilityMeasure (allPoleEntranceLaw C):=allPoleEntranceLaw_probability hCn hLeft
  letI:IsFiniteMeasure P:=by unfold P;infer_instance
  have hDom:P≤(volume:Measure ℝ).withDensity (fun _=>(96:ℝ≥0∞)):=by
    apply Measure.le_iff.mpr
    intro S hS
    have h:=actualAllPoleInitial_time_test hC hCn hLeft (S.indicator (1:ℝ→ℝ≥0∞))
      (measurable_const.indicator hS)
    change (∫⁻t,S.indicator (1:ℝ→ℝ≥0∞) t∂P)≤_ at h
    rw [lintegral_indicator_one hS,lintegral_indicator_one hS] at h
    rw [withDensity_apply _ hS,lintegral_const,Measure.restrict_apply_univ]
    exact h
  have hAC:P≪(volume:Measure ℝ):=(Measure.absolutelyContinuous_of_le hDom).trans (withDensity_absolutelyContinuous _ _)
  let f:=P.rnDeriv volume
  have hf:Measurable f:=Measure.measurable_rnDeriv _ _
  have hLaw:P=volume.withDensity f:=(Measure.withDensity_rnDeriv_eq _ _ hAC).symm
  have hBound:∀ᵐt∂volume,f t≤96:=by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
    intro S hS hSF
    rw [←withDensity_apply _ hS,←hLaw,←withDensity_apply _ hS]
    exact hDom S
  have hMass:P univ≤1:=by
    unfold P
    rw [Measure.fst_apply MeasurableSet.univ,preimage_univ,actualStaticBaseScalar,
      Measure.map_apply (renewalPhysicalReport_measurable renewalScalarReportCoord renewalScalarReportCoord_measurable)
        MeasurableSet.univ,preimage_univ]
    exact (actualStaticBaseHit_mass_le hC.isClosed (allPoleEntranceLaw C)).trans_eq (allPoleEntranceLaw_mass hCn hLeft)
  refine ⟨f,hf,hLaw,hBound,?_⟩
  rw [hLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hMass
  exact hMass

theorem allPoleInitial_energy {f:ℝ→ℝ≥0∞}(hf:Measurable f)
    (hBound:∀ᵐt∂volume,f t≤96)(hMass:∫⁻t,f t∂volume≤1){θ:ℝ}(hθ:0≤θ):
    (∫⁻t,(f t)^(1+θ)∂volume)≤(96:ℝ≥0∞)^θ:=by
  calc
    _≤∫⁻t,(96:ℝ≥0∞)^θ*f t∂volume:=by
      apply lintegral_mono_ae
      filter_upwards [hBound] with t ht
      rw [show 1+θ=θ+1 by ring,ENNReal.rpow_add_of_nonneg _ _ hθ zero_le_one,ENNReal.rpow_one]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow ht hθ) _
    _=(96:ℝ≥0∞)^θ*(∫⁻t,f t∂volume):=lintegral_const_mul _ hf
    _≤_:=by simpa using mul_le_mul_right hMass ((96:ℝ≥0∞)^θ)

end Caloric.Actual
