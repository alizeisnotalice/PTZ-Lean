import Caloric.ActualPlanarPerronResolution

/-! Literal complex-plane formulation of the attained analytic PWB
identity, transported by the exact linear isometry R² ≃ ℂ. The
complex definition is independent of the spatial exit construction.
This is the interface needed for the original Jones–Wolff theorem.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex InnerProductSpace
set_option maxHeartbeats 2200000

def complexUpperClass (D:Set ℂ)(f:ℂ→ℝ)(v:ℂ→EReal):Prop:=
  LowerSemicontinuousOn v D∧
  (∀c:ℂ,∀r>0,closedBall c r⊆D→∀h:ℂ→ℝ,
    ContinuousOn h (closedBall c r)→HarmonicOnNhd h (ball c r)→
    (∀y∈sphere c r,(h y:EReal)≤v y)→∀y∈ball c r,(h y:EReal)≤v y)∧
  (∃L:ℝ,∀y∈D,(L:EReal)≤v y)∧
  (∀e∈frontier D,∀ε:ℝ,0<ε→∀ᶠy in 𝓝[D] e,((f e-ε:ℝ):EReal)≤v y)

def complexPerronUpper (D:Set ℂ)(f:ℂ→ℝ)(z:ℂ):EReal:=
  sInf {a|∃v:ℂ→EReal,complexUpperClass D f v∧a=v z}

def complexPerronLower (D:Set ℂ)(f:ℂ→ℝ)(z:ℂ):EReal:=
  -complexPerronUpper D (fun y=>-f y) z

def complexBrownianMeasure (D:Set ℂ)(z:ℂ):Measure ℂ:=
  Measure.map diskCoordinate (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm z))

theorem planarChart_frontier (D:Set ℂ):
    diskCoordinate ⁻¹' frontier D=frontier (diskCoordinate ⁻¹' D):=
  diskCoordinate.toHomeomorph.preimage_frontier D

theorem complexUpperClass_chart (D:Set ℂ)(f:ℂ→ℝ)(v:ℂ→EReal):
    complexUpperClass D f v↔planarUpperClass (diskCoordinate ⁻¹' D)
      (f∘diskCoordinate) (v∘diskCoordinate):=by
  constructor
  · intro hv
    refine ⟨hv.1.comp diskCoordinate.continuous.continuousOn (fun _ h=>h),?_,?_,?_⟩
    · intro c r hr hSub h hh hH hB y hy
      exact hv.2.1 (diskCoordinate c) r hr
        (fun w hw=>by
          have he:diskCoordinate.symm w∈closedBall c r:=planarCoordinate_closedBall.mp (by simpa using hw)
          simpa using hSub he)
        h hh hH (fun w hw=>by
          have he:diskCoordinate.symm w∈sphere c r:=planarCoordinate_sphere.mp (by simpa using hw)
          simpa using hB _ he)
        _ (planarCoordinate_ball.mpr hy)
    · obtain ⟨L,hL⟩:=hv.2.2.1
      exact ⟨L,fun y hy=>hL _ hy⟩
    · intro e he ε hε
      have heF:diskCoordinate e∈frontier D:=by
        rw [←planarChart_frontier D] at he
        exact he
      have hLim: Tendsto diskCoordinate (𝓝[diskCoordinate ⁻¹' D] e) (𝓝[D] (diskCoordinate e)):=
        diskCoordinate.continuous.continuousWithinAt.tendsto_nhdsWithin (fun _ h=>h)
      exact hLim.eventually (hv.2.2.2 _ heF ε hε)
  · intro hv
    have hMaps:MapsTo diskCoordinate.symm D (diskCoordinate ⁻¹' D):=fun z hz=>by
      simpa using hz
    refine ⟨?_,?_,?_,?_⟩
    · have H:=hv.1.comp diskCoordinate.symm.continuous.continuousOn hMaps
      simpa only [Function.comp_def,diskCoordinate.apply_symm_apply] using H
    · intro c r hr hSub h hh hH hB y hy
      let x:=diskCoordinate.symm c
      have hSub':closedBall x r⊆diskCoordinate ⁻¹' D:=by
        intro w hw
        apply hSub
        simpa [x] using planarCoordinate_closedBall.mpr hw
      have hB':∀w∈sphere x r,(h (diskCoordinate w):EReal)≤(v∘diskCoordinate) w:=
        fun w hw=>hB _ (by simpa [x] using planarCoordinate_sphere.mpr hw)
      have hY:diskCoordinate.symm y∈ball x r:=planarCoordinate_ball.mp (by simpa [x] using hy)
      have H:=hv.2.1 x r hr hSub' h (by simpa [x] using hh) (by simpa [x] using hH) hB' _ hY
      simpa using H
    · obtain ⟨L,hL⟩:=hv.2.2.1
      exact ⟨L,fun y hy=>by simpa using hL (diskCoordinate.symm y) (hMaps hy)⟩
    · intro e he ε hε
      have hFr:diskCoordinate.symm e∈frontier (diskCoordinate ⁻¹' D):=by
        rw [←planarChart_frontier D]
        simpa using he
      have hLim:Tendsto diskCoordinate.symm (𝓝[D] e)
          (𝓝[diskCoordinate ⁻¹' D] (diskCoordinate.symm e)):=
        diskCoordinate.symm.continuous.continuousWithinAt.tendsto_nhdsWithin hMaps
      have H:=hLim.eventually (hv.2.2.2 _ hFr ε hε)
      simpa using H

theorem complexPerronUpper_chart (D:Set ℂ)(f:ℂ→ℝ)(z:ℂ):
    complexPerronUpper D f z=planarPerronUpper (diskCoordinate ⁻¹' D)
      (f∘diskCoordinate) (diskCoordinate.symm z):=by
  unfold complexPerronUpper planarPerronUpper
  congr 1
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v∘diskCoordinate,(complexUpperClass_chart D f v).mp hv,by simp⟩
  · rintro ⟨v,hv,rfl⟩
    let w:=v∘diskCoordinate.symm
    have hW:w∘diskCoordinate=v:=by funext y;simp [w]
    exact ⟨w,(complexUpperClass_chart D f w).mpr (hW.symm ▸ hv),rfl⟩

theorem complexChart_bounded {D:Set ℂ}(hB:Bornology.IsBounded D):
    Bornology.IsBounded (diskCoordinate ⁻¹' D):=by
  obtain ⟨R,hR,hB0⟩:=hB.exists_pos_norm_lt
  apply (isBounded_ball (x:=(0:Spatial 2)) (r:=R)).subset
  intro y hy
  rw [mem_ball,dist_zero_right,←diskCoordinate.norm_map y]
  exact hB0 _ hy

theorem actual_complex_PWB_resolutive {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D)(f:ℂ→ᵇℝ){z:ℂ}(hz:z∈D):
    complexPerronUpper D f z=((∫w,f w∂complexBrownianMeasure D z:ℝ):EReal)∧
      complexPerronLower D f z=((∫w,f w∂complexBrownianMeasure D z:ℝ):EReal):=by
  let F:Spatial 2→ᵇℝ:=f.compContinuous ⟨diskCoordinate,diskCoordinate.continuous⟩
  let A:=diskCoordinate ⁻¹' D
  have hA:IsOpen A:=hD.preimage diskCoordinate.continuous
  have hAB:Bornology.IsBounded A:=complexChart_bounded hB
  have hX:diskCoordinate.symm z∈A:=by simpa [A] using hz
  have hR:=actual_planar_resolutive hA hAB F hX
  have hE:(∫w,f w∂complexBrownianMeasure D z)=ellipticRealExit A F (diskCoordinate.symm z):=by
    rw [complexBrownianMeasure,integral_map diskCoordinate.continuous.measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    rfl
  constructor
  · rw [complexPerronUpper_chart,hE]
    exact hR.1
  · rw [complexPerronLower,complexPerronUpper_chart,hE]
    exact hR.2

theorem actual_complex_PWB_representation_unique {D:Set ℂ}(hD:IsOpen D)
    (hB:Bornology.IsBounded D){z:ℂ}(hz:z∈D)(μ:Measure ℂ)[IsFiniteMeasure μ]
    (hRep:∀f:ℂ→ᵇℝ,complexPerronUpper D f z=((∫w,f w∂μ:ℝ):EReal)):
    μ=complexBrownianMeasure D z:=by
  letI:IsProbabilityMeasure (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm z)):=
    ellipticMeasure_probability_all (by norm_num) (hD.preimage diskCoordinate.continuous)
      (complexChart_bounded hB) _
  haveI:IsFiniteMeasure (complexBrownianMeasure D z):=by
    unfold complexBrownianMeasure
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact EReal.coe_eq_coe_iff.mp ((hRep f).symm.trans (actual_complex_PWB_resolutive hD hB f hz).1)

#print axioms complexUpperClass_chart
#print axioms actual_complex_PWB_resolutive
#print axioms actual_complex_PWB_representation_unique
end Caloric.Actual
