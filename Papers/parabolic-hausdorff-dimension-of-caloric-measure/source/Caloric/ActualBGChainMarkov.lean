import Caloric.ActualBGChainGeometry

/-! The actual law of each adaptive stopped state and its entire
remaining Wiener path is a product; this follows by the already
proved stopped full frame at each genuine local ball, followed by
literal kernel bind. No Markov premise on the adaptive chain. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Metric
set_option maxHeartbeats 1800000

def bgLocalKernel {n:ℕ}(Ω:Set (SpaceTime n)):Kernel (SpaceTime n) (SpaceTime n):=
  (Kernel.id ×ₖ Kernel.const (SpaceTime n) (wienerMeasure n)).map
    (fun w=>bgLocalPoint Ω w.1 w.2)

theorem bgLocalKernel_measure {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):
    bgLocalKernel Ω z=Measure.map (bgLocalPoint Ω z) (wienerMeasure n):=by
  ext A hA
  have hM:=bgLocalPoint_joint_measurable Ω
  rw [bgLocalKernel,Kernel.map_apply' _ hM _ hA,Kernel.id_prod_apply' _ _ (hM hA),
    Kernel.const_apply]
  have hMe:Measurable (bgLocalPoint Ω z):=hM.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hMe hA]
  rfl

instance {n:ℕ}(Ω:Set (SpaceTime n)):IsMarkovKernel (bgLocalKernel Ω):=by
  constructor
  intro z
  rw [bgLocalKernel_measure]
  constructor
  have hMe:Measurable (bgLocalPoint Ω z):=(bgLocalPoint_joint_measurable Ω).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hMe MeasurableSet.univ,preimage_univ,measure_univ]

def bgLocalFrame {n:ℕ}(Ω:Set (SpaceTime n))(v:SpaceTime n×SpatialPath n):SpaceTime n×SpatialPath n:=
  (bgLocalPoint Ω v.1 v.2,spatialPathShift (bgLocalTime Ω v.1 v.2) v.2)

theorem bgLocalFrame_measurable {n:ℕ}(Ω:Set (SpaceTime n)):
    Measurable (bgLocalFrame Ω):=
  (bgLocalPoint_joint_measurable Ω).prodMk
    ((spatialPathShift_joint_continuous n).measurable.comp
      ((bgLocalTime_joint_measurable Ω).prodMk measurable_snd))

set_option maxHeartbeats 5000000 in
theorem bgLocalFrame_law {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):
    Measure.map (fun p=>bgLocalFrame Ω (z,p)) (wienerMeasure n)=
      (bgLocalKernel Ω z).prod (wienerMeasure n):=by
  let P:=wienerMeasure n
  let D:=bgLocalBall Ω z
  let A:=timeReflect '' D
  have hAeq:A=timeReflect ⁻¹' D:=by
    ext w
    constructor
    · rintro ⟨u,hu,rfl⟩
      change timeReflect (timeReflect u)∈D
      rwa [timeReflect_involutive]
    · intro hw
      exact ⟨timeReflect w,hw,timeReflect_involutive w⟩
  have hA:IsOpen A:=hAeq.symm ▸ isOpen_ball.preimage timeReflect_isometry.continuous
  have hAc:Aᶜ.Nonempty:=by
    let p:SpatialPath n:=0
    refine ⟨timeReflect (bgLocalPoint Ω z p),?_⟩
    rw [hAeq,mem_compl_iff,mem_preimage,timeReflect_involutive]
    exact (exitTime_isLeast (c:=.backward) isOpen_ball (bgLocalTime_finite Ω z p)).1
  have hTime(p:SpatialPath n):exitTime .forward A (timeReflect z) p=
      exitTime .backward D z p:=reflection_exitTime .backward D z p
  have hUniv:finiteExitSet .forward A (timeReflect z)=univ:=eq_univ_of_forall fun p=>by
    change exitTime .forward A (timeReflect z) p≠⊤
    rw [hTime]
    exact bgLocalTime_finite Ω z p
  let F (p:SpatialPath n):SpaceTime n×SpatialPath n:=
    (actualPhysicalExitRecord A (timeReflect z,p),
      spatialPathShift (exitTime .forward A (timeReflect z) p).toNNReal p)
  let V (p:SpatialPath n):SpaceTime n:=actualPhysicalExitRecord A (timeReflect z,p)
  have hV:Measurable V:=(actualPhysicalExitRecord_measurable hA).comp
    (measurable_const.prodMk measurable_id)
  have hF:Measurable F:=hV.prodMk ((spatialPathShift_joint_continuous n).measurable.comp
    ((exitNNReal_measurable hA (timeReflect z)).prodMk measurable_id))
  have hLaw:Measure.map F P=(actualPhysicalHitKernel hA (timeReflect z)).prod P:=by
    have h:=actualPhysicalHitKernel_frame hA hAc (timeReflect z)
    dsimp only at h
    rwa [hUniv,Measure.restrict_univ] at h
  let Q:SpaceTime n×SpatialPath n→SpaceTime n×SpatialPath n:=Prod.map timeReflect id
  have hR:Measurable (@timeReflect n):=timeReflect_isometry.continuous.measurable
  have hQ:Measurable Q:=hR.prodMap measurable_id
  have he:(Q∘F)=(fun p=>bgLocalFrame Ω (z,p)):=by
    funext p
    apply Prod.ext
    · change timeReflect (exitPoint .forward A (timeReflect z) p)=exitPoint .backward D z p
      have h:=reflection_exitPoint .backward D z p
      change exitPoint .forward A (timeReflect z) p=timeReflect (exitPoint .backward D z p) at h
      rw [h,timeReflect_involutive]
    · change spatialPathShift (exitTime .forward A (timeReflect z) p).toNNReal p=
        spatialPathShift (bgLocalTime Ω z p) p
      rw [hTime]
      rfl
  have heV:(timeReflect∘V)=bgLocalPoint Ω z:=by
    funext p
    change timeReflect (exitPoint .forward A (timeReflect z) p)=exitPoint .backward D z p
    have h:=reflection_exitPoint .backward D z p
    change exitPoint .forward A (timeReflect z) p=timeReflect (exitPoint .backward D z p) at h
    rw [h,timeReflect_involutive]
  rw [←he,←Measure.map_map hQ hF,hLaw,←Measure.map_prod_map _ _ hR measurable_id,
    Measure.map_id,bgLocalKernel_measure,actualPhysicalHitKernel_measure,hUniv,Measure.restrict_univ]
  rw [Measure.map_map hR hV,heV]

def bgChainFrame {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n)(j:ℕ):
    SpaceTime n×SpatialPath n:=
  (bgChainPoint Ω z p j,spatialPathShift (bgChainTime Ω z p j) p)

theorem bgChainFrame_measurable {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):
    Measurable (fun p=>bgChainFrame Ω z p j):=
  (bgChainPoint_measurable Ω z j).prodMk
    ((spatialPathShift_joint_continuous n).measurable.comp
      ((bgChainTime_measurable Ω z j).prodMk measurable_id))

theorem bgChainFrame_succ {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n)(j:ℕ):
    bgChainFrame Ω z p (j+1)=bgLocalFrame Ω (bgChainFrame Ω z p j):=by
  apply Prod.ext
  · exact bgChainPoint_succ Ω z p j
  · change spatialPathShift (bgChainTime Ω z p j + bgLocalTime Ω (bgChainPoint Ω z p j) (spatialPathShift (bgChainTime Ω z p j) p)) p = spatialPathShift (bgLocalTime Ω (bgChainPoint Ω z p j) (spatialPathShift (bgChainTime Ω z p j) p)) (spatialPathShift (bgChainTime Ω z p j) p)
    exact (renewal_shift_add p _ _).symm

def bgChainLaw {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):Measure (SpaceTime n):=
  Measure.map (fun p=>bgChainPoint Ω z p j) (wienerMeasure n)

theorem bgChainFrame_law {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):
    Measure.map (fun p=>bgChainFrame Ω z p j) (wienerMeasure n)=
      (bgChainLaw Ω z j).prod (wienerMeasure n):=by
  let P:=wienerMeasure n
  induction j with
  |zero=>
    have hAE:(fun p=>bgChainFrame Ω z p 0)=ᵐ[P](fun p=>(z,p)):=by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      simp [bgChainFrame,bgChainPoint,bgChainTime,trajectory_zero _ _ _ hp,
        renewal_shift_zero_of_start _ hp]
    have hPt:(fun p=>bgChainPoint Ω z p 0)=ᵐ[P](fun _=>z):=
      hAE.mono fun p hp=>congrArg Prod.fst hp
    rw [Measure.map_congr hAE,bgChainLaw,Measure.map_congr hPt]
    simp only [Measure.map_const,measure_univ,one_smul]
    ext A hA
    have hMe:Measurable (fun p:SpatialPath n=>(z,p)):=measurable_const.prodMk measurable_id
    rw [Measure.map_apply hMe hA,Measure.prod_apply hA,
      lintegral_dirac' _ (measurable_measure_prodMk_left hA)]
  |succ j ih=>
    have hMe:=bgChainFrame_measurable Ω z j
    have hF:=bgLocalFrame_measurable Ω
    have he:(fun p=>bgChainFrame Ω z p (j+1))=(bgLocalFrame Ω∘fun p=>bgChainFrame Ω z p j):=
      funext fun p=>bgChainFrame_succ Ω z p j
    have hBind:Measure.map (bgLocalFrame Ω) ((bgChainLaw Ω z j).prod P)=
        ((bgChainLaw Ω z j).bind (bgLocalKernel Ω)).prod P:=
      actual_state_future_bind_unrestricted (bgChainLaw Ω z j) P
        (bgLocalKernel Ω) (Kernel.measurable _) _ hF (bgLocalFrame_law Ω)
    rw [he,←Measure.map_map hF hMe,ih,hBind]
    have hLaw:((bgChainLaw Ω z j).bind (bgLocalKernel Ω))=bgChainLaw Ω z (j+1):=by
      have h:=congrArg (Measure.map (Prod.fst:SpaceTime n×SpatialPath n→SpaceTime n)) hBind
      rw [Measure.map_map measurable_fst hF] at h
      have h' : Measure.map (Prod.fst:SpaceTime n×SpatialPath n→SpaceTime n)
          (((bgChainLaw Ω z j).bind (bgLocalKernel Ω)).prod P)
          =((bgChainLaw Ω z j).bind (bgLocalKernel Ω)):=by simp
      rw [h'] at h
      rw [←h,ih.symm,Measure.map_map (measurable_fst.comp hF) hMe]
      congr 1
      funext p
      exact (congrArg Prod.fst (bgChainFrame_succ Ω z p j)).symm
    rw [hLaw]

theorem bgChainLaw_succ {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):
    bgChainLaw Ω z (j+1)=(bgChainLaw Ω z j).bind (bgLocalKernel Ω):=by
  let P:=wienerMeasure n
  have h:=actual_state_future_bind_unrestricted (bgChainLaw Ω z j) P
    (bgLocalKernel Ω) (Kernel.measurable _) (bgLocalFrame Ω)
    (bgLocalFrame_measurable Ω) (bgLocalFrame_law Ω)
  rw [←bgChainFrame_law Ω z j,Measure.map_map (bgLocalFrame_measurable Ω)
    (bgChainFrame_measurable Ω z j)] at h
  have he:(bgLocalFrame Ω∘fun p=>bgChainFrame Ω z p j)=fun p=>bgChainFrame Ω z p (j+1):=
    funext fun p=>(bgChainFrame_succ Ω z p j).symm
  rw [he,bgChainFrame_law Ω z (j+1)] at h
  have h' := congrArg (Measure.map (Prod.fst:SpaceTime n×SpatialPath n→SpaceTime n)) h
  simpa using h'

/-- True expectation monotonicity for any measurable nonnegative
function satisfying a local stopped mean inequality. Analytic
comparison will be connected separately; this is not a replacement
definition of BG hypertemperature. -/
def bgLocalSupermean {n:ℕ}(Ω:Set (SpaceTime n))(v:SpaceTime n→ℝ≥0∞):Prop:=
  Measurable v ∧ ∀z∈Ω,∫⁻ w,v w ∂bgLocalKernel Ω z≤v z

theorem bgChain_expected_le {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω)
    {v:SpaceTime n→ℝ≥0∞}(hv:bgLocalSupermean Ω v)(j:ℕ):
    (∫⁻p,v (bgChainPoint Ω z p j) ∂wienerMeasure n)≤v z:=by
  let P:=wienerMeasure n
  induction j with
  |zero=>
    have hEq:(fun p=>v (bgChainPoint Ω z p 0))=ᵐ[P](fun _=>v z):=by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      simp [bgChainPoint,bgChainTime,trajectory_zero _ _ _ hp]
    rw [lintegral_congr_ae hEq,lintegral_const,measure_univ,mul_one]
  |succ j ih=>
    have hm:=hv.1
    have hMe(j:ℕ):Measurable (fun p=>bgChainPoint Ω z p j):=bgChainPoint_measurable Ω z j
    rw [←lintegral_map hm (hMe (j+1)),show Measure.map (fun p=>bgChainPoint Ω z p (j+1)) P
      =bgChainLaw Ω z (j+1) from rfl,bgChainLaw_succ,Measure.lintegral_bind (Kernel.measurable _).aemeasurable hm.aemeasurable]
    have hAE:∀ᵐ w∂bgChainLaw Ω z j,w∈Ω:=by
      rw [bgChainLaw]
      rw [ae_map_iff (hMe j).aemeasurable (show MeasurableSet {w:SpaceTime n|w∈Ω} from hΩ.measurableSet)]
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      exact bgChainPoint_inside hΩ hC hz hp j
    apply le_trans (lintegral_mono_ae (hAE.mono fun w hw=>hv.2 w hw))
    rw [bgChainLaw,lintegral_map hm (hMe j)]
    exact ih

end Caloric.Actual
