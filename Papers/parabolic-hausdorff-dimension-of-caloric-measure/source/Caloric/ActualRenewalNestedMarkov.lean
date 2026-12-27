import Caloric.ActualRenewalStaticFrame
import Caloric.ActualRenewalSelectedDelay
import Caloric.ActualRenewalMixedPrevious

/-! Generic actual physical first-hit kernel. For nested open
domains D⊆Ω, the first genuine finite exit of Ω is exactly
the hit of D followed by the actual restarted Ω exit. The
proof uses full stopped Wiener frame, finite success carriers
and pathwise restart, including an entrance already outside D.
The physical time/location record remains the same on the same
continuous path; no assumption of independence after random
selection. This also integrates arbitrary entrance measures.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

abbrev PhysicalExitInput (n:ℕ):=SpaceTime n×SpatialPath n

def actualPhysicalExitSuccess {n:ℕ}(Ω:Set (SpaceTime n)):Set (PhysicalExitInput n):=
  {v|exitTime .forward Ω v.1 v.2≠⊤}

def actualPhysicalExitRecord {n:ℕ}(Ω:Set (SpaceTime n))(v:PhysicalExitInput n):SpaceTime n:=
  trajectory .forward v.1 v.2 (exitTime .forward Ω v.1 v.2).toNNReal

theorem actualPhysicalExitSuccess_measurable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    MeasurableSet (actualPhysicalExitSuccess Ω):=
  (measurableSet_eq_fun (actual_exitTime_joint_measurable (c:=.forward) hΩ) measurable_const).compl

theorem actualPhysicalExitRecord_measurable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    Measurable (actualPhysicalExitRecord Ω):=
  (actual_trajectory_all_continuous .forward).measurable.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp (actual_exitTime_joint_measurable (c:=.forward) hΩ)))

def actualPhysicalHitKernel {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):
    Kernel (SpaceTime n) (SpaceTime n):=
  ((Kernel.id ×ₖ Kernel.const (SpaceTime n) (wienerMeasure n)).restrict
    (actualPhysicalExitSuccess_measurable hΩ)).map (actualPhysicalExitRecord Ω)

instance {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω):IsFiniteKernel (actualPhysicalHitKernel hΩ):=by
  unfold actualPhysicalHitKernel
  infer_instance

theorem actualPhysicalHitKernel_apply {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n){S:Set (SpaceTime n)}(hS:MeasurableSet S):
    actualPhysicalHitKernel hΩ z S=
      (wienerMeasure n) {p|exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈S}:=by
  have hF:=actualPhysicalExitRecord_measurable hΩ
  have hA:=actualPhysicalExitSuccess_measurable hΩ
  rw [actualPhysicalHitKernel,Kernel.map_apply' _ hF _ hS,
    Kernel.restrict_apply' _ _ _ (hF hS),Kernel.id_prod_apply' _ _ ((hF hS).inter hA),Kernel.const_apply]
  congr 1
  ext p
  exact and_comm

theorem actualPhysicalHitKernel_measure {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(z:SpaceTime n):
    actualPhysicalHitKernel hΩ z=
      Measure.map (fun p=>actualPhysicalExitRecord Ω (z,p))
        ((wienerMeasure n).restrict (finiteExitSet .forward Ω z)):=by
  ext S hS
  have hF:Measurable (fun p=>actualPhysicalExitRecord Ω (z,p)):=
    (actualPhysicalExitRecord_measurable hΩ).comp (measurable_const.prodMk measurable_id)
  rw [actualPhysicalHitKernel_apply hΩ z hS,Measure.map_apply hF hS,Measure.restrict_apply (hF hS)]
  congr 1
  ext p
  exact and_comm

/-- True physical stopped state and remaining path, not just elapsed
time, form the same independent product with the actual exit measure. -/
theorem actualPhysicalHitKernel_frame {n:ℕ}{D:Set (SpaceTime n)}(hD:IsOpen D)
    (hDc:Dᶜ.Nonempty)(z:SpaceTime n):
    let P:=wienerMeasure n
    let T (p:SpatialPath n):=(exitTime .forward D z p).toNNReal
    let F (p:SpatialPath n):=(actualPhysicalExitRecord D (z,p),spatialPathShift (T p) p)
    Measure.map F (P.restrict (finiteExitSet .forward D z))=
      (actualPhysicalHitKernel hD z).prod P:=by
  intro P T F
  let f:StopState n→SpaceTime n:=fun q=>(q.2,timeMake (timeValue z.2+(q.1:ℝ)))
  have hf:Measurable f:=measurable_snd.prodMk
    (continuous_timeMake.measurable.comp (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)))
  have h:=renewal_static_frame_selected hD hDc z f hf (B:=univ) MeasurableSet.univ
  dsimp only at h
  rw [preimage_univ,inter_univ] at h
  rw [actualPhysicalHitKernel_measure hD z]
  exact h

/-- Kernel bind with independent actual fresh path equals sampled
physical exit map on the actual finite success carrier. -/
theorem actualPhysicalHitKernel_bind_map {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (μ:Measure (SpaceTime n)):
    μ.bind (actualPhysicalHitKernel hΩ)=
      Measure.map (actualPhysicalExitRecord Ω)
        ((μ.prod (wienerMeasure n)).restrict (actualPhysicalExitSuccess Ω)):=by
  ext S hS
  have hF:=actualPhysicalExitRecord_measurable hΩ
  have hA:=actualPhysicalExitSuccess_measurable hΩ
  rw [Measure.bind_apply hS (Kernel.measurable _).aemeasurable,
    Measure.map_apply hF hS,Measure.restrict_apply (hF hS),Measure.prod_apply ((hF hS).inter hA)]
  apply lintegral_congr
  intro z
  rw [actualPhysicalHitKernel_apply hΩ z hS]
  congr 1
  ext p
  exact and_comm

/-- Genuine nonfinite-success accounting. If D exit is finite,
Ω exit is finite iff restarted Ω exit is finite; final physical
record agrees, including actual absolute time. -/
theorem actualNestedPhysical_record {n:ℕ}{D Ω:Set (SpaceTime n)}
    (hD:IsOpen D)(hΩ:IsOpen Ω)(hSub:D⊆Ω)(z:SpaceTime n)(p:SpatialPath n)
    (hT:exitTime .forward D z p≠⊤):
    let T:ℝ≥0:=(exitTime .forward D z p).toNNReal
    let v:PhysicalExitInput n:=(actualPhysicalExitRecord D (z,p),spatialPathShift T p)
    (exitTime .forward Ω z p≠⊤↔v∈actualPhysicalExitSuccess Ω)∧
      (exitTime .forward Ω z p≠⊤→actualPhysicalExitRecord Ω (z,p)=actualPhysicalExitRecord Ω v):=by
  intro T v
  have hLe:(T:ℝ≥0∞)≤exitTime .forward Ω z p:=by
    rw [show (T:ℝ≥0∞)=exitTime .forward D z p from ENNReal.coe_toNNReal hT]
    exact exitTime_mono_domain hD hΩ hSub z p
  have he:exitTime .forward Ω z p=(T:ℝ≥0∞)+exitTime .forward Ω v.1 v.2:=
    exitTime_restart_eq hΩ z p T hLe
  have hEq:(exitTime .forward Ω z p≠⊤)↔exitTime .forward Ω v.1 v.2≠⊤:=by
    rw [he,ENNReal.add_ne_top]
    exact and_iff_right ENNReal.coe_ne_top
  refine ⟨hEq,?_⟩
  intro hU
  have hR:=hEq.mp hU
  have hNN:(exitTime .forward Ω z p).toNNReal=T+(exitTime .forward Ω v.1 v.2).toNNReal:=by
    rw [he,ENNReal.toNNReal_add ENNReal.coe_ne_top hR,ENNReal.toNNReal_coe]
  unfold actualPhysicalExitRecord
  rw [hNN,actual_trajectory_restart]
  rfl

/-- Actual nested physical first-exit Markov composition,
including arbitrary start and all possible finite/infinite
endpoints. The two sides are literal subprobability hit laws,
not normalized conditional laws. -/
theorem actualNestedPhysicalHitKernel_bind {n:ℕ}{D Ω:Set (SpaceTime n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hΩ:IsOpen Ω)(hSub:D⊆Ω)(z:SpaceTime n):
    (actualPhysicalHitKernel hD z).bind (actualPhysicalHitKernel hΩ)=actualPhysicalHitKernel hΩ z:=by
  let P:=wienerMeasure n
  let T (p:SpatialPath n):=(exitTime .forward D z p).toNNReal
  let F (p:SpatialPath n):=(actualPhysicalExitRecord D (z,p),spatialPathShift (T p) p)
  let R:=P.restrict (finiteExitSet .forward D z)
  let E:=actualPhysicalExitSuccess Ω
  have hT:Measurable T:=exitNNReal_measurable hD z
  have hF₁:Measurable (fun p=>actualPhysicalExitRecord D (z,p)):=
    (actualPhysicalExitRecord_measurable hD).comp (measurable_const.prodMk measurable_id)
  have hF₂:Measurable (fun p=>spatialPathShift (T p) p):=
    (spatialPathShift_joint_continuous (n:=n)).measurable.comp (hT.prodMk measurable_id)
  have hF:Measurable F:=hF₁.prodMk hF₂
  have hE:=actualPhysicalExitSuccess_measurable hΩ
  have hLaw:Measure.map F R=(actualPhysicalHitKernel hD z).prod P:=
    actualPhysicalHitKernel_frame hD hDc z
  have hRestr:R.restrict (F ⁻¹' E)=P.restrict (finiteExitSet .forward Ω z):=by
    rw [show R=P.restrict (finiteExitSet .forward D z) from rfl,Measure.restrict_restrict (hF hE)]
    congr 1
    ext p
    constructor
    · rintro ⟨hR,hFin⟩
      have hT:exitTime .forward D z p≠⊤:=hFin
      exact (actualNestedPhysical_record hD hΩ hSub z p hT).1.mpr hR
    · intro hFin
      have hT:exitTime .forward D z p≠⊤:=
        ne_top_of_le_ne_top (show exitTime .forward Ω z p≠⊤ from hFin)
          (exitTime_mono_domain hD hΩ hSub z p)
      exact ⟨(actualNestedPhysical_record hD hΩ hSub z p hT).1.mp hFin,hT⟩
  calc
    _=Measure.map (actualPhysicalExitRecord Ω)
      (((actualPhysicalHitKernel hD z).prod P).restrict E):=
        actualPhysicalHitKernel_bind_map hΩ _
    _=Measure.map (actualPhysicalExitRecord Ω∘F) (R.restrict (F ⁻¹' E)):=by
      rw [←hLaw,Measure.restrict_map hF hE,Measure.map_map (actualPhysicalExitRecord_measurable hΩ) hF]
    _=Measure.map (fun p=>actualPhysicalExitRecord Ω (z,p))
      (P.restrict (finiteExitSet .forward Ω z)):=by
      rw [hRestr]
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (finiteExitSet_measurable hΩ z)] with p hp
      have hT:exitTime .forward D z p≠⊤:=
        ne_top_of_le_ne_top (show exitTime .forward Ω z p≠⊤ from hp)
          (exitTime_mono_domain hD hΩ hSub z p)
      exact ((actualNestedPhysical_record hD hΩ hSub z p hT).2 hp).symm
    _=_:=(actualPhysicalHitKernel_measure hΩ z).symm

/-- Arbitrary entrance measure (including finite physical mixtures):
the same true kernel identity integrates, with no extra assumption
on density, finite stopping mass, or absolute continuity. -/
theorem actualNestedPhysicalHitKernel_bind_entrance {n:ℕ}{D Ω:Set (SpaceTime n)}
    (hD:IsOpen D)(hDc:Dᶜ.Nonempty)(hΩ:IsOpen Ω)(hSub:D⊆Ω)(η:Measure (SpaceTime n)):
    (η.bind (actualPhysicalHitKernel hD)).bind (actualPhysicalHitKernel hΩ)=
      η.bind (actualPhysicalHitKernel hΩ):=by
  rw [Measure.bind_bind (Kernel.measurable _).aemeasurable (Kernel.measurable _).aemeasurable]
  exact Measure.bind_congr_right (ae_of_all _ (actualNestedPhysicalHitKernel_bind hD hDc hΩ hSub))

end Caloric.Actual
