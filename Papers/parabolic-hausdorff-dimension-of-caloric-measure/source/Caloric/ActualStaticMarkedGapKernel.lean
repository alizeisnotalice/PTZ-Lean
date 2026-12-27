import Caloric.ActualGapRayContact
import Caloric.ActualGapAlignedInputLaw

/-! Real-line marked static contact kernel, with exact finite
path return. Each gap law splits into its two whole endpoint-time
submeasures, and the exterior rays into their genuine single-ray law.
No finite array approximation of Brownian paths is used. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E]

def actualStaticReturnJoint (C:Set (Spatial 1))(v:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=
  renewalCompactReturnTime C v.1 v.2

def actualStaticPositionJoint (C:Set (Spatial 1))(v:SpaceTime 1×SpatialPath 1):Spatial 1:=
  (trajectory .forward v.1 v.2 (actualStaticReturnJoint C v).toNNReal).1

lemma actualStaticPositionJoint_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (actualStaticPositionJoint C):=by
  let R:=actualStaticReturnJoint C
  have hR:Measurable R:=renewalCompactReturnTime_joint_measurable hC
  let U:SpaceTime 1×SpatialPath 1→ℝ≥0:=ENNReal.toNNReal∘R
  have hU:Measurable U:=ENNReal.measurable_toNNReal.comp hR
  let G:SpaceTime 1×SpatialPath 1→(SpaceTime 1×SpatialPath 1)×ℝ≥0:=fun v=>(v,U v)
  have hG:Measurable G:=measurable_id.prodMk hU
  let Y:((SpaceTime 1×SpatialPath 1)×ℝ≥0)→Spatial 1:=fun v=>(trajectory .forward v.1.1 v.1.2 v.2).1
  have hY:Measurable Y:=(actual_trajectory_all_continuous .forward).measurable.fst
  change Measurable (Y∘G)
  exact hY.comp hG

def actualStaticMarkJoint (C:Set (Spatial 1))(label:Spatial 1→E)(v:SpaceTime 1×SpatialPath 1):ℝ×E:=
  ((actualStaticReturnJoint C v).toReal,label (actualStaticPositionJoint C v))

lemma actualStaticMarkJoint_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1→E}(hL:Measurable label):Measurable (actualStaticMarkJoint C label):=by
  let R:=actualStaticReturnJoint C
  have hR:Measurable R:=renewalCompactReturnTime_joint_measurable hC
  let Y:=actualStaticPositionJoint C
  have hY:Measurable Y:=actualStaticPositionJoint_measurable hC
  change Measurable (fun v=>(ENNReal.toReal (R v),label (Y v)))
  exact (ENNReal.measurable_toReal.comp hR).prodMk (hL.comp hY)

def actualMarkedStaticMeasure (C:Set (Spatial 1))(label:Spatial 1→E)(z:SpaceTime 1):Measure (ℝ×E):=
  Measure.map (fun p:SpatialPath 1=>actualStaticMarkJoint C label (z,p))
    ((wienerMeasure 1).restrict {p|renewalCompactReturnTime C z p≠⊤})

instance actualMarkedStaticMeasure_finite (C:Set (Spatial 1))(label:Spatial 1→E)(z:SpaceTime 1):
    IsFiniteMeasure (actualMarkedStaticMeasure C label z):=by unfold actualMarkedStaticMeasure;infer_instance

lemma actualMarkedStaticMeasure_eval {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1→E}(hL:Measurable label)(z:SpaceTime 1){B:Set (ℝ×E)}(hB:MeasurableSet B):
    actualMarkedStaticMeasure C label z B=(wienerMeasure 1)
      {p|actualStaticMarkJoint C label (z,p)∈B∧actualStaticReturnJoint C (z,p)≠⊤}:=by
  let T:=actualStaticMarkJoint C label
  have hT:Measurable T:=actualStaticMarkJoint_measurable hC hL
  let Z:SpatialPath 1→SpaceTime 1×SpatialPath 1:=Prod.mk z
  have hZ:Measurable Z:=measurable_const.prodMk measurable_id
  change Measure.map (T∘Z) ((wienerMeasure 1).restrict {p|renewalCompactReturnTime C z p≠⊤}) B=_
  rw [Measure.map_apply (hT.comp hZ) hB,Measure.restrict_apply ((hT.comp hZ) hB)]
  rfl

lemma actualMarkedStaticMeasure_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1→E}(hL:Measurable label):Measurable (actualMarkedStaticMeasure C label):=by
  let T:=actualStaticMarkJoint C label
  have hT:Measurable T:=actualStaticMarkJoint_measurable hC hL
  let R:=actualStaticReturnJoint C
  have hR:Measurable R:=renewalCompactReturnTime_joint_measurable hC
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let A:Set (SpaceTime 1×SpatialPath 1):=(T⁻¹'B)∩{v|R v≠⊤}
  have hA:MeasurableSet A:=(hT hB).inter (measurableSet_eq_fun hR measurable_const).compl
  have he:∀z,actualMarkedStaticMeasure C label z B=(wienerMeasure 1) (Prod.mk z ⁻¹'A):=
    fun z=>actualMarkedStaticMeasure_eval hC hL z hB
  simp_rw [he]
  exact measurable_measure_prodMk_left hA

def actualMarkedStaticKernel (C:Set (Spatial 1))(hC:IsClosed C)(label:Spatial 1→E)(hL:Measurable label):
    Kernel ℝ (ℝ×E):=⟨fun u=>actualMarkedStaticMeasure C label (lineSpaceTime u),
      (actualMarkedStaticMeasure_measurable hC hL).comp lineSpaceTime_measurable⟩

theorem actualMarkedStaticMeasure_mass_le (C:Set (Spatial 1))(hC:IsClosed C)
    (label:Spatial 1→E)(hL:Measurable label)(z:SpaceTime 1):
    actualMarkedStaticMeasure C label z univ≤1:=by
  rw [actualMarkedStaticMeasure_eval hC hL z MeasurableSet.univ]
  exact prob_le_one

instance actualMarkedStaticKernel_finite (C:Set (Spatial 1))(hC:IsClosed C)
    (label:Spatial 1→E)(hL:Measurable label):IsFiniteKernel (actualMarkedStaticKernel C hC label hL):=
  ⟨⟨1,by norm_num,fun u=>actualMarkedStaticMeasure_mass_le C hC label hL (lineSpaceTime u)⟩⟩

/-- Output at a genuine a.e fixed endpoint with the full return law. -/
lemma actual_marked_static_endpoint {C:Set (Spatial 1)}(hC:IsClosed C)
    (label:Spatial 1→E)(z:SpaceTime 1)(x:Spatial 1)
    (hx:∀ᵐp∂wienerMeasure 1,(trajectory .forward z p (renewalCompactReturnTime C z p).toNNReal).1=x):
    actualMarkedStaticMeasure C label z=
      Measure.map (fun t:ℝ=>(t,label x)) (staticGroupTimeLaw C {x} z):=by
  let P:=wienerMeasure 1
  let R(p:SpatialPath 1):ℝ≥0∞:=renewalCompactReturnTime C z p
  let A:Set (SpatialPath 1):={p|R p≠⊤}
  let T:=ENNReal.toReal∘R
  let M(p:SpatialPath 1):ℝ×E:=actualStaticMarkJoint C label (z,p)
  have hR:Measurable R:=exitTime_measurable (renewalCompactReturnDomain_open hC) z
  have hT:Measurable T:=ENNReal.measurable_toReal.comp hR
  let G:ℝ→ℝ×E:=fun t=>(t,label x)
  have hG:Measurable G:=measurable_id.prodMk measurable_const
  change Measure.map M (P.restrict A)=Measure.map G (staticGroupTimeLaw C {x} z)
  unfold staticGroupTimeLaw
  change Measure.map M (P.restrict A)=Measure.map G (Measure.map T (P.restrict {p|R p≠⊤∧(trajectory .forward z p (R p).toNNReal).1∈({x}:Set (Spatial 1))}))
  rw [Measure.map_map hG hT]
  apply actual_map_restrict_ae_congr
  · filter_upwards [hx] with p hp
    change R p≠⊤↔R p≠⊤∧(trajectory .forward z p (R p).toNNReal).1∈({x}:Set (Spatial 1))
    rw [hp];simp
  · filter_upwards [hx] with p hp
    change ((R p).toReal,label (trajectory .forward z p (R p).toNNReal).1)=((R p).toReal,label x)
    rw [hp]

/-- Actual mark at the least endpoint, with the actual return time. -/
theorem actual_marked_static_left_ray {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1→E}(hL:Measurable label)
    {a:Spatial 1}(ha:a∈C)(hMin:∀w∈C,a 0≤w 0)
    {z:SpaceTime 1}(hz:z.1 0<a 0):
    actualMarkedStaticMeasure C label z=
      Measure.map (fun t:ℝ=>(t,label a)) (rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (a 0-z.1 0)):=by
  rw [actual_marked_static_endpoint hC label z a ((actual_compact_left_ray_exit hC ha hMin hz).mono (fun _ hp=>hp.2)),
    actual_static_group_left_ray_law hC ha (mem_singleton _) hMin hz]

/-- Endpoint-labelled ray law after true spatial reflection. -/
theorem actual_marked_static_right_ray {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1→E}(hL:Measurable label)
    {b:Spatial 1}(hb:b∈C)(hMax:∀w∈C,w 0≤b 0)
    {z:SpaceTime 1}(hz:b 0<z.1 0):
    actualMarkedStaticMeasure C label z=
      Measure.map (fun t:ℝ=>(t,label b)) (rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (z.1 0-b 0)):=by
  rw [actual_marked_static_endpoint hC label z b ((actual_compact_right_ray_exit hC hb hMax hz).mono (fun _ hp=>hp.2)),
    actual_static_group_right_ray_law hC hb (mem_singleton _) hMax hz]

/-- No output law is lost when we split the true first-return record
according to its two actual complementary gap endpoints. -/
theorem actual_marked_static_gap {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label){a b:Spatial 1}(ha:a∈C)(hb:b∈C)
    (hGap:∀y:Spatial 1,a 0 < y 0 → y 0 < b 0 → y∉C)
    {z:SpaceTime 1}(hz:z∈intervalDomain (a 0) (b 0)):
    actualMarkedStaticMeasure C label z=
      Measure.map (fun t:ℝ=>(t,label a)) (intervalLeftTimeLaw (a 0) (b 0) z)+
      Measure.map (fun t:ℝ=>(t,label b)) (intervalRightTimeLaw (a 0) (b 0) z) := by
  let P:=wienerMeasure 1
  let R (p:SpatialPath 1):ℝ≥0∞:=renewalCompactReturnTime C z p
  let Y (p:SpatialPath 1):Spatial 1:=(trajectory .forward z p (R p).toNNReal).1
  let T (p:SpatialPath 1):ℝ:=(R p).toReal
  let M (p:SpatialPath 1):ℝ×E:=(T p,label (Y p))
  have hR:Measurable R:=exitTime_measurable (renewalCompactReturnDomain_open hC) z
  let Q:SpatialPath 1→SpaceTime 1×SpatialPath 1:=Prod.mk z
  have hQ:Measurable Q:=measurable_const.prodMk measurable_id
  have hY:Measurable Y:=by change Measurable (actualStaticPositionJoint C∘Q); exact (actualStaticPositionJoint_measurable hC).comp hQ
  have hT:Measurable T:=ENNReal.measurable_toReal.comp hR
  have hM:Measurable M:=hT.prodMk (hL.comp hY)
  let A (x:Spatial 1):Set (SpatialPath 1):={p|R p≠⊤ ∧ Y p=x}
  let F:Set (SpatialPath 1):={p|R p≠⊤}
  have hA:∀x,MeasurableSet (A x):=fun x=>(measurableSet_eq_fun hR measurable_const).compl.inter (measurableSet_eq_fun hY measurable_const)
  have hNe:a≠b:=fun h=> (hz.1.trans hz.2).ne (congrArg (fun y:Spatial 1=>y 0) h)
  have hDis:Disjoint (A a) (A b):=Set.disjoint_left.mpr (fun p hp hq=>hNe (hp.2.symm.trans hq.2))
  have hCover:F=ᵐ[P](A a∪A b):=by
    filter_upwards [actual_compact_gap_exit hC ha hb hGap hz,actual_interval_end_ae hz] with p hp hEnd
    have hEnds:Y p=a∨Y p=b:=hEnd.imp (fun he=>spatial_one_coord_injective (hp.2.trans he))
      (fun he=>spatial_one_coord_injective (hp.2.trans he))
    simp only [F,A,mem_setOf_eq,mem_union]
    constructor
    · intro hf;exact hEnds.imp (fun h=>⟨hf,h⟩) (fun h=>⟨hf,h⟩)
    · rintro (h|h);exact h.1;exact h.1
  change Measure.map M (P.restrict F)=_
  rw [Measure.restrict_congr_set hCover,Measure.restrict_union hDis (hA b),Measure.map_add _ _ hM]
  have hX (x:Spatial 1):Measure.map M (P.restrict (A x))=
      Measure.map (fun t:ℝ=>(t,label x)) (staticGroupTimeLaw C {x} z):=by
    have hK:M=ᵐ[P.restrict (A x)](fun p=>(T p,label x)):=by
      filter_upwards [ae_restrict_mem (μ:=P) (hA x)] with p hp
      have hYx:Y p=x:=hp.2
      change (T p,label (Y p))=(T p,label x)
      rw [hYx]
    rw [Measure.map_congr hK]
    let G:ℝ→ℝ×E:=fun t=>(t,label x)
    have hG:Measurable G:=measurable_id.prodMk measurable_const
    change Measure.map (G∘T) (P.restrict (A x))=Measure.map G (Measure.map T (P.restrict (A x)))
    exact (Measure.map_map hG hT).symm
  rw [hX a,hX b,actual_static_group_left_gap_law hC ha hb (mem_singleton _) (by simpa using hNe.symm) hGap hz,
    actual_static_group_right_gap_law hC ha hb (by simpa using hNe) (mem_singleton _) hGap hz]

end Caloric.Actual
