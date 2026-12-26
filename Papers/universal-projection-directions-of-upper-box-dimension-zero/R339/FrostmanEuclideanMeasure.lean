import R339.FrostmanPositiveCapacity
import R339.FrostmanTreeMeasure
import R339.ActualSelectedGeometry
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma gridIndex_center {D:ℕ}{δ:ℝ}(hδ:0<δ)(p:Lattice D):gridIndex δ (gridCenter δ p)=p:=by
  apply (gridCell_iff hδ _ _).mp
  intro i
  change (p i:ℝ)*δ≤(p i:ℝ)*δ∧(p i:ℝ)*δ<((p i:ℝ)+1)*δ
  exact ⟨le_rfl,by linarith⟩
lemma binaryCode_near {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v)
    {x:Param D}{r:ℝ}(hx:binaryPoint ω∈ball x r)(hr:r≤dyScale v.1):
    binaryCode v∈gridNeighbors 3 (gridIndex (dyScale v.1) x):=by
  have H:dist (gridCenter (dyScale v.1) (binaryCode v)) x≤(2:ℕ)*dyScale v.1:=by
    have H1:=binaryPoint_dist_center hω
    have H2:dist (binaryPoint ω) x<r:=hx
    have H3:=dist_triangle (gridCenter (dyScale v.1) (binaryCode v)) (binaryPoint ω) x
    rw [dist_comm (gridCenter (dyScale v.1) (binaryCode v)) (binaryPoint ω)] at H3
    norm_num
    linarith
  have hIndex:=gridIndex_near (dyScale_pos v.1) _ x 2 H
  rw [gridIndex_center (dyScale_pos v.1)] at hIndex
  exact gridNeighbors_mem (by simpa using hIndex)

lemma nearLevelCard {D:ℕ}(N:ℕ)(x:Param D):
    (Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))).card≤7^D:=by
  let F:=Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))
  have hSub:F.image (levelCode N)⊆gridNeighbors 3 (gridIndex (dyScale N) x):=by
    intro p hp
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hw).2
  change F.card≤_
  rw [←Finset.card_image_of_injective F (levelCode_injective N)]
  exact (Finset.card_le_card hSub).trans_eq (by rw [gridNeighbors_card (by norm_num:0≤(3:ℤ))];rfl)

lemma binary_pushforward_ball {D:ℕ}(ν:Measure (Paths D))[IsProbabilityMeasure ν]
    (t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)(hCyl:∀v:Node D,ν (nodeCylinder v)≤C*frostWeight t^v.1):
    Frostman (ν.map binaryPoint) t:=by
  let A:ℝ≥0∞:=1+C*(7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ)
  refine ⟨A,ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (by norm_num)))
    (ENNReal.rpow_ne_top_of_nonneg t.coe_nonneg (by norm_num))⟩,?_⟩
  intro x r hr
  have hAone:1≤A:=le_self_add
  haveI:IsProbabilityMeasure (ν.map binaryPoint):=isProbabilityMeasure_map binaryPoint_continuous.measurable.aemeasurable
  by_cases hr1:1≤r
  · have hR:1≤ENNReal.ofReal (r^(t:ℝ)):=by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hr1 t.coe_nonneg)
    calc
      _≤1:=prob_le_one
      _≤A*ENNReal.ofReal (r^(t:ℝ)):=by simpa using mul_le_mul' hAone hR
  · have hrL:r<1:=lt_of_not_ge hr1
    obtain ⟨N,hlo,hhi⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=r) (by norm_num) (by norm_num) hr hrL
    change dyScale (N+1)<r at hlo
    change r≤dyScale N at hhi
    let F:=Finset.univ.filter (fun w:Fin N→Word D=>levelCode N w∈gridNeighbors 3 (gridIndex (dyScale N) x))
    have hSub:binaryPoint ⁻¹' ball x r⊆⋃w∈F,nodeCylinder (⟨N,w⟩:Node D):=by
      intro ω hω
      let v:=nodeOf ω N
      have H:=binaryCode_near (nodeOf_mem ω N) hω hhi
      have hw:v.2∈F:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
      exact mem_iUnion.mpr ⟨v.2,mem_iUnion.mpr ⟨hw,nodeOf_mem ω N⟩⟩
    have hδr:dyScale N≤2*r:=by linarith [dyScale_succ_eq N]
    have hP:frostWeight t^N≤(2:ℝ≥0∞)^(t:ℝ)*ENNReal.ofReal (r^(t:ℝ)):=by
      rw [frostWeight_pow,ENNReal.ofReal_rpow_of_nonneg (dyScale_pos N).le t.coe_nonneg]
      calc
        _≤ENNReal.ofReal ((2*r)^(t:ℝ)):=ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (dyScale_pos N).le hδr t.coe_nonneg)
        _=_:=by rw [Real.mul_rpow (by norm_num) hr.le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_nonneg (by norm_num) t.coe_nonneg];norm_num
    rw [Measure.map_apply binaryPoint_continuous.measurable measurableSet_ball]
    calc
      _≤ν (⋃w∈F,nodeCylinder (⟨N,w⟩:Node D)):=measure_mono hSub
      _≤∑w∈F,ν (nodeCylinder (⟨N,w⟩:Node D)):=measure_biUnion_finset_le _ _
      _≤∑w∈F,C*frostWeight t^N:=Finset.sum_le_sum fun w hw=>hCyl _
      _=(F.card:ℝ≥0∞)*(C*frostWeight t^N):=by simp [nsmul_eq_mul]
      _≤(7:ℝ≥0∞)^D*(C*frostWeight t^N):=mul_le_mul_right' (by exact_mod_cast nearLevelCard N x) _
      _≤(7:ℝ≥0∞)^D*(C*((2:ℝ≥0∞)^(t:ℝ)*ENNReal.ofReal (r^(t:ℝ)))):=mul_le_mul_left' (mul_le_mul_left' hP C) _
      _≤A*ENNReal.ofReal (r^(t:ℝ)):=by
        have H:C*(7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ)≤ A:=le_add_self
        convert mul_le_mul_right' H (ENNReal.ofReal (r^(t:ℝ))) using 1 <;> ring

/-- Full analytic-set Frostman on the unit cube. The compact piece,
true countably additive probability and all ball tests are constructed
in the dyadic path space and then transported by the actual binary map. -/
theorem unitCube_analytic_frostman {D:ℕ}(E:Set (Param D))(hE:AnalyticSet E)(hCube:E⊆unitCube D)
    (t:NNReal)(ht:0<t)(hDim:(t:ℝ≥0∞)<dimH E):
    ∃K⊆E,IsCompact K∧∃σ:Measure (Param D),IsProbabilityMeasure σ∧σ Kᶜ=0∧Frostman σ t:=by
  let A:=binaryPoint ⁻¹' E
  have hA:AnalyticSet A:=hE.preimage binaryPoint_continuous
  have hD:(t:ℝ≥0∞)≤D:=hDim.le.trans ((dimH_mono (subset_univ E)).trans_eq (Real.dimH_univ_pi_fin D))
  have hPos:0<capacity (frostWeight t) A:=binary_preimage_capacity_pos hCube ht hDim
  obtain ⟨a,ha,haCap⟩:=exists_between hPos
  obtain ⟨L,hL,hLComp,hLcap⟩:=analytic_capacity_compact (weight_uniform_le hD) A hA haCap
  obtain ⟨ν,hν,hConull,C,hC,hCyl⟩:=actual_compact_tree_frostman _ L hLComp (ha.trans_le hLcap)
  letI:IsProbabilityMeasure ν:=hν
  let σ:=ν.map binaryPoint
  let K:=binaryPoint '' L
  have hK:IsCompact K:=hLComp.image binaryPoint_continuous
  refine ⟨K,image_subset_iff.mpr hL,hK,σ,isProbabilityMeasure_map binaryPoint_continuous.measurable.aemeasurable,?_,binary_pushforward_ball ν t C hC hCyl⟩
  rw [Measure.map_apply binaryPoint_continuous.measurable hK.measurableSet.compl]
  exact measure_mono_null (fun ω hω hωL=>hω ⟨ω,hωL,rfl⟩) hConull
end
end R339.Frostman
