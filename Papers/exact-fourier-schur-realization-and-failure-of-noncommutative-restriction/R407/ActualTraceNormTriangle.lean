import R407.ActualTraceMomentStrong
import R407.ActualWeightedTriangle
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
local instance (F:Finset Γ) : DecidableEq F := Classical.decEq _

def actualTracePNorm (p:ℝ)(T:OrbitOp (Γ:=Γ) D):ℝ :=
  (actualTraceMoment D hD p T).toReal^(1/p)

lemma actualTracePNorm_nonneg (p:ℝ)(T:OrbitOp (Γ:=Γ) D):0≤actualTracePNorm D hD p T:=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

lemma actualTracePNorm_pow {p:ℝ}(hp:0<p)(T:OrbitOp (Γ:=Γ) D):
    (actualTracePNorm D hD p T)^p=(actualTraceMoment D hD p T).toReal := by
  unfold actualTracePNorm
  rw [←Real.rpow_mul ENNReal.toReal_nonneg,show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma matrixCompression_add' {I:Type*}(v:I → orbitHilbert (Γ:=Γ) D)(T U:OrbitOp (Γ:=Γ) D):
    matrixCompression v (T+U)=matrixCompression v T+matrixCompression v U:=by
  ext i j
  simp [matrixCompression,inner_add_right]

lemma localAverageCompression_add' {I:Type*}(ι:I↪Γ)(S:localizedE d)(T U:OrbitOp (Γ:=Γ) D):
    localAverageCompression D hD S.val S.property.1 S.property.2 ι (T+U)=
      localAverageCompression D hD S.val S.property.1 S.property.2 ι T+
      localAverageCompression D hD S.val S.property.1 S.property.2 ι U :=
  matrixCompression_add' D _ _ _

section Weighted
variable {I K:Type*}[Fintype I][Fintype K]
lemma weightedMoment_eq {p:ℝ}(hp:0<p)(w:K→ℝ≥0∞)(hw:∀k,w k≠∞)(A:K→Matrix I I ℂ):
    (∑k:K,w k*ENNReal.ofReal ((finiteSchatten p (A k))^p))=
      ENNReal.ofReal ((weightedSchattenNorm p (fun k=>(w k).toReal) A)^p) := by
  rw [weightedSchattenNorm_pow hp _ (fun _=>ENNReal.toReal_nonneg),ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hw k)]

lemma weightedNorm_le_of_moment_le {p:ℝ}(hp:0<p)(w:K→ℝ≥0∞)(hw:∀k,w k≠∞)(A:K→Matrix I I ℂ)
    {R:ℝ≥0∞}(hR:R≠∞)(h:∑k:K,w k*ENNReal.ofReal ((finiteSchatten p (A k))^p)≤R):
    weightedSchattenNorm p (fun k=>(w k).toReal) A≤R.toReal^(1/p) := by
  rw [weightedMoment_eq hp w hw A] at h
  have hh:=ENNReal.toReal_mono hR h
  have hn:=weightedSchattenNorm_nonneg p (fun k=>(w k).toReal) (fun _=>ENNReal.toReal_nonneg) A
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at hh
  have he:=Real.rpow_le_rpow (Real.rpow_nonneg hn _) hh (by positivity:0≤1/p)
  rwa [←Real.rpow_mul hn,show p*(1/p)=1 by field_simp,Real.rpow_one] at he
end Weighted

section Global
theorem actualTraceMoment_add_finite_bound (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T+U)≤ENNReal.ofReal ((actualTracePNorm D hD p T+actualTracePNorm D hD p U)^p) := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hTU:T+U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    rw [mul_add,add_mul,Set.mem_centralizer_iff.mp hT B hB,Set.mem_centralizer_iff.mp hU B hB]
  obtain ⟨R,hR,hr,hrs,hRF,hRp⟩:=actual_strongStar_average_sequence D hD (T+U) hTU
  apply (actualTraceMoment_le_iSup_strongStar D hD atTop R (T+U)
    (by positivity:0≤‖T+U‖+1) hp0 (Eventually.of_forall hR) (by linarith) hr hrs).trans
  apply iSup_le
  intro n
  obtain ⟨q,hq⟩:=hRF n
  let E:=orbitExhaustionSet D n
  let hE:=orbitExhaustionSet_measurable D hD n
  let hEf:=orbitExhaustionSet_finite D n
  let F:=orbitExhaustionLabels (Γ:=Γ) n
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let W:=cornerCellLocalized D hD E hE hEf q
  let A:=averagingMatrixField D hD E hE hEf ι (T+U) q
  let B:=averagingMatrixField D hD E hE hEf ι T q
  let C:=averagingMatrixField D hD E hE hEf ι U q
  let w: q.range→ℝ≥0∞:=fun k=>volume (W k).val
  have hw:∀k,w k≠∞:=fun k=>(W k).property.2.ne
  have hWD(k:q.range):(W k).val⊆D:=fun _ hx=>(simpleCornerCell_sub D E q k hx).1
  have hDis:Pairwise (fun a b=>Disjoint (W a).val (W b).val):=simpleCornerCell_disjoint D E q
  have hB(k:q.range)(h0:w k≠0):B k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι T:=by
    unfold B averagingMatrixField
    rw [if_pos h0]
  have hC(k:q.range)(h0:w k≠0):C k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι U:=by
    unfold C averagingMatrixField
    rw [if_pos h0]
  have hA(k:q.range)(h0:w k≠0):A k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι (T+U):=by
    unfold A averagingMatrixField
    rw [if_pos h0]
  have hBbud:∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (B k))^p)≤actualTraceMoment D hD p T:=
    partitionAverage_trace_budget D hD ι Finset.univ W hDis hWD T hT B (fun k _ hk=>hB k hk) hp
  have hCbud:∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (C k))^p)≤actualTraceMoment D hD p U:=
    partitionAverage_trace_budget D hD ι Finset.univ W hDis hWD U hU C (fun k _ hk=>hC k hk) hp
  have hBn:=weightedNorm_le_of_moment_le hp0 w hw B ht hBbud
  have hCn:=weightedNorm_le_of_moment_le hp0 w hw C hu hCbud
  have hM:actualTraceMoment D hD p (R n)=∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p (B k+C k))^p) := by
    unfold actualTraceMoment
    rw [hq]
    change localizedTraceWeight D hD
      (cfc (fun t:ℝ=>t^(p/2)) (star (simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A)*
        simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A))=_
    rw [actual_simpleBlock_traceMoment D hD ι (simpleCornerCell D E q)
      (simpleCornerCell_measurable D hD E hE q) hDis A hp0 hWD (fun k=>(W k).property.2)]
    apply Finset.sum_congr rfl
    intro k hk
    change w k*ENNReal.ofReal ((finiteSchatten p (A k))^p)=_
    by_cases h0:w k=0
    · simp [h0]
    · rw [hA k h0,hB k h0,hC k h0,localAverageCompression_add' D hD ι (W k) T U]
  rw [hM]
  change (∑k:q.range,w k*ENNReal.ofReal ((finiteSchatten p ((B+C) k))^p))≤_
  rw [weightedMoment_eq hp0 w hw (B+C)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (weightedSchattenNorm_nonneg p _ (fun _=>ENNReal.toReal_nonneg) _) _ hp0.le
  exact (weightedSchattenNorm_triangle hp (fun k=>(w k).toReal) (fun _=>ENNReal.toReal_nonneg) B C).trans (add_le_add hBn hCn)

theorem actualTraceMoment_add_finite (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T+U)≠∞ :=
  ((actualTraceMoment_add_finite_bound D hD T U hT hU hp ht hu).trans_lt ENNReal.ofReal_lt_top).ne

/-- Genuine noncommutative trace-Lp triangle on the bounded finite
trace-p core, proved using actual finite orthonormal averages and true
strong-star approximation. Not assumed as a structure field. -/
theorem actualTracePNorm_triangle (T U:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hU:U∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    {p:ℝ}(hp:1≤p)(ht:actualTraceMoment D hD p T≠∞)(hu:actualTraceMoment D hD p U≠∞):
    actualTracePNorm D hD p (T+U)≤actualTracePNorm D hD p T+actualTracePNorm D hD p U := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (actualTraceMoment_add_finite_bound D hD T U hT hU hp ht hu)
  have hn:0≤actualTracePNorm D hD p T+actualTracePNorm D hD p U:=
    add_nonneg (actualTracePNorm_nonneg D hD p T) (actualTracePNorm_nonneg D hD p U)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)] at h
  have hh:=Real.rpow_le_rpow ENNReal.toReal_nonneg h (by positivity:0≤1/p)
  rwa [←Real.rpow_mul hn,show p*(1/p)=1 by field_simp,Real.rpow_one] at hh
end Global
end
end R407
