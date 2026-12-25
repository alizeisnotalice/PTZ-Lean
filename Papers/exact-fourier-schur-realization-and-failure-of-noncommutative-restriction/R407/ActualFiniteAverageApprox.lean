import R407.ActualAverageEntry
import R407.ActualRemappedSimpleCorner
import R407.ActualPartitionCompression
import R407.ActualSimpleTraceMoment
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)

def cornerCellLocalized {I:Type*}[Fintype I](q:SimpleFunc D (I×I→ℂ))(k:q.range):localizedE d :=
  ⟨simpleCornerCell D E q k,simpleCornerCell_measurable D hD E hE q k,
    (measure_mono (fun _ hx=>(simpleCornerCell_sub D E q k hx).2)).trans_lt hEf⟩

def averagingMatrixField {I:Type*}[Fintype I](ι:I↪Γ)(T:OrbitOp (Γ:=Γ) D)
    (q:SimpleFunc D (I×I→ℂ))(k:q.range):Matrix I I ℂ :=
  let S:=cornerCellLocalized D hD E hE hEf q k
  if volume S.val≠0 then localAverageCompression D hD S.val S.property.1 S.property.2 ι T
    else fun i j=>k.val (i,j)

/-- Simultaneously approximates a true finite corner in ordinary
operator norm by a genuine finite simple field AND controls the complete
p-trace moment by the original actual VN operator, p≥1. No assumed
global field identity. -/
theorem actual_finiteCorner_average_approx (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (F:Finset Γ){δ:ℝ}(hδ:0<δ):
    ∃q:SimpleFunc D (F×F→ℂ),
      let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
      let S:=simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
        (averagingMatrixField D hD E hE hEf ι T q)
      ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-S‖≤δ ∧
      ∀p:ℝ,1≤p→localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star S*S))≤
        localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T)) := by
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let a(i j:F):D→ℂ:=boundedLocalEntry D hD E hE hEf T i.val j.val
  let f:D→(F×F→ℂ):=fun x z=>a z.1 z.2 x
  have hf:Measurable f:=measurable_pi_lambda _ (fun z=>boundedLocalEntry_measurable D hD E hE hEf T z.1.val z.2.val)
  have hfC:∀x,‖f x‖≤‖T‖:=fun x=>(pi_norm_le_iff_of_nonneg (norm_nonneg T)).mpr
    (fun z=>boundedLocalEntry_bound D hD E hE hEf T z.1.val z.2.val x)
  let ε:=δ/(2*((Fintype.card F:ℝ)^2+1))
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨q,hq⟩:=bounded_measurable_uniform_simple f hf hfC hε
  let W:=cornerCellLocalized D hD E hE hEf q
  let A:=averagingMatrixField D hD E hE hEf ι T q
  have hA(k:q.range)(h0:volume (W k).val≠0):
      A k=localAverageCompression D hD (W k).val (W k).property.1 (W k).property.2 ι T:=by
    unfold A averagingMatrixField
    rw [if_pos h0]
  have hAclose(k:q.range)(i j:F):‖A k i j-k.val (i,j)‖≤ε:=by
    by_cases h0:volume (W k).val=0
    · unfold A averagingMatrixField
      rw [if_neg (not_not.mpr h0)]
      simp [hε.le]
    · rw [hA k h0]
      change ‖⟪normalizedOrbitLocalBasis D hD (W k).val (W k).property.1 (W k).property.2 (ι i),
        T (normalizedOrbitLocalBasis D hD (W k).val (W k).property.1 (W k).property.2 (ι j))⟫_ℂ-k.val (i,j)‖≤ε
      apply actual_averageEntry_close D hD E hE hEf (W k).val (W k).property.1 (W k).property.2
        (fun _ hx=>(simpleCornerCell_sub D E q k hx).2) (fun _ hx=>(simpleCornerCell_sub D E q k hx).1)
        T hT h0 (ι i) (ι j) _ hε.le
      intro x hx
      have hx':q x=k.val:=((simpleCornerCell_mem D E q k x).mp hx).2
      rw [←hx']
      change ‖a i j x-q x (i,j)‖≤ε
      rw [norm_sub_rev]
      exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
  let b(i j:F):D→ℂ:=remappedCornerEntry D E q A i j
  have hAB(i j:F)(x:D):‖a i j x-b i j x‖≤2*ε:=by
    by_cases hx:x.val∈E
    · let k:q.range:=⟨q x,q.mem_range_self x⟩
      have h1:‖a i j x-k.val (i,j)‖≤ε:=by
        change ‖a i j x-q x (i,j)‖≤ε
        rw [norm_sub_rev]
        exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
      have h2:=hAclose k i j
      change ‖a i j x-(if x.val∈E then A ⟨q x,q.mem_range_self x⟩ i j else 0)‖≤_
      rw [if_pos hx]
      change ‖a i j x-A k i j‖≤_
      have he:a i j x-A k i j=(a i j x-k.val (i,j))+(k.val (i,j)-A k i j):=by ring
      rw [he]
      exact (norm_add_le _ _).trans (by rw [norm_sub_rev (k.val (i,j))];linarith)
    · simp [a,b,remappedCornerEntry,boundedLocalEntry,hx,hε.le]
  have hB(i j:F)(x:D):‖b i j x‖≤‖T‖+2*ε:=by
    have ha:=boundedLocalEntry_bound D hD E hE hEf T i.val j.val x
    change ‖a i j x‖≤‖T‖ at ha
    have hsub:‖b i j x-a i j x‖≤2*ε:=by rw [norm_sub_rev];exact hAB i j x
    have he:b i j x=(b i j x-a i j x)+a i j x:=by ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  let S:=simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) A
  refine ⟨q,?_⟩
  change ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-S‖≤δ ∧ _
  constructor
  · unfold S
    rw [actual_finiteCorner_weighted_representation D hD E hE hEf T hT F,
      remappedCornerBlock_eq_weighted D hD E hE q A ι (by positivity:0≤‖T‖+2*ε) hB]
    have h1:weightedFiniteCorner D hD E hE hEf T F=
        ∑i:F,∑j:F,orbitMatrixUnit D hD (a i j)
          (boundedLocalEntry_measurable D hD E hE hEf T i.val j.val) (norm_nonneg T)
          (boundedLocalEntry_bound D hD E hE hEf T i.val j.val) (ι i) (ι j) := by
      unfold weightedFiniteCorner
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      rfl
    rw [h1]
    apply (weightedBlock_uniform_diff D hD ι a b (fun i j=>boundedLocalEntry_measurable D hD E hE hEf T _ _)
      (fun i j=>remappedCornerEntry_measurable D E hE q A _ _)
      (norm_nonneg T) (by positivity:0≤‖T‖+2*ε) (by positivity:0≤2*ε)
      (fun i j x=>boundedLocalEntry_bound D hD E hE hEf T _ _ _) hB hAB).trans
    unfold ε
    simp only [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  · intro p hp
    change localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star S*S))≤_
    unfold S
    have hWsub(k:q.range):(W k).val⊆D:=fun _ hx=>(simpleCornerCell_sub D E q k hx).1
    have hWdis:Pairwise (fun a b=>Disjoint (W a).val (W b).val):=simpleCornerCell_disjoint D E q
    have ht:=actual_simpleBlock_traceMoment D hD ι (simpleCornerCell D E q)
      (simpleCornerCell_measurable D hD E hE q) (simpleCornerCell_disjoint D E q) A
      (zero_lt_one.trans_le hp) hWsub (fun k=>(W k).property.2)
    rw [ht]
    exact partitionAverage_trace_budget D hD ι Finset.univ W hWdis hWsub T hT A (fun k hk=>hA k) hp
end
end R407
