import R407.ActualSimpleFieldMaps
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- Literal finite-valued sparse matrix for every finite corner simple
function, zero off its finite spatial set. No approximation is used here. -/
def coreSimpleOfCorner (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    CoreSimpleFn (Γ:=Γ) D:=SimpleFunc.piecewise {x:D|x.val∈E} (measurable_subtype_coe hE)
      (q.map (fun a=>matrixToCore F (fun i j=>a (i,j)))) 0

lemma coreSimpleOfCorner_apply (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ))(x:D):
    coreSimpleOfCorner D E hE F q x=if x.val∈E then matrixToCore F (fun i j=>q x (i,j)) else 0:=by
  simp [coreSimpleOfCorner,SimpleFunc.coe_piecewise,Set.indicator_apply]

include hD in
lemma coreSimpleOfCorner_finite (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)
    (F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    orbitDomainMeasure D {x:D|coreSimpleOfCorner D E hE F q x≠0}<∞:=by
  have hsub:{x:D|coreSimpleOfCorner D E hE F q x≠0}⊆{x:D|x.val∈E}:=by
    intro x hx
    by_contra hn
    exact hx (by rw [coreSimpleOfCorner_apply D E hE F q x,if_neg (show x.val∉E from hn)])
  have hμ:orbitDomainMeasure D {x:D|x.val∈E}≤volume E:=by
    unfold orbitDomainMeasure
    change (Measure.comap ((↑):D→RealMat d) volume) (((↑):D→RealMat d) ⁻¹' E)≤volume E
    rw [Measure.comap_apply ((↑):D→RealMat d) Subtype.val_injective
      (fun s hs=>(MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr hs) (volume:Measure (RealMat d)) (measurable_subtype_coe hE)]
    apply measure_mono
    rintro _ ⟨x,hx,rfl⟩;exact hx
  exact ((measure_mono hsub).trans hμ).trans_lt hEf

lemma coreSimpleOfCorner_labels (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    simpleCoeffLabels D (coreSimpleOfCorner D E hE F q)⊆F.product F:=by
  intro z hz
  obtain ⟨a,ha,hz'⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨x,rfl⟩:=SimpleFunc.mem_range.mp ha
  rw [coreSimpleOfCorner_apply] at hz'
  by_cases hx:x.val∈E
  · rw [if_pos hx] at hz'
    exact Finsupp.support_onFinset_subset hz'
  · rw [if_neg hx] at hz'
    simp at hz'

/-- The sparse-function linear map agrees exactly with the previous genuine
spatial simple-block operator, including on all canonical exhausting cells. -/
theorem coreSimpleOfCorner_operator (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)(q:SimpleFunc D (F×F→ℂ)):
    coreSimpleOp D hD (coreSimpleOfCorner D E hE F q)=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F))
      (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q) (fun k=>fun i j=>k.val (i,j)) :=by
  let r:=coreSimpleOfCorner D E hE F q
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  have hco (i j:F)(x:D):r x (i.val,j.val)=simpleCornerEntry D E q i j x:=by
    unfold r
    rw [coreSimpleOfCorner_apply D E hE F q x]
    by_cases hx:x.val∈E
    · rw [if_pos hx,simpleCornerEntry,if_pos hx,matrixToCore_on]
    · simp [hx,simpleCornerEntry]
  let C:=∑ z∈F.product F,simpleCoeffBound D r z
  have hC:0≤C:=Finset.sum_nonneg (fun z _=>simpleCoeffBound_nonneg D r z)
  have hb (i j:F)(x:D):‖simpleCornerEntry D E q i j x‖≤C:=by
    rw [←hco i j x]
    exact (simpleCoeffBound_valid D r (i.val,j.val) x).trans
      (Finset.single_le_sum (fun z _=>simpleCoeffBound_nonneg D r z) (Finset.mem_product.mpr ⟨i.property,j.property⟩))
  have hEq (i j:F):simpleCoeffUnit D hD r (i.val,j.val)=orbitMatrixUnit D hD (simpleCornerEntry D E q i j)
      (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j):=by
    ext f
    filter_upwards [simpleCoeffUnit_ae D hD r (i.val,j.val) f,
      orbitMatrixUnit_ae D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j) f] with x h1 h2
    change simpleCoeffUnit D hD r (i.val,j.val) f x=orbitMatrixUnit D hD _ _ _ _ _ _ f x
    rw [h1,h2,hco]
    rfl
  change coreSimpleOp D hD r=_
  rw [coreSimpleOp_sum_on D hD r (F.product F) (coreSimpleOfCorner_labels D E hE F q),
    simpleCornerBlock_eq_weighted D hD E hE q ι hC hb]
  calc
    _=∑ t∈F,∑ s∈F,simpleCoeffUnit D hD r (t,s):=Finset.sum_product F F _
    _=∑ i:F,∑ j:F,simpleCoeffUnit D hD r (i.val,j.val):=by
      rw [←Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_attach]
      simp
    _=_:=by simp_rw [hEq]

/-- The linear range of true sparse finite simple fields is dense in the
actual bounded finite-trace Lp core. -/
theorem traceSimpleRange_dense (p:ℝ)[Fact (1≤p)]:Dense ((↑(TraceSimpleRange (Γ:=Γ) D hD p)):Set (ActualTraceLpCore (Γ:=Γ) D hD p)):=by
  apply Metric.dense_iff.mpr
  intro T ε hε
  obtain ⟨n,q,_,hclose⟩:=actual_simple_trace_dense D hD T.val T.property.1 (Fact.out:(1:ℝ)≤p) T.property.2 hε
  let r:FiniteCoreSimple (Γ:=Γ) D:=⟨coreSimpleOfCorner D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionLabels (Γ:=Γ) n) q,coreSimpleOfCorner_finite D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) _ q⟩
  let U:=coreSimpleTraceMap D hD p r
  refine ⟨U,?_ ,⟨r,rfl⟩⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  change actualTracePNorm D hD p (T.val-coreSimpleOp D hD r.val)<ε
  unfold r
  rw [coreSimpleOfCorner_operator]
  exact hclose

end
end R407
