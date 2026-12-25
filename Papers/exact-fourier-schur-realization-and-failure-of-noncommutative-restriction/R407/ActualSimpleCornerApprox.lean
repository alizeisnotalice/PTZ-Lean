import R407.ActualSimpleUniformApprox
import R407.ActualSimpleBlockP
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E) (hEf:volume E<∞)
variable {I:Type*}[Fintype I]

def simpleCornerCell (q:SimpleFunc D (I×I→ℂ))(k:q.range):Set (RealMat d) :=
  ((↑):D→RealMat d) '' {x:D|x.val∈E∧q x=k.val}

lemma simpleCornerCell_mem (q:SimpleFunc D (I×I→ℂ))(k:q.range)(x:D):
    x.val∈simpleCornerCell D E q k↔x.val∈E∧q x=k.val := by
  unfold simpleCornerCell
  constructor
  · rintro ⟨y,hy,he⟩
    cases Subtype.ext he
    exact hy
  · exact fun h=>⟨x,h,rfl⟩

include hD hE in
lemma simpleCornerCell_measurable (q:SimpleFunc D (I×I→ℂ))(k:q.range):
    MeasurableSet (simpleCornerCell D E q k) :=
  (MeasurableEmbedding.subtype_coe hD).measurableSet_image.mpr
    ((measurable_subtype_coe hE).inter (measurableSet_eq_fun q.measurable measurable_const))

lemma simpleCornerCell_sub (q:SimpleFunc D (I×I→ℂ))(k:q.range):
    simpleCornerCell D E q k⊆D∩E := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx.1⟩

lemma simpleCornerCell_disjoint (q:SimpleFunc D (I×I→ℂ)):
    Pairwise (fun a b:q.range=>Disjoint (simpleCornerCell D E q a) (simpleCornerCell D E q b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro x ⟨y,hy,rfl⟩ hz
  have he: y.val∈E∧q y=b.val:=(simpleCornerCell_mem D E q b y).mp hz
  exact hab (Subtype.ext (hy.2.symm.trans he.2))

def simpleCornerEntry (q:SimpleFunc D (I×I→ℂ))(i j:I)(x:D):ℂ :=
  if x.val∈E then q x (i,j) else 0

include hE in
lemma simpleCornerEntry_measurable (q:SimpleFunc D (I×I→ℂ))(i j:I):
    Measurable (simpleCornerEntry D E q i j):=
  Measurable.ite (measurable_subtype_coe hE)
    ((measurable_pi_apply (i,j)).comp q.measurable) measurable_const

lemma simpleCornerEntry_as_units (q:SimpleFunc D (I×I→ℂ))(ι:I↪Γ)(i j:I)
    {C:ℝ}(hC:0≤C)(hB:∀x,‖simpleCornerEntry D E q i j x‖≤C):
    orbitMatrixUnit D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j)
      hC hB (ι i) (ι j)=
      ∑k:q.range,k.val (i,j) • localizedMatrixUnit D hD (simpleCornerCell D E q k)
        (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j) := by
  ext f
  let U(k:q.range):=localizedMatrixUnit D hD (simpleCornerCell D E q k)
    (simpleCornerCell_measurable D hD E hE q k) (ι i) (ι j)
  let L(k:q.range):=k.val (i,j) • U k
  have hU(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,U k f p=
      if p.1.1.val∈simpleCornerCell D E q k∧p.1.2=ι i then f ((p.1.1,ι j),p.2) else 0 :=
    localizedMatrixUnit_ae D hD _ _ _ _ f
  have hL(k:q.range):∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,L k f p=k.val (i,j)*U k f p:=
    Lp.coeFn_smul _ _
  filter_upwards [orbitMatrixUnit_ae D hD (simpleCornerEntry D E q i j) (simpleCornerEntry_measurable D E hE q i j)
    hC hB (ι i) (ι j) f,orbitOp_sum_ae D Finset.univ L f,
    ae_all_iff.mpr hL,ae_all_iff.mpr hU] with p h1 h2 h3 h4
  change orbitMatrixUnit D hD _ _ _ _ _ _ f p=((∑k:q.range,L k) f) p
  rw [h1,h2]
  simp_rw [h3,h4,simpleCornerCell_mem D E q]
  by_cases hx:p.1.1.val∈E
  · by_cases ht:p.1.2=ι i
    · simp only [hx,ht,true_and,and_true,if_pos,simpleCornerEntry]
      let k:q.range:=⟨q p.1.1,q.mem_range_self p.1.1⟩
      rw [Finset.sum_eq_single k]
      · simp [k,simpleCornerEntry,hx]
      · intro b hb hne
        have he:q p.1.1≠b.val:=fun h=>hne (Subtype.ext h.symm)
        simp [he]
      · simp
    · simp [ht]
  · simp [hx,simpleCornerEntry]

lemma simpleCornerBlock_eq_weighted (q:SimpleFunc D (I×I→ℂ))(ι:I↪Γ)
    {C:ℝ}(hC:0≤C)(hb:∀i j x,‖simpleCornerEntry D E q i j x‖≤C):
    simpleBlockOp D hD ι (simpleCornerCell D E q) (simpleCornerCell_measurable D hD E hE q)
      (fun k=>fun i j=>k.val (i,j))=
      ∑i:I,∑j:I,orbitMatrixUnit D hD (simpleCornerEntry D E q i j)
        (simpleCornerEntry_measurable D E hE q i j) hC (hb i j) (ι i) (ι j) := by
  simp_rw [simpleCornerEntry_as_units D hD E hE q ι _ _ hC (hb _ _)]
  unfold simpleBlockOp finiteBlockOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]

include hEf in
/-- Arbitrary finite spatial corners of genuine bounded VN operators can
be approximated in actual operator norm by finite true simple matrix
fields on disjoint finite measure cells contained in E. -/
theorem actual_finiteCorner_uniform_simple (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (F:Finset Γ) {δ:ℝ}(hδ:0<δ):
    ∃q:SimpleFunc D (F×F→ℂ),
      ‖finiteOrbitProjection D E hE F*T*finiteOrbitProjection D E hE F-
        simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F)) (simpleCornerCell D E q)
          (simpleCornerCell_measurable D hD E hE q) (fun k=>fun i j=>k.val (i,j))‖≤δ := by
  let ι:F↪Γ:=Function.Embedding.subtype (fun x=>x∈F)
  let a(i j:F):D→ℂ:=boundedLocalEntry D hD E hE hEf T i.val j.val
  let f:D→(F×F→ℂ):=fun x z=>a z.1 z.2 x
  have hf:Measurable f:=measurable_pi_lambda _ (fun z=>boundedLocalEntry_measurable D hD E hE hEf T z.1.val z.2.val)
  have hfC:∀x,‖f x‖≤‖T‖:=fun x=>(pi_norm_le_iff_of_nonneg (norm_nonneg T)).mpr
    (fun z=>boundedLocalEntry_bound D hD E hE hEf T z.1.val z.2.val x)
  let ε:=δ/((Fintype.card F:ℝ)^2+1)
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨q,hq⟩:=bounded_measurable_uniform_simple f hf hfC hε
  let b(i j:F):D→ℂ:=simpleCornerEntry D E q i j
  have hAB(i j:F)(x:D):‖a i j x-b i j x‖≤ε:=by
    by_cases hx:x.val∈E
    · change ‖a i j x-(if x.val∈E then q x (i,j) else 0)‖≤ε
      rw [if_pos hx,←norm_sub_rev]
      exact (norm_le_pi_norm (q x-f x) (i,j)).trans (hq x).le
    · simp [a,b,simpleCornerEntry,boundedLocalEntry,hx,hε.le]
  have hB(i j:F)(x:D):‖b i j x‖≤‖T‖+ε:=by
    have ha:=boundedLocalEntry_bound D hD E hE hEf T i.val j.val x
    change ‖a i j x‖≤‖T‖ at ha
    have hb:=norm_sub_le (b i j x) (a i j x)
    have hsub:‖b i j x-a i j x‖≤ε:=by rw [norm_sub_rev];exact hAB i j x
    have he: b i j x=(b i j x-a i j x)+a i j x:=by ring
    rw [he]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨q,?_⟩
  rw [actual_finiteCorner_weighted_representation D hD E hE hEf T hT F,
    simpleCornerBlock_eq_weighted D hD E hE q ι (add_nonneg (norm_nonneg T) hε.le) hB]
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
    (fun i j=>simpleCornerEntry_measurable D E hE q _ _)
    (norm_nonneg T) (add_nonneg (norm_nonneg T) hε.le) hε.le
    (fun i j x=>boundedLocalEntry_bound D hD E hE hEf T _ _ _) hB hAB).trans
  unfold ε
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith
end
end R407
