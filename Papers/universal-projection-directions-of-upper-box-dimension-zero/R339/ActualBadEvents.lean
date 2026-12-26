import R339.ActualMassBins
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def projectionCoverCount {D:ℕ}(δ:ℝ)(P:Finset (Param D)):ℕ:=(P.image (gridIndex δ)).card

def captured {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(F:Finset (Lattice k)):Set (Param (k+m)):=
    coordinateProjection θ ⁻¹'gridUnion δ F

lemma captured_measurable {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(F:Finset (Lattice k)):
    MeasurableSet (captured δ θ F):=
    (gridUnion_measurable δ F).preimage (coordinateProjection_lipschitz θ).choose_spec.continuous.measurable

lemma captured_mass_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (δ:ℝ)(F:Finset (Lattice k))(C:Set (Param (k+m)))(hC:MeasurableSet C):
    Measurable (fun θ:Param (k*m)=>σ (captured δ θ F∩C)):=by
  let E:Set (Param (k*m)×Param (k+m)):=
    ((fun p=>coordinateProjection p.1 p.2) ⁻¹' gridUnion δ F)∩Prod.snd ⁻¹' C
  have hE:MeasurableSet E:=((gridUnion_measurable δ F).preimage
    (coordinateProjection_joint_continuous k m).measurable).inter (hC.preimage measurable_snd)
  exact measurable_measure_prodMk_left (ν:=σ) hE

def badProjectionEvent {k m:ℕ}(σ:Measure (Param (k+m)))(δ u threshold:ℝ):Set (Param (k*m)):=
    {θ|∃ F:Finset (Lattice k),(F.card:ℝ)≤ δ^(-u) ∧ ENNReal.ofReal threshold≤ σ (captured δ θ F)}

lemma badProjectionEvent_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (δ u threshold:ℝ):MeasurableSet (badProjectionEvent σ δ u threshold):=by
  let E:Finset (Lattice k)→Set (Param (k*m)):=fun F=>if (F.card:ℝ)≤ δ^(-u) then
    {θ|ENNReal.ofReal threshold≤ σ (captured δ θ F)} else ∅
  have he:badProjectionEvent σ δ u threshold=⋃ F:Finset (Lattice k),E F:=by
    ext θ
    simp [badProjectionEvent,E,Set.mem_iUnion,apply_ite]
  rw [he]
  apply MeasurableSet.iUnion fun F=>?_
  by_cases h:(F.card:ℝ)≤ δ^(-u)
  · simp only [E,h,if_true]
    exact measurableSet_le measurable_const (by simpa using captured_mass_measurable σ δ F Set.univ MeasurableSet.univ)
  · simp [E,h]

def sourceCells (d j:ℕ):Finset (Lattice d):=latticeBox d ((2:ℤ)^j)
lemma sourceCells_cover {d j:ℕ}:unitCube d⊆gridUnion (dyScale j) (sourceCells d j):=by
  intro x hx
  let u:=gridIndex (dyScale j) x
  have hδ:=dyScale_pos j
  have hu:u∈sourceCells d j:=by
    apply gridIndex_mem_box hδ (by positivity)
    intro i
    have H:|x i|≤1:=by rw [abs_of_nonneg (hx i).1];exact (hx i).2
    convert H using 1
    unfold dyScale
    push_cast
    rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,(gridCell_iff hδ x u).mpr rfl⟩⟩
lemma sourceCells_card (d j:ℕ):(sourceCells d j).card≤3^d*(2^j)^d:=by
  rw [sourceCells,latticeBox_card (by positivity)]
  have hZ:((2*(2:ℤ)^j+1).toNat)=(2*(2:ℕ)^j+1):=by
    exact_mod_cast (Int.toNat_of_nonneg (show 0≤2*(2:ℤ)^j+1 by positivity))
  rw [hZ,←mul_pow]
  have H:1≤(2:ℕ)^j:=Nat.one_le_pow _ _ (by norm_num)
  exact Nat.pow_le_pow_left (by omega) _
lemma sourceCells_mass_sum {d j:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0):
    ∑p∈sourceCells d j,σ (gridCell (dyScale j) p)=1:=by
  rw [←gridUnion_measure σ (dyScale_pos j)]
  have h:σ (unitCube d)=1:=by
    simpa using (measure_inter_conull (μ:=σ) (s:=Set.univ) hσ)
  exact le_antisymm (by simpa using measure_mono (μ:=σ) (subset_univ (gridUnion (dyScale j) (sourceCells d j))))
    (h.symm ▸ measure_mono sourceCells_cover)

def sourceMass {d:ℕ}(σ:Measure (Param d))(j:ℕ)(p:Lattice d):ℝ:=(σ (gridCell (dyScale j) p)).toReal
def sourceBin {d:ℕ}(σ:Measure (Param d))(j v:ℕ):Finset (Lattice d):=massBin (sourceCells d j) (sourceMass σ j) v

def capturedMassInBin {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)
    (θ:Param (k*m))(F:Finset (Lattice k)):ℝ:=
    (σ (captured (dyScale j) θ F∩gridUnion (dyScale j) (sourceBin σ j v))).toReal

def binEvent {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)(u threshold:ℝ):Set (Param (k*m)):=
    {θ|∃ F:Finset (Lattice k),(F.card:ℝ)≤(dyScale j)^(-u) ∧ threshold≤ capturedMassInBin σ j v θ F}

lemma binEvent_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (j v:ℕ)(u threshold:ℝ):MeasurableSet (binEvent σ j v u threshold):=by
  let E:Finset (Lattice k)→Set (Param (k*m)):=fun F=>if (F.card:ℝ)≤(dyScale j)^(-u) then
    {θ|threshold≤ capturedMassInBin σ j v θ F} else ∅
  have he:binEvent σ j v u threshold=⋃ F:Finset (Lattice k),E F:=by
    ext θ
    simp [binEvent,E,Set.mem_iUnion,apply_ite]
  rw [he]
  apply MeasurableSet.iUnion fun F=>?_
  by_cases h:(F.card:ℝ)≤(dyScale j)^(-u)
  · simp only [E,h,if_true]
    exact measurableSet_le measurable_const ((captured_mass_measurable σ (dyScale j) F
      (gridUnion _ (sourceBin σ j v)) (gridUnion_measurable _ _)).ennreal_toReal)
  · simp [E,h]

lemma captured_mass_sum {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ](j:ℕ)
    (Q:Finset (Lattice (k+m)))(θ:Param (k*m))(F:Finset (Lattice k)):
    (σ (captured (dyScale j) θ F∩gridUnion (dyScale j) Q)).toReal=
      ∑p∈Q,(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal:=by
  unfold gridUnion
  rw [Set.inter_iUnion]
  simp_rw [Set.inter_iUnion]
  rw [measure_biUnion_finset (fun u hu v hv hne=>Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    (gridCell_disjoint (dyScale_pos j) hne)) (fun u _=>(captured_measurable _ _ _).inter (gridCell_measurable _ _))]
  exact ENNReal.toReal_sum (fun p _=>measure_ne_top σ _)

lemma source_capture_total {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j:ℕ)(θ:Param (k*m))(F:Finset (Lattice k)):
    (σ (captured (dyScale j) θ F)).toReal=
      ∑p∈sourceCells (k+m) j,(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal:=by
  have hFull:σ (gridUnion (dyScale j) (sourceCells (k+m) j))ᶜ=0:=
    measure_mono_null (compl_subset_compl.mpr sourceCells_cover) hσ
  rw [←measure_inter_conull (s:=captured (dyScale j) θ F) hFull,captured_mass_sum]
end
end R339.Actual
