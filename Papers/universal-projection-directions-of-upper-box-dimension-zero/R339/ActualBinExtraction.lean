import R339.ActualBadEvents
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma real_measure_le_of_subset {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]{S T:Set (Param D)}(h:S⊆T):
    (σ S).toReal≤(σ T).toReal:=ENNReal.toReal_mono (measure_ne_top σ T) (measure_mono h)
lemma actual_bad_subset_bin_events {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j J:ℕ)(hJ:0<J)(u threshold loss:ℝ)(hth:0≤threshold)
    (hLoss:(sourceCells (k+m) j).card*dyScale J≤ loss):
    badProjectionEvent σ (dyScale j) u threshold⊆
      ⋃v∈Finset.range J,binEvent σ j v u ((threshold-loss)/(J:ℝ)):=by
  intro θ hθ
  obtain ⟨F,hF,hCapture⟩:=hθ
  let P:=sourceCells (k+m) j
  let w:Lattice (k+m)→ℝ:=fun p=>(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal
  let a:=sourceMass σ j
  have hm:∀p∈P,0≤ w p∧w p≤ a p∧a p≤ 1:=by
    intro p hp
    exact ⟨ENNReal.toReal_nonneg,real_measure_le_of_subset σ Set.inter_subset_right,
      by unfold a sourceMass;simpa using real_measure_le_of_subset σ (subset_univ (gridCell (dyScale j) p))⟩
  have hC:threshold≤∑p∈P,w p:=by
    have H:=ENNReal.toReal_mono (measure_ne_top σ _) hCapture
    rw [ENNReal.toReal_ofReal hth,source_capture_total σ hσ j θ F] at H
    exact H
  obtain ⟨v,hv,hbin⟩:=actual_mass_bin_pigeonhole P a w J hm hJ
  have hPos:0<(J:ℝ):=by exact_mod_cast hJ
  have hC':(threshold-loss)/(J:ℝ)≤∑p∈massBin P a v,w p:=
    (div_le_div_of_nonneg_right (sub_le_sub hC hLoss) hPos.le).trans hbin
  refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_range.mpr hv,?_⟩⟩
  refine ⟨F,hF,?_⟩
  change (threshold-loss)/(J:ℝ)≤(σ (captured (dyScale j) θ F∩gridUnion (dyScale j) (sourceBin σ j v))).toReal
  rw [captured_mass_sum]
  exact hC'

lemma positive_mass_center_unit {d j:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0)(p:Lattice d)(hp:0<σ (gridCell (dyScale j) p)):
    gridCenter (dyScale j) p∈unitCube d:=by
  have hMass:0<σ (gridCell (dyScale j) p∩unitCube d):=by rwa [measure_inter_conull hσ]
  have hN:(gridCell (dyScale j) p∩unitCube d).Nonempty:=nonempty_of_measure_ne_zero hMass.ne'
  obtain ⟨x,hx,hxu⟩:=hN
  have hδ:=dyScale_pos j
  intro i
  refine ⟨?_ ,(hx i).1.trans (hxu i).2⟩
  change 0≤(p i:ℝ)*dyScale j
  apply mul_nonneg _ hδ.le
  by_contra! h
  have hZ:p i<0:=by exact_mod_cast h
  have h1:((p i:ℝ)+1)≤0:=by exact_mod_cast (show p i+1≤0 by omega)
  exact (not_lt_of_ge (hxu i).1) ((hx i).2.trans_le (mul_nonpos_of_nonpos_of_nonneg h1 hδ.le))

def selectedCapturedCells {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)
    (θ:Param (k*m))(F:Finset (Lattice k)):Finset (Lattice (k+m)):=
    (sourceBin σ j v).filter fun p=>0<σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)
def centersOf {d:ℕ}(δ:ℝ)(Q:Finset (Lattice d)):Finset (Param d):=Q.image (gridCenter δ)
lemma centersOf_card {d:ℕ}{δ:ℝ}(hδ:0<δ)(Q:Finset (Lattice d)):
    (centersOf δ Q).card=Q.card:=Finset.card_image_of_injective _ (gridCenter_injective hδ)
lemma centersOf_separated {d:ℕ}{δ:ℝ}(hδ:0<δ)(Q:Finset (Lattice d)):
    ∀x∈centersOf δ Q,∀y∈centersOf δ Q,x≠y→δ≤ dist x y:=by
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  exact gridCenter_dist hδ (fun he=>h (congrArg _ he))
lemma source_bin_centers_unit {d:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0)(j v:ℕ):∀x∈centersOf (dyScale j) (sourceBin σ j v),x∈unitCube d:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hm:= (massBin_mem.mp hp).2.1
  have hreal:0<(σ (gridCell (dyScale j) p)).toReal:=(dyScale_pos (v+1)).trans hm
  exact positive_mass_center_unit σ hσ p (ENNReal.toReal_pos_iff.mp hreal).1

lemma actual_bin_capture_counts {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j v:ℕ)(θ:Param (k*m))(F:Finset (Lattice k)):
    let a:=dyScale (v+1)
    let P:=sourceBin σ j v
    let Q:=selectedCapturedCells σ j v θ F
    capturedMassInBin σ j v θ F≤ 2*a*(Q.card:ℝ) ∧ a*(P.card:ℝ)≤ 1:=by
  dsimp only
  let P:=sourceCells (k+m) j
  let w:Lattice (k+m)→ℝ:=fun p=>(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal
  let a:=sourceMass σ j
  have hm:∀p∈P,0≤ w p∧w p≤ a p∧a p≤ 1:=by
    intro p hp
    exact ⟨ENNReal.toReal_nonneg,real_measure_le_of_subset σ Set.inter_subset_right,
      by unfold a sourceMass;simpa using real_measure_le_of_subset σ (subset_univ (gridCell (dyScale j) p))⟩
  have hTotal:∑p∈P,a p≤ 1:=by
    unfold P a sourceMass
    rw [←ENNReal.toReal_sum (fun _ _=>measure_ne_top σ _),sourceCells_mass_sum σ hσ,ENNReal.toReal_one]
  have H:=actual_mass_bin_subset P a w v hm hTotal
  dsimp only at H
  have hEq:(massBin P a v).filter (fun p=>0<w p)=selectedCapturedCells σ j v θ F:=by
    ext p
    simp only [Finset.mem_filter,selectedCapturedCells]
    unfold P a w sourceBin
    rw [ENNReal.toReal_pos_iff]
    simp
  rw [hEq] at H
  unfold capturedMassInBin
  rw [captured_mass_sum]
  exact H
end
end R339.Actual
