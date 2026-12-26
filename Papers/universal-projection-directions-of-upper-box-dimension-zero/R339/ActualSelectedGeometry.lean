import R339.ActualBinExtraction
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

lemma real_source_bin_count_ball {d:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ](j v:ℕ)
    (t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)
    (hFrost:∀x:Param d,∀r:ℝ,0<r→σ (ball x r)≤ C*ENNReal.ofReal (r^(t:ℝ)))
    (y:Param d){r:ℝ}(hr:dyScale j≤ r):
    (dyScale (v+1))*(((centersOf (dyScale j) (sourceBin σ j v)).filter fun p=>p∈ball y r).card:ℝ)
      ≤ C.toReal*(2*r)^(t:ℝ):=by
  let P:=sourceBin σ j v
  let Q:=P.filter fun p=>gridCenter (dyScale j) p∈ball y r
  let a:=dyScale (v+1)
  have hδ:=dyScale_pos j
  have hr':0<r:=hδ.trans_le hr
  have hEq:(centersOf (dyScale j) P).filter (fun p=>p∈ball y r)=centersOf (dyScale j) Q:=by
    ext p
    simp only [centersOf,Finset.mem_filter,Finset.mem_image,Q]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hball⟩
      exact ⟨u,⟨hu,hball⟩,rfl⟩
    · rintro ⟨u,⟨hu,hball⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hball⟩
  have hSub:gridUnion (dyScale j) Q⊆ball y (2*r):=by
    intro x hx
    obtain ⟨p,hp⟩:=mem_iUnion.mp hx
    obtain ⟨hpQ,hpx⟩:=mem_iUnion.mp hp
    have H1:=grid_dist_center hδ hpx
    have H2:dist (gridCenter (dyScale j) p) y<r:=(Finset.mem_filter.mp hpQ).2
    have H:=dist_triangle x (gridCenter (dyScale j) p) y
    exact show dist x y<2*r by linarith
  have hL:a*(Q.card:ℝ)≤(σ (gridUnion (dyScale j) Q)).toReal:=by
    rw [gridUnion_measure σ hδ,ENNReal.toReal_sum (fun _ _=>measure_ne_top σ _)]
    calc
      _=∑p∈Q,a:=by simp [nsmul_eq_mul];ring
      _≤_:=Finset.sum_le_sum fun p hp=>(massBin_mem.mp (Finset.mem_filter.mp hp).1).2.1.le
  have hB:=ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hFrost y (2*r) (by positivity))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hB
  change a*(((centersOf (dyScale j) P).filter (fun p=>p∈ball y r)).card:ℝ)≤_
  rw [hEq,centersOf_card hδ]
  exact hL.trans ((real_measure_le_of_subset σ hSub).trans hB)

def gridNeighbors {d:ℕ}(R:ℤ)(u:Lattice d):Finset (Lattice d):=
    (latticeBox d R).image (fun v=>u+v)
lemma gridNeighbors_mem {d:ℕ}{R:ℤ}{u v:Lattice d}(h:∀i,|v i-u i|≤ R):
    v∈gridNeighbors R u:=by
  refine Finset.mem_image.mpr ⟨v-u,latticeBox_mem.mpr (fun i=>abs_le.mp (h i)),?_⟩
  exact add_sub_cancel _ _
lemma gridNeighbors_card {d:ℕ}{R:ℤ}(hR:0≤ R)(u:Lattice d):
    (gridNeighbors R u).card=(2*R+1).toNat^d:=by
  rw [gridNeighbors,Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),latticeBox_card hR]
def gridExpand {d:ℕ}(R:ℤ)(F:Finset (Lattice d)):Finset (Lattice d):=F.biUnion (gridNeighbors R)
lemma gridExpand_card {d:ℕ}{R:ℤ}(hR:0≤ R)(F:Finset (Lattice d)):
    (gridExpand R F).card≤ F.card*(2*R+1).toNat^d:=by
  unfold gridExpand
  refine Finset.card_biUnion_le.trans_eq ?_
  simp [gridNeighbors_card hR]

lemma actual_projected_selected_bound {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j v:ℕ)(θ:Param (k*m))(hθ:θ∈unitCube (k*m))
    (F:Finset (Lattice k)):
    projectionCoverCount (dyScale j) ((centersOf (dyScale j) (selectedCapturedCells σ j v θ F)).image
      (coordinateProjection θ))≤ F.card*(2*(m+2)+1)^k:=by
  let δ:=dyScale j
  let Q:=selectedCapturedCells σ j v θ F
  let P:=centersOf δ Q
  have hδ:=dyScale_pos j
  have hSub:((P.image (coordinateProjection θ)).image (gridIndex δ))⊆gridExpand (m+2:ℤ) F:=by
    intro u hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    have hMass:0<σ ((captured δ θ F∩gridCell δ p)∩unitCube (k+m)):=by
      rw [measure_inter_conull hσ]
      exact (Finset.mem_filter.mp hp).2
    obtain ⟨z,⟨hzF,hzP⟩,hzU⟩:=nonempty_of_measure_ne_zero hMass.ne'
    have hDist:=coordinateProjection_dist_input hθ (gridCenter δ p) z
    have hD:dist (gridCenter δ p) z≤ δ:=by rw [dist_comm];exact grid_dist_center hδ hzP
    have hClose:dist (coordinateProjection θ (gridCenter δ p)) (coordinateProjection θ z)≤((m+1:ℕ):ℝ)*δ:=by
      push_cast
      exact hDist.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    obtain ⟨w,hw⟩:=mem_iUnion.mp hzF
    obtain ⟨hwF,hwcell⟩:=mem_iUnion.mp hw
    have hwEq: gridIndex δ (coordinateProjection θ z)=w:=(gridCell_iff hδ _ _).mp hwcell
    have H:=gridIndex_near hδ _ _ (m+1) hClose
    rw [hwEq] at H
    have hN:gridIndex δ (coordinateProjection θ (gridCenter δ p))∈gridNeighbors (m+2:ℤ) w:=by
      apply gridNeighbors_mem
      intro i
      exact_mod_cast H i
    exact Finset.mem_biUnion.mpr ⟨w,hwF,hN⟩
  have hC:= (Finset.card_le_card hSub).trans (gridExpand_card (show (0:ℤ)≤(m:ℤ)+2 by positivity) F)
  change projectionCoverCount δ (P.image (coordinateProjection θ))≤_
  unfold projectionCoverCount
  convert hC using 2
end
end R339.Actual
