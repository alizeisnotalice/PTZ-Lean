import R339.ActualMeasureTransfer
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
abbrev Lattice(D:ℕ):=Fin D→ℤ

def gridIndex {D:ℕ}(δ:ℝ)(x:Param D):Lattice D:=fun i=>⌊x i/δ⌋
def gridCenter {D:ℕ}(δ:ℝ)(u:Lattice D):Param D:=fun i=>(u i:ℝ)*δ
def gridCell {D:ℕ}(δ:ℝ)(u:Lattice D):Set (Param D):={x|∀i,(u i:ℝ)*δ≤x i∧x i<((u i:ℝ)+1)*δ}
lemma gridCell_iff {D:ℕ}{δ:ℝ}(hδ:0<δ)(x:Param D)(u:Lattice D):
    x∈gridCell δ u↔gridIndex δ x=u:=by
  constructor
  · intro h
    funext i
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (h i).1,(div_lt_iff₀ hδ).mpr (h i).2⟩
  · intro h i
    have hi:=Int.floor_eq_iff.mp (congrFun h i)
    exact ⟨(le_div_iff₀ hδ).mp hi.1,(div_lt_iff₀ hδ).mp hi.2⟩
lemma gridCell_measurable {D:ℕ}(δ:ℝ)(u:Lattice D):MeasurableSet (gridCell δ u):=by
  have H:gridCell δ u=⋂i:Fin D,{x|(u i:ℝ)*δ≤x i∧x i<((u i:ℝ)+1)*δ}:=by ext x;simp [gridCell]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const)
lemma gridCell_disjoint {D:ℕ}{δ:ℝ}(hδ:0<δ){u v:Lattice D}(h:u≠v):Disjoint (gridCell δ u) (gridCell δ v):=by
  rw [Set.disjoint_left]
  exact fun x hx hy=>h (((gridCell_iff hδ x u).mp hx).symm.trans ((gridCell_iff hδ x v).mp hy))
lemma grid_dist_center {D:ℕ}{δ:ℝ}(hδ:0<δ){x:Param D}{u:Lattice D}(hx:x∈gridCell δ u):
    dist x (gridCenter δ u)≤δ:=by
  apply (dist_pi_le_iff hδ.le).mpr
  intro i
  rw [Real.dist_eq,gridCenter,abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
  have H:=(hx i).2
  linarith
lemma gridCenter_dist {D:ℕ}{δ:ℝ}(hδ:0<δ){u v:Lattice D}(h:u≠v):
    δ≤dist (gridCenter δ u) (gridCenter δ v):=by
  obtain ⟨i,hi⟩:∃i:Fin D,u i≠v i:=Function.ne_iff.mp h
  have h1:1≤|(u i:ℝ)-(v i:ℝ)|:=by
    have hZ:1≤|u i-v i|:=Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast hZ
  have hL:=dist_le_pi_dist (gridCenter δ u) (gridCenter δ v) i
  rw [gridCenter,gridCenter,Real.dist_eq,←sub_mul,abs_mul,abs_of_pos hδ] at hL
  exact (show δ≤|(u i:ℝ)-(v i:ℝ)| *δ by nlinarith).trans hL
lemma gridCenter_injective {D:ℕ}{δ:ℝ}(hδ:0<δ):Function.Injective (gridCenter (D:=D) δ):=by
  intro u v h
  by_contra ne
  have H:=gridCenter_dist hδ ne
  rw [h,dist_self] at H
  linarith
-- Definition through Fintype.fromFinite is unnecessary; actual
-- finitely many lattice tuples are the image of the finite interval product.
def latticeBox (D:ℕ)(R:ℤ):Finset (Lattice D):=
  Finset.univ.image (fun u:Fin D→↥(Finset.Icc (-R) R)=>fun i=>(u i).val)
lemma latticeBox_mem {D:ℕ}{R:ℤ}{u:Lattice D}:u∈latticeBox D R↔∀i,-R≤u i∧u i≤R:=by
  constructor
  · intro h i
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_Icc.mp (v i).property
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨u i,Finset.mem_Icc.mpr (h i)⟩,Finset.mem_univ _,rfl⟩
lemma latticeBox_card {D:ℕ}{R:ℤ}(hR:0≤R):
    (latticeBox D R).card=(2*R+1).toNat^D:=by
  unfold latticeBox
  rw [Finset.card_image_of_injective _ (fun u v h=>funext fun i=>Subtype.ext (congrFun h i))]
  simp [Fintype.card_fun,Int.card_Icc]
  congr 1
  ring_nf
lemma gridIndex_mem_box {D:ℕ}{δ:ℝ}(hδ:0<δ){x:Param D}{R:ℤ}(hR:0≤R)
    (hx:∀i,|x i|≤(R:ℝ)*δ):
    gridIndex δ x∈latticeBox D R:=by
  apply latticeBox_mem.mpr
  intro i
  have h:=abs_le.mp (hx i)
  change -R≤⌊x i/δ⌋∧⌊x i/δ⌋≤R
  exact ⟨Int.le_floor.mpr (by push_cast;apply (le_div_iff₀ hδ).mpr;linarith),
      Int.floor_le_iff.mpr (by linarith [(div_le_iff₀ hδ).mpr h.2])⟩

def gridUnion {D:ℕ}(δ:ℝ)(F:Finset (Lattice D)):Set (Param D):=⋃u∈F,gridCell δ u
lemma gridUnion_measurable {D:ℕ}(δ:ℝ)(F:Finset (Lattice D)):MeasurableSet (gridUnion δ F):=
  MeasurableSet.biUnion F.countable_toSet fun u _=>gridCell_measurable _ _
lemma gridUnion_measure {D:ℕ}(σ:Measure (Param D)){δ:ℝ}(hδ:0<δ)(F:Finset (Lattice D)):
    σ (gridUnion δ F)=∑u∈F,σ (gridCell δ u):=
    measure_biUnion_finset (fun u hu v hv hn=>gridCell_disjoint hδ hn) (fun u _=>gridCell_measurable _ _)

-- Bounds on points within an expanded target cube: each coordinate
-- may occupy only finitely many adjacent δ-cubes.
lemma gridIndex_near {D:ℕ}{δ:ℝ}(hδ:0<δ)(x y:Param D)(J:ℕ)(h:dist x y≤J*δ):
    ∀i,|gridIndex δ x i-gridIndex δ y i|≤(J:ℤ)+1:=by
  intro i
  have hxy:dist (x i) (y i)≤J*δ:=(dist_le_pi_dist x y i).trans h
  rw [Real.dist_eq] at hxy
  have hxy': |x i/δ-y i/δ|≤J:=by
    rw [←sub_div,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hxy
  have h1:=Int.floor_le (x i/δ)
  have h2:=Int.lt_floor_add_one (x i/δ)
  have h3:=Int.floor_le (y i/δ)
  have h4:=Int.lt_floor_add_one (y i/δ)
  have h5:=abs_le.mp hxy'
  apply abs_le.mpr
  constructor
  · exact_mod_cast (show -((J:ℝ)+1)≤((gridIndex δ x i:ℤ):ℝ)-((gridIndex δ y i:ℤ):ℝ) from by unfold gridIndex;linarith)
  · exact_mod_cast (show ((gridIndex δ x i:ℤ):ℝ)-((gridIndex δ y i:ℤ):ℝ)≤(J:ℝ)+1 from by unfold gridIndex;linarith)
end
end R339.Actual
