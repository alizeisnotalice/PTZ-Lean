import Caloric.JWTreeCore
namespace Caloric.JWFrostman
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
def unitCube (d:ℕ):Set (Param d):={x|∀i,0≤x i∧x i≤1}
def dyScale(i:ℕ):ℝ:=((2:ℝ)⁻¹)^i
lemma dyScale_pos (j:ℕ):0<dyScale j:=by unfold dyScale;positivity
lemma dyScale_le (j k:ℕ)(h:j≤k):dyScale k≤dyScale j:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma dyScale_mul (j k:ℕ):dyScale (j+k)=dyScale j*dyScale k:=by unfold dyScale;rw [pow_add]
lemma dyScale_rpow (j:ℕ)(s:ℝ):(ENNReal.ofReal (dyScale j))^s=((ENNReal.ofReal ((2:ℝ)⁻¹))^s)^j:=by
  rw [dyScale,ENNReal.ofReal_pow (by positivity),←ENNReal.rpow_natCast_mul, mul_comm,
    ENNReal.rpow_mul,ENNReal.rpow_natCast]
lemma dyScale_succ_eq (j:ℕ):dyScale j=2*dyScale (j+1):=by unfold dyScale;rw [pow_succ];ring
lemma exists_power_bracket {q r:ℝ}(hq:0<q)(hq1:q<1)(hr:0<r)(hr1:r<1):
    ∃N:ℕ,q^(N+1)<r∧r≤q^N:=by
  have H:=tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  obtain ⟨j,hj⟩:=(H.eventually (Iio_mem_nhds hr)).exists
  have hExists:∃j:ℕ,q^j<r:=⟨j,hj⟩
  let J:=Nat.find hExists
  have hJ:q^J<r:=Nat.find_spec hExists
  have hJ0:0<J:=by
    by_contra! h
    have he:J=0:=by omega
    rw [he,pow_zero] at hJ
    linarith
  obtain ⟨N,hN⟩:=Nat.exists_eq_succ_of_ne_zero hJ0.ne'
  refine ⟨N,by simpa [hN] using hJ,?_⟩
  apply le_of_not_gt
  intro h
  have H:=Nat.find_min' hExists h
  change J≤N at H
  omega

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
def gridNeighbors {d:ℕ}(R:ℤ)(u:Lattice d):Finset (Lattice d):=
    (latticeBox d R).image (fun v=>u+v)
lemma gridNeighbors_mem {d:ℕ}{R:ℤ}{u v:Lattice d}(h:∀i,|v i-u i|≤ R):
    v∈gridNeighbors R u:=by
  refine Finset.mem_image.mpr ⟨v-u,latticeBox_mem.mpr (fun i=>abs_le.mp (h i)),?_⟩
  exact add_sub_cancel _ _
lemma gridNeighbors_card {d:ℕ}{R:ℤ}(hR:0≤ R)(u:Lattice d):
    (gridNeighbors R u).card=(2*R+1).toNat^d:=by
  rw [gridNeighbors,Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),latticeBox_card hR]
def frostWeight (t:NNReal):ℝ≥0∞:=(ENNReal.ofReal ((2:ℝ)⁻¹))^(t:ℝ)
lemma frostWeight_pow (t:NNReal)(n:ℕ):frostWeight t^n=(ENNReal.ofReal (dyScale n))^(t:ℝ):=(dyScale_rpow n _).symm

end
end Caloric.JWFrostman
