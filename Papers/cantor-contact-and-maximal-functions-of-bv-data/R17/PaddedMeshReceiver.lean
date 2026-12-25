import R17.SmallMeshCover
import R17.ActualBumpGradient
import R17.CompactBands

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

def coordinateBox (d:ℕ) (R:ℝ):Set (X d):={x|∀i,|x i| ≤ R}

lemma coordinateBox_closed (d:ℕ) (R:ℝ):IsClosed (coordinateBox d R):=by
  change IsClosed {x:X d|∀i,|x i| ≤ R}
  rw [show {x:X d|∀i,|x i| ≤ R}=⋂i:Fin d,{x:X d | |x i| ≤ R} by ext x;simp]
  exact isClosed_iInter (fun i=>isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const)

lemma coordinateBox_bound_gradient {g:X d→ℝ} {R:ℝ} (hS:Function.support g⊆coordinateBox d R):
    Function.support (gradient g)⊆coordinateBox d R:=by
  intro x hx
  by_contra h
  have hv:g =ᶠ[𝓝 x] (fun _:X d=>(0:ℝ)):=by
    filter_upwards [(coordinateBox_closed d R).isOpen_compl.mem_nhds h] with y hy
    by_contra H
    exact hy (hS H)
  have hF:fderiv ℝ g x=fderiv ℝ (fun _:X d=>(0:ℝ)) x:=hv.fderiv_eq
  apply hx
  unfold gradient
  rw [hF]
  simp

/-- Every true compact-radius aperture sample and normalized bump
lies in a mesh-s enlargement of the input's literal coordinate box. -/
theorem signedBand_coordinate_support {g:X d→ℝ} (hg:Continuous g)
    {R A α s L:ℝ} (hS:Function.support g⊆coordinateBox d R)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L) (hs:0 < s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJr:∀r∈J,0 < r∧r ≤ 2*s/L):
    Function.support (signedBand J α g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by
    by_contra! H
    exact hbad H
  obtain ⟨i,hi⟩:=H
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0 < p.1:=(hJr p.1 hp.1).1
  have hb:‖p.2‖ ≤ α:=by simpa using hp.2
  have hR:(α+1)*p.1 ≤ s:=by
    calc
      _ ≤ (A+1)*(2*s/L):=mul_le_mul (by linarith) (hJr p.1 hp.1).2 hr.le (by linarith)
      _ ≤ s:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;nlinarith [mul_le_mul_of_nonneg_right hL hs.le]
  have hzero:∀z∈ball (0:X d) 1,g (x-p.1 • p.2+p.1 • z)=0:=by
    intro z hz
    by_contra hn
    have hcoord:=hS hn i
    have hz':‖z‖<1:=by simpa using hz
    have hB:|p.2 i| ≤ α:=(PiLp.norm_apply_le _ i).trans hb
    have hZ:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hz'.le
    have h1:=abs_sub_le (x i) ((x-p.1 • p.2+p.1 • z) i) 0
    have h2:|x i-((x-p.1 • p.2+p.1 • z) i)| ≤ p.1*(α+1):=by
      change |x i-(x i-p.1*p.2 i+p.1*z i)| ≤ _
      rw [show x i-(x i-p.1*p.2 i+p.1*z i)=p.1*(p.2 i-z i) by ring,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hB hZ)) hr.le
    rw [sub_zero,sub_zero] at h1
    change |((x-p.1 • p.2+p.1 • z) i)| ≤ R at hcoord
    linarith only [h1,h2,hcoord,hR,hi,mul_comm p.1 (α+1)]
  apply hx
  rw [he,bandValue]
  unfold unitAvg R136.ballAvg
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero,zero_div]

lemma bumpAverage_coordinate_support {g:X d→ℝ} {R r s:ℝ}
    (hS:Function.support g⊆coordinateBox d R) (hr:0 ≤ r) (hrs:r ≤ s):
    Function.support (bumpAverage r g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by by_contra! H;exact hbad H
  obtain ⟨i,hi⟩:=H
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ) < 1)] with z hz
    by_contra hn
    have hcoord:=hS hn i
    have hzn:‖z‖<1:=by simpa using hz
    have hZi:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hzn.le
    have h:=abs_sub_le (x i) ((x-r • z) i) 0
    rw [sub_zero,sub_zero] at h
    have h2:|x i-(x-r • z) i| ≤ r:=by
      change |x i-(x i-r*z i)| ≤ _
      rw [show x i-(x i-r*z i)=r*z i by ring,abs_mul,abs_of_nonneg hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hZi hr
    linarith only [h,hcoord,h2,hrs,hi]
  exact hx (integral_eq_zero_of_ae hz)

def validMeshCells (s B:ℝ):Finset (LatticeIndex d M):=
  univ.filter fun p=>gridCenter s p.1∈coordinateBox d (B+2*s)

lemma validMesh_cover {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+4*s < s*(M:ℝ)) {x:X d}
    (hx:x∈coordinateBox d (B+s)):
    ∃p∈validMeshCells (d:=d) (M:=M) s B,∃j:Subcell d,x∈closedBall (subcellCenter s p j) s:=by
  obtain ⟨p,j,hj,hp⟩:=smallMeshCover_exists hs hd x
    (fun i=>(hx i).trans_lt (by linarith))
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,j,hj⟩
  intro i
  have H:=abs_sub_le (gridCenter s p.1 i) (x i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at H
  linarith only [H,hp i,hx i]

lemma meshBall_coordinate_near {s:ℝ} (hs:0 < s) (hd:0 < d)
    (p:LatticeIndex d M) (j:Subcell d) {x:X d} {r:ℝ}
    (hx:x∈closedBall (subcellCenter s p j) r):
    ∀i,|x i-gridCenter s p.1 i| ≤ r+s:=by
  intro i
  have H:|x i-subcellCenter s p j i| ≤ r:=(PiLp.norm_apply_le (x-subcellCenter s p j) i).trans
    (by simpa [mem_closedBall,dist_eq_norm] using hx)
  exact (abs_sub_le _ _ _).trans (add_le_add H (subcellCenter_near hs hd p j i))

lemma validMesh_local_partition {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+8*s < s*(M:ℝ)) {p:LatticeIndex d M}
    (hp:p∈validMeshCells (d:=d) (M:=M) s B) (j:Subcell d):
    ∀x∈closedBall (subcellCenter s p j) (3*s),
      ∑q∈gridNeighborhood 5 p,tensorHat s q.1 x=1:=by
  intro x hx
  have H:=meshBall_coordinate_near hs hd p j hx
  have hp':gridCenter s p.1∈coordinateBox d (B+2*s):=(mem_filter.mp hp).2
  apply gridNeighborhood_partition_coord hs (p:=p) (R:=4) (L:=5)
  · intro i
    have hh:=abs_sub_le (x i) (gridCenter s p.1 i) 0
    rw [sub_zero,sub_zero] at hh
    linarith only [hh,H i,hp' i,hpad,hs]
  · intro i
    linarith only [H i]
  · norm_num

lemma validMesh_receiverCube {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    closedBall (subcellCenter s p j) s⊆receiverCube s q:=by
  intro x hx i
  have H:=meshBall_coordinate_near hs hd p j hx i
  have Hq:|gridCenter s p.1 i-gridCenter s q.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq,hs])

lemma validMesh_neighborhood_center {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    ∀i,|gridCenter s q.1 i-subcellCenter s p j i| ≤ 6*s:=by
  intro i
  have Hq:|gridCenter s q.1 i-gridCenter s p.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs,abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  have H:=subcellCenter_near hs hd p j i
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq])

end
end R17
