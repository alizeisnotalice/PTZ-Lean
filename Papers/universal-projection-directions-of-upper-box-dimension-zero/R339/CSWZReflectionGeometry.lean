import R339.CSWZProjectionFromFurst
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Reversal of the target-coordinate block around 1/2; the source
block is left unchanged. This avoids reflecting half-open slope
cubes when passing from the minus graph-offset convention to π. -/
def reflectOutput {k m:ℕ}(x:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>1-x (Fin.castAdd m i)) (fun j=>x (Fin.natAdd k j))
lemma reflectOutput_apply_left {k m:ℕ}(x:Param (k+m))(i:Fin k):reflectOutput x (Fin.castAdd m i)=1-x (Fin.castAdd m i):=by simp [reflectOutput]
lemma reflectOutput_apply_right {k m:ℕ}(x:Param (k+m))(i:Fin m):reflectOutput x (Fin.natAdd k i)=x (Fin.natAdd k i):=by simp [reflectOutput]
lemma reflectOutput_invol {k m:ℕ}:Function.Involutive (reflectOutput (k:=k) (m:=m)):=by
  intro x
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [reflectOutput_apply_left,reflectOutput_apply_right]
lemma reflectOutput_dist {k m:ℕ}(x y:Param (k+m)):dist (reflectOutput (k:=k) x) (reflectOutput y)=dist x y:=by
  have H:∀x y:Param (k+m),dist (reflectOutput (k:=k) x) (reflectOutput y)≤dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [reflectOutput_apply_left,reflectOutput_apply_left,Real.dist_eq,show 1-x (Fin.castAdd m j)-(1-y (Fin.castAdd m j))=y (Fin.castAdd m j)-x (Fin.castAdd m j) by ring,abs_sub_comm]
      exact dist_le_pi_dist x y _
    · rw [reflectOutput_apply_right,reflectOutput_apply_right]
      exact dist_le_pi_dist x y _
  refine le_antisymm (H x y) ?_
  have h:=H (reflectOutput x) (reflectOutput y)
  rw [reflectOutput_invol x,reflectOutput_invol y] at h
  exact h
lemma reflectOutput_unit {k m:ℕ}{x:Param (k+m)}(hx:x∈unitCube (k+m)):reflectOutput (k:=k) x∈unitCube (k+m):=by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [reflectOutput_apply_left]
    constructor <;> linarith [(hx (Fin.castAdd m j)).1,(hx (Fin.castAdd m j)).2]
  · rw [reflectOutput_apply_right]
    exact hx _
lemma dyadic_integer_mul (B N:ℕ):((2:ℝ)^(B*N))*baseScale B N=1:=by
  unfold baseScale dyScale
  rw [inv_pow,mul_inv_cancel₀ (by positivity)]
lemma reflectOutput_grid {B N k m:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (baseScale B N) P):
    GridPoints (baseScale B N) (P.image (reflectOutput (k:=k) (m:=m))):=by
  intro p hp
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨u,rfl⟩:=hP x hx
  let q:ℤ:=(2:ℤ)^(B*N)
  refine ⟨Fin.addCases (fun i=>q-u (Fin.castAdd m i)) (fun j=>u (Fin.natAdd k j)),?_⟩
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [reflectOutput_apply_left,gridCenter,gridCenter,Fin.addCases_left]
    push_cast
    have H:=dyadic_integer_mul B N
    dsimp [q]
    push_cast
    linarith
  · rw [reflectOutput_apply_right,gridCenter,gridCenter,Fin.addCases_right]

def graphOffset {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):Param k:=
    fun i=>x (Fin.castAdd m i)-∑j:Fin m,paramEntry θ i j*x (Fin.natAdd k j)
def reflectAll {k:ℕ}(y:Param k):Param k:=fun i=>1-y i
lemma reflectAll_invol {k:ℕ}:Function.Involutive (reflectAll (k:=k)):=by intro x;funext i;simp [reflectAll]
lemma reflectAll_dist {k:ℕ}(x y:Param k):dist (reflectAll x) (reflectAll y)=dist x y:=by
  have H:∀x y:Param k,dist (reflectAll x) (reflectAll y)≤dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [reflectAll,reflectAll,Real.dist_eq,show 1-x i-(1-y i)=y i-x i by ring,abs_sub_comm]
    exact dist_le_pi_dist x y i
  refine le_antisymm (H _ _) ?_
  have h:=H (reflectAll x) (reflectAll y)
  rw [reflectAll_invol x, reflectAll_invol y] at h
  exact h
lemma graphOffset_reflect {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):
    graphOffset θ (reflectOutput (k:=k) x)=reflectAll (coordinateProjection θ x):=by
  funext i
  simp only [graphOffset,reflectOutput_apply_left,reflectOutput_apply_right,reflectAll,coordinateProjection]
  ring

lemma coverCount_isometry {d:ℕ}{r:ℝ}(hr:0<r)(f:Param d→Param d)(hf:∀x y,dist (f x) (f y)=dist x y)
    (P:Finset (Param d)):
    projectionCoverCount r (P.image f)≤projectionCoverCount r P*5^d:=by
  let F:=P.image (gridIndex r)
  let G:=F.image (fun u=>gridIndex r (f (gridCenter r u)))
  have hSub:((P.image f).image (gridIndex r))⊆gridExpand 2 G:=by
    intro q hq
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    let u:=gridIndex r x
    have hu:u∈F:=Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hC:x∈gridCell r u:=(gridCell_iff hr _ _).mpr rfl
    have hd:dist (f x) (f (gridCenter r u))≤(1:ℕ)*r:=by rw [hf];simpa using grid_dist_center hr hC
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨u,hu,rfl⟩,gridNeighbors_mem ?_⟩
    exact fun i=>by simpa using gridIndex_near hr _ _ 1 hd i
  calc
    _≤(gridExpand 2 G).card:=Finset.card_le_card hSub
    _≤G.card*5^d:= (gridExpand_card (by norm_num:0≤(2:ℤ)) G).trans_eq (by rfl)
    _≤_:=Nat.mul_le_mul_right _ Finset.card_image_le

lemma isometric_gridCount_frostman {d J:ℕ}{δ t C:ℝ}(hδ:0<δ)(P:Finset (Param d))(hPg:GridPoints δ P)
    (f:Param d→Param d)(hf:∀x y,dist (f x) (f y)=dist x y)(hI:Function.Involutive f)
    (hPfg:GridPoints δ (P.image f))(hF:LiteralGridFrostman δ t C J P):
    LiteralGridFrostman δ t (C*(5:ℝ)^d) J (P.image f):=by
  intro i hi u
  let r:=dyScale i
  let w:=gridIndex r (f (gridCenter r u))
  let V:=gridNeighbors 2 w
  let Q:=P.filter fun x=>f x∈gridCell r u
  have hr:0<r:=dyScale_pos i
  have hEq:(P.image f).filter (fun x=>x∈gridCell r u)=Q.image f:=by ext x;simp [Q,Finset.mem_filter, and_assoc]; aesop
  have hQSub:Q⊆V.biUnion (fun v=>P.filter fun x=>x∈gridCell r v):=by
    intro x hx
    obtain ⟨hxP,hxC⟩:=Finset.mem_filter.mp hx
    have hDist:dist x (f (gridCenter r u))≤r:=by
      have H:=grid_dist_center hr hxC
      rw [←hf x (f (gridCenter r u)),hI]
      exact H
    have hNear:gridIndex r x∈V:=gridNeighbors_mem (fun j=>by simpa using gridIndex_near hr _ _ 1 (by simpa using hDist) j)
    exact Finset.mem_biUnion.mpr ⟨_,hNear,Finset.mem_filter.mpr ⟨hxP,(gridCell_iff hr _ _).mpr rfl⟩⟩
  have hCardQ:Q.card≤∑v∈V,(P.filter fun x=>x∈gridCell r v).card:= (Finset.card_le_card hQSub).trans Finset.card_biUnion_le
  rw [gridPoint_card hδ (gridPoint_subset hPfg (Finset.filter_subset _ _)),gridPoint_card hδ hPfg,
    hEq,Finset.card_image_of_injective _ hI.injective,Finset.card_image_of_injective _ hI.injective]
  have hOne:∀v∈V,((P.filter fun x=>x∈gridCell r v).card:ℝ)≤C*r^t*(P.card:ℝ):=by
    intro v hv
    have H:=hF i hi v
    rwa [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
  calc
    _≤∑v∈V,((P.filter fun x=>x∈gridCell r v).card:ℝ):=by exact_mod_cast hCardQ
    _≤∑v∈V,C*r^t*(P.card:ℝ):=Finset.sum_le_sum hOne
    _=(V.card:ℝ)*(C*r^t*(P.card:ℝ)):=by simp [nsmul_eq_mul]
    _=_:=by
      have he:V.card=5^d:=gridNeighbors_card (by norm_num:0≤(2:ℤ)) w
      rw [he];push_cast;ring
end
end R339.CSWZ
