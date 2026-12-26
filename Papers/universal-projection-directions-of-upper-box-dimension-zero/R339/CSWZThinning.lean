import R339.CSWZRegularInterpolation
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma cubeParent_half {d B n:ℕ}{P:Finset (Param d)}(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∀x∈cubeParent B n P,∀i,0≤x i∧x i<1:=by
  intro u hu i
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
  have hX:=hHalf x hx i
  let δ:=baseScale B n
  have hδ:=baseScale_pos B n
  have hZ:0≤gridIndex δ x i:=Int.le_floor.mpr (by simpa [Int.cast_zero] using div_nonneg hX.1 hδ.le)
  have hxC:x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  exact ⟨mul_nonneg (by exact_mod_cast hZ) hδ.le,((hxC i).1).trans_lt hX.2⟩
lemma cubeChildren_count_bound {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B (n+1)) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(v:Param d)(hv:v∈cubeParent B n P):
    (cubeChildren B n P v).card≤(2^B)^d:=by
  let W:Finset (TreeWords (CubeAlphabet B d) (n+1)):=Finset.univ.filter fun w=>cubePoint (n+1) w∈P
  have hW:W.image (cubePoint (n+1))=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj (n+1) x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  rw [←hW,cubeParent_image_eq] at hv
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  rw [←hW,cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _)]
  have H:=wordFiber_card_le W u
  simpa [CubeAlphabet,Fintype.card_fun] using H
lemma cubeParent_step_bound {d B n:ℕ}{P:Finset (Param d)}(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    (cubeParent B (n+1) P).card≤(2^B)^d*(cubeParent B n P).card:=by
  let Q:=cubeParent B (n+1) P
  have hQg:=cubeParent_grid B (n+1) P
  have hQH:=cubeParent_half (B:=B) (n:=n+1) hHalf
  change Q.card≤_
  rw [cubeChildren_card_sum B n Q]
  calc
    _≤∑v∈cubeParent B n Q,(2^B)^d:=Finset.sum_le_sum fun v hv=>cubeChildren_count_bound hQg hQH v hv
    _=_:=by rw [Finset.sum_const,Nat.nsmul_eq_mul,cubeParent_nested (Nat.le_succ n)];ring
lemma cubeParent_zero_card {d B:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    (cubeParent B 0 P).card=1:=by
  have H:∀x∈P,snap (baseScale B 0) x=0:=by
    intro x hx
    have hδ:baseScale B 0=1:=by simp [baseScale,dyScale]
    have he:gridIndex (baseScale B 0) x=0:=by
      funext i
      apply Int.floor_eq_iff.mpr
      simp only [hδ,Pi.zero_apply,Int.cast_zero,zero_add,div_one]
      exact hHalf x hx i
    rw [snap,he]
    funext i
    simp [gridCenter]
  have H':cubeParent B 0 P={0}:=by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_singleton.mpr (H y hy)
    · intro hx
      obtain ⟨y,hy⟩:=hP
      exact Finset.mem_image.mpr ⟨y,hy,(H y hy).trans (Finset.mem_singleton.mp hx).symm⟩
  rw [H']
  simp
lemma cubeParent_card_mono {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d)):
    (cubeParent B i P).card≤(cubeParent B j P).card:=by
  rw [←cubeParent_nested hij]
  exact Finset.card_image_le

/-- Actual first block scale crossing a target count. The selected
set of fine-grid representatives can therefore have prescribed
cardinality up to a block constant, not an exponential loss. -/
lemma find_coarse_count {d B n:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hPg:GridPoints (baseScale B n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1){A:ℕ}(hA:0<A)(hAP:A≤P.card):
    ∃j≤n,A≤(cubeParent B j P).card∧(cubeParent B j P).card≤(2^B)^d*A:=by
  let hExists:∃j:ℕ,A≤(cubeParent B j P).card:=⟨n,by rwa [cubeParent_id hPg]⟩
  let j:=Nat.find hExists
  have hj:j≤n:=Nat.find_min' _ (by rwa [cubeParent_id hPg])
  have hjA:=Nat.find_spec hExists
  refine ⟨j,hj,hjA,?_⟩
  by_cases h0:j=0
  · rw [h0,cubeParent_zero_card hP hHalf]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · have hBefore:(cubeParent B (j-1) P).card<A:=lt_of_not_ge (Nat.find_min hExists (by omega:j-1<j))
    have H:=cubeParent_step_bound (B:=B) (n:=j-1) hHalf
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at H
    exact H.trans (Nat.mul_le_mul_left _ hBefore.le)

/-- Pick exactly one genuine original point in each occupied
coarse cube. The resulting subset has the precise occupancy count,
with all coarser/later counts unchanged or at most one respectively. -/
theorem one_per_coarse_cube {d B j:ℕ}(P:Finset (Param d)):
    ∃Q⊆P,Q.card=(cubeParent B j P).card∧cubeParent B j Q=cubeParent B j P∧
      Function.Injective (fun x:Q=>snap (baseScale B j) x.val):=by
  let U:=cubeParent B j P
  have hChoose:∀u:U,∃x∈P,snap (baseScale B j) x=u.val:=fun u=>Finset.mem_image.mp u.property
  choose f hfP hf using hChoose
  let Q:=Finset.univ.image f
  have hfInj:Function.Injective f:=fun u v h=>Subtype.ext (by rw [←hf u,←hf v,h])
  have hQcard:Q.card=U.card:=by unfold Q;rw [Finset.card_image_of_injective _ hfInj,Finset.card_univ,Fintype.card_coe]
  have hQSub:Q⊆P:=by intro x hx;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx;exact hfP u
  have hQimage:cubeParent B j Q=U:=by
    unfold cubeParent
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem _ (hQSub hv)
    · intro hu
      exact Finset.mem_image.mpr ⟨f ⟨u,hu⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf _⟩
  have hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val):=by
    intro x y h
    obtain ⟨u,hu,hxu⟩:=Finset.mem_image.mp x.property
    obtain ⟨v,hv,hyv⟩:=Finset.mem_image.mp y.property
    have he:u=v:=Subtype.ext (by dsimp at h;rw [←hxu,←hyv,hf,hf] at h;exact h)
    exact Subtype.ext (by rw [←hxu,←hyv,he])
  exact ⟨Q,hQSub,hQcard,hQimage,hInj⟩
end
end R339.CSWZ
