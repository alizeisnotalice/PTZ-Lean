import R339.CSWZCubeHierarchy
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def descendants {d:ℕ}(B i j:ℕ)(P:Finset (Param d))(u:Param d):Finset (Param d):=
  (cubeParent B j P).filter fun x=>snap (baseScale B i) x=u

lemma descendants_step {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d))(u:Param d){b:ℕ}
    (hb:∀v∈cubeParent B j P,(cubeChildren B j (cubeParent B (j+1) P) v).card=b):
    (descendants B i (j+1) P u).card=(descendants B i j P u).card*b:=by
  let Q:=descendants B i (j+1) P u
  let T:=descendants B i j P u
  let f:Param d→Param d:=snap (baseScale B j)
  have hMaps:∀x∈Q,f x∈T:=by
    intro x hx
    obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
    have hv:f x∈cubeParent B j (cubeParent B (j+1) P):=Finset.mem_image_of_mem _ hxP
    rw [cubeParent_nested (Nat.le_succ j)] at hv
    exact Finset.mem_filter.mpr ⟨hv,by rw [show snap (baseScale B i) (f x)=snap (baseScale B i) x from snap_base_nested hij x];exact hxu⟩
  have hFiber:∀v∈T,(Q.filter fun x=>f x=v)=cubeChildren B j (cubeParent B (j+1) P) v:=by
    intro v hv
    ext x
    simp only [Q,descendants,cubeChildren,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3⟩
    · rintro ⟨h1,h3⟩
      have hvU:snap (baseScale B i) v=u:=(Finset.mem_filter.mp hv).2
      have he:snap (baseScale B i) x=u:=by rw [←snap_base_nested hij x];change snap (baseScale B i) (snap (baseScale B j) x)=u;rw [h3];exact hvU
      exact ⟨⟨h1,he⟩,h3⟩
  change Q.card=T.card*b
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  rw [Finset.sum_congr rfl (fun v hv=>by rw [hFiber v hv,hb v (Finset.mem_filter.mp hv).1])]
  simp

lemma descendants_self {d B i:ℕ}(P:Finset (Param d)){u:Param d}(hu:u∈cubeParent B i P):
    descendants B i i P u={u}:=by
  ext x
  simp only [descendants,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · intro H
    have he:snap (baseScale B i) x=x:=snap_id_grid (baseScale_pos B i) x (cubeParent_grid B i P x H.1)
    exact he.symm.trans H.2
  · intro he
    subst x
    exact ⟨hu,snap_id_grid (baseScale_pos B i) u (cubeParent_grid B i P u hu)⟩

/-- Uniform descendant counts at every pair of block scales for the
actual occupied cubes, not only an abstract multiplicative identity. -/
theorem descendants_uniform {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {i j:ℕ}(hi:i≤j)(hj:j≤n):
    ∃D:ℕ,0<D∧(∀u∈cubeParent B i P,(descendants B i j P u).card=D)∧
      (cubeParent B j P).card=(cubeParent B i P).card*D:=by
  obtain ⟨L,hjEq⟩:=Nat.exists_eq_add_of_le hi
  have hLevels:=cubeUniform_levels hPg hU
  subst j
  induction L with
  |zero=>
    refine ⟨1,by norm_num,?_,by simp⟩
    intro u hu
    simp only [Nat.add_zero]
    rw [descendants_self P hu]
    simp
  |succ L ih=>
    have hL:i+L<n:=by omega
    obtain ⟨D,hD,hDesc,hCard⟩:=ih (by omega) (by omega)
    obtain ⟨b,hb,hFib⟩:=hLevels.2 (i+L) hL
    refine ⟨D*b,Nat.mul_pos hD hb,?_,?_⟩
    · intro u hu
      rw [Nat.add_succ,descendants_step (by omega : i ≤ i + L) P u hFib,hDesc u hu]
    · rw [Nat.add_succ]
      have hStep:(cubeParent B (i+L+1) P).card=(cubeParent B (i+L) P).card*b:=by
        rw [cubeChildren_card_sum B (i+L),cubeParent_nested (Nat.le_succ _),Finset.sum_congr rfl (fun v hv=>hFib v hv)]
        simp
      rw [hStep,hCard,Nat.mul_assoc]

lemma parentCard_pos {d B n:ℕ}(P:Finset (Param d))(hP:P.Nonempty):0<(cubeParent B n P).card:=
  (hP.image _).card_pos
lemma descendant_ratio {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {i j:ℕ}(hi:i≤j)(hj:j≤n){u:Param d}(hu:u∈cubeParent B i P):
    ((descendants B i j P u).card:ℝ)=(cubeParent B j P).card/(cubeParent B i P).card:=by
  obtain ⟨D,hD,hDesc,hCard⟩:=descendants_uniform hPg hU hi hj
  have hP:=cubeUniform_nonempty hU
  rw [hDesc u hu,hCard]
  push_cast
  field_simp [show ((cubeParent B i P).card:ℝ)≠0 by exact_mod_cast (parentCard_pos P hP (n:=i)).ne']

lemma desc_eq_filter_grid {d B i j:ℕ}(P:Finset (Param d))(v:Lattice d):
    descendants B i j P (gridCenter (baseScale B i) v)=(cubeParent B j P).filter (fun x=>x∈gridCell (baseScale B i) v):=by
  ext x
  simp only [descendants,Finset.mem_filter,and_congr_right_iff]
  intro hx
  exact (show snap (baseScale B i) x=gridCenter (baseScale B i) v↔x∈gridCell (baseScale B i) v from by
    unfold snap
    rw [(gridCell_iff (baseScale_pos B i) x v)]
    exact ⟨fun h=>gridCenter_injective (baseScale_pos B i) h,fun h=>congrArg _ h⟩)

/-- Actual normalized Frostman forces a lower count at each occupied
coarse scale for a uniform configuration. This is the key lower-side
branching-function inequality, with no probability assumption. -/
theorem uniform_frostman_coarse_count {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    {i:ℕ}(hi:i≤n):1≤C*(baseScale B i)^t*((cubeParent B i P).card:ℝ):=by
  have hP:=cubeUniform_nonempty hU
  obtain ⟨u,hu⟩:=(hP.image (snap (baseScale B i)))
  obtain ⟨v,hv⟩:=cubeParent_grid B i P u hu
  have hFD:=hF (B*i) (Nat.mul_le_mul_left B hi) v
  have hRatio:=descendant_ratio hPg hU hi le_rfl hu
  rw [hv,desc_eq_filter_grid,cubeParent_id hPg] at hRatio
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hPg (Finset.filter_subset _ _)),
    gridPoint_card (baseScale_pos B n) hPg] at hFD
  change ((P.filter fun x=>x∈gridCell (baseScale B i) v).card:ℝ)≤C*(baseScale B i)^t*(P.card:ℝ) at hFD
  rw [hRatio] at hFD
  have hDen:0<(cubeParent B i P).card:=parentCard_pos P hP
  have hDenR:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast hDen
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  rw [div_le_iff₀ hDenR] at hFD
  apply le_of_mul_le_mul_right _ hP0
  nlinarith
end
end R339.CSWZ
