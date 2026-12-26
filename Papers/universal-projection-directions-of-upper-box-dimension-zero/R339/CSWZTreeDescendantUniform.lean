import R339.CSWZJointFiberPigeonhole
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def NestedMaps {I A:Type*}(Z:ℕ→I→A):Prop:=
  ∀h j:ℕ,h≤j→∀x y:I,Z j x=Z j y→Z h x=Z h y

def descSet {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h j:ℕ)(y:A):Finset A:=
  (fiberSet J (Z h) y).image (Z j)

lemma descSet_subset {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h j:ℕ)(y:A):
    descSet J Z h j y⊆J.image (Z j):=Finset.image_subset_image (Finset.filter_subset _ _)

lemma descSet_nonempty {I A:Type*}{J:Finset I}{Z:ℕ→I→A}{h j:ℕ}{y:A}(hy:y∈J.image (Z h)):
    (descSet J Z h j y).Nonempty:=Finset.Nonempty.image (Finset.card_pos.mp (fiberSet_pos J (Z h) hy)) (Z j)

lemma nested_fiber_subset {I A:Type*}{J:Finset I}{Z:ℕ→I→A}(hZ:NestedMaps Z){h j:ℕ}(hij:h≤j){y z:A}
    (hz:z∈descSet J Z h j y):fiberSet J (Z j) z⊆fiberSet J (Z h) y:=by
  obtain ⟨x,hx,hxz⟩:=Finset.mem_image.mp hz
  obtain ⟨hxJ,hxy⟩:=Finset.mem_filter.mp hx
  intro a ha
  obtain ⟨haJ,haz⟩:=Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨haJ,(hZ h j hij a x (haz.trans hxz.symm)).trans hxy⟩

lemma nested_fiber_card_sum {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j:ℕ}(hij:h≤j)(y:A):
    (fiberSet J (Z h) y).card=∑z∈descSet J Z h j y,(fiberSet J (Z j) z).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (f:=Z j) (t:=descSet J Z h j y) (fun x hx=>Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.Subset.antisymm
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,(Finset.mem_filter.mp ha).2⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨nested_fiber_subset hZ hij hz ha,(Finset.mem_filter.mp ha).2⟩

lemma nested_descendant_disjoint {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){j n:ℕ}(hjn:j≤n)
    {z z':A}(hne:z≠z'):Disjoint (descSet J Z j n z) (descSet J Z j n z'):=by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,hya⟩:=Finset.mem_image.mp hb
  exact hne ((Finset.mem_filter.mp hx).2.symm.trans ((hZ j n hjn x y (hxa.trans hya.symm)).trans (Finset.mem_filter.mp hy).2))

lemma nested_descendant_partition {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j)(hjn:j≤n)
    (y:A):descSet J Z h n y=(descSet J Z h j y).biUnion (descSet J Z j n):=by
  ext a
  constructor
  · intro ha
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_biUnion.mpr ⟨Z j x,Finset.mem_image_of_mem _ hx,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,rfl⟩,hxa⟩⟩
  · intro ha
    obtain ⟨z,hz,ha⟩:=Finset.mem_biUnion.mp ha
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨x,nested_fiber_subset hZ hij hz hx,hxa⟩

lemma nested_descendant_sum {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j)(hjn:j≤n)(y:A):
    (descSet J Z h n y).card=∑z∈descSet J Z h j y,(descSet J Z j n z).card:=by
  rw [nested_descendant_partition J Z hZ hij hjn,Finset.card_biUnion]
  intro a ha b hb hne
  exact nested_descendant_disjoint J Z hZ hjn hne

/-- Actual nested descendant counts become comparable when all
occupied fibers at the two ends are comparable. The factor is K²,
with no assumed uniform tree or abstract descendant number. -/
theorem nested_descendants_comparable {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    {h j:ℕ}(hij:h≤j){K:ℝ}(hK:1≤K)
    (hh:∀a∈J.image (Z h),∀b∈J.image (Z h),(fiberSet J (Z h) a).card≤K*(fiberSet J (Z h) b).card)
    (hj:∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card)
    {y z:A}(hy:y∈J.image (Z h))(hz:z∈J.image (Z h)):
    (descSet J Z h j y).card≤K^2*(descSet J Z h j z).card:=by
  obtain ⟨b,hb,hMin⟩:=Finset.exists_min_image (J.image (Z j)) (fun b=>(fiberSet J (Z j) b).card) (hJ.image _)
  let c:ℝ:=(fiberSet J (Z j) b).card
  have hc:0<c:=by unfold c;exact_mod_cast fiberSet_pos J (Z j) hb
  have hLow:∀a:A,(descSet J Z h j a).card*c≤(fiberSet J (Z h) a).card:=by
    intro a
    rw [nested_fiber_card_sum J Z hZ hij,Nat.cast_sum]
    calc
      _=∑v∈descSet J Z h j a,c:=by simp
      _≤_:=Finset.sum_le_sum fun v hv=>by unfold c;exact_mod_cast hMin v (descSet_subset J Z h j a hv)
  have hUp:∀a:A,(fiberSet J (Z h) a).card≤K*c*(descSet J Z h j a).card:=by
    intro a
    rw [nested_fiber_card_sum J Z hZ hij,Nat.cast_sum]
    calc
      _≤∑v∈descSet J Z h j a,K*c:=Finset.sum_le_sum fun v hv=>hj v (descSet_subset J Z h j a hv) b hb
      _=_:=by simp;ring
  apply le_of_mul_le_mul_right _ hc
  calc
    _≤_:=hLow y
    _≤K*(fiberSet J (Z h) z).card:=hh y hy z hz
    _≤K*(K*c*(descSet J Z h j z).card):=mul_le_mul_of_nonneg_left (hUp z) (by linarith)
    _=_:=by ring

end
end R339.CSWZ
