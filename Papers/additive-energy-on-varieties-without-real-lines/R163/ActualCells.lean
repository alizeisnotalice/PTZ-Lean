import R163.ActualAlgebraic

/-! Exact finite difference and connected-component receiver arguments on
actual Euclidean/complex coordinates. -/
namespace R163.Actual
open Set
open scoped BigOperators

lemma realEmbed_injective {n : ℕ} : Function.Injective (@realEmbed n) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i:ℂ)=(y i:ℂ) at hi
  exact_mod_cast hi

lemma realEmbed_sub {n : ℕ} (x y : RealCoords n) :
    realEmbed (x-y)=realEmbed x-realEmbed y := by
  ext i
  simp [realEmbed,Pi.sub_apply]

/-- Every actual representation of a given difference injects into the
complex translated intersection through its first endpoint. -/
theorem diffCount_le_intersection {n : ℕ} {V : Set (ComplexCoords n)}
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n)) ⊆ realPart V)
    {t : RealCoords n} (hfin : (V∩translated V (realEmbed t)).Finite) :
    diffCount A A t ≤ (V∩translated V (realEmbed t)).ncard := by
  classical
  rw [diffCount,Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn (fun p => realEmbed p.1)
  · intro p hp
    rw [hfin.mem_toFinset]
    have hp' := Finset.mem_filter.mp hp
    have hm := Finset.mem_product.mp hp'.1
    refine ⟨hA hm.1,?_⟩
    change realEmbed p.1-realEmbed t ∈ V
    rw [←realEmbed_sub,←hp'.2,sub_sub_cancel]
    exact hA hm.2
  · intro p hp q hq heq
    have ha := realEmbed_injective heq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    apply Prod.ext ha
    have hb : p.1-p.2=q.1-q.2 := hp'.trans hq'.symm
    rw [ha] at hb
    exact sub_right_inj.mp hb

/-- Exact additive energy base receiver with a bound only on nonzero
difference representations, including the diagonal term separately. -/
theorem energy_of_diffBound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (M : ℕ) (hM : ∀ t ≠ 0, diffCount A A t ≤ M) :
    addEnergy A ≤ (1+M)*A.card^2 := by
  classical
  let S := insert 0 (diffSupport A A)
  have hS : diffSupport A A ⊆ S := Finset.subset_insert _ _
  have h0 : (0:G)∈S := Finset.mem_insert_self _ _
  rw [addEnergy_eq_sum_diffCount_sq_of_subset A hS,← Finset.sum_erase_add _ _ h0,diffCount_zero]
  have hsum : ∑ t ∈ S.erase 0, diffCount A A t^2 ≤ M*∑ t ∈ S.erase 0,diffCount A A t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (hM t (Finset.mem_erase.mp ht).1)
  have hle : ∑ t ∈ S.erase 0,diffCount A A t ≤ A.card^2 := by
    calc
      _ ≤ ∑ t ∈ S,diffCount A A t := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = A.card^2 := by rw [sum_diffCount A A hS,pow_two]
  calc
    _ ≤ M*∑ t ∈ S.erase 0,diffCount A A t + A.card^2 := Nat.add_le_add_right hsum _
    _ ≤ M*A.card^2 + A.card^2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _
    _ = _ := by ring

/-- Actual irreducible-curve energy receiver after the geometric finite
intersection and degree (Bezout) input; no abstract scalar energy premise. -/
theorem actual_curve_energy {n : ℕ} {V : Set (ComplexCoords n)} (B : ℕ)
    (A : Finset (RealCoords n)) (hA : (A:Set (RealCoords n)) ⊆ realPart V)
    (hBezout : ∀ t : RealCoords n, t≠0 →
      (V∩translated V (realEmbed t)).Finite ∧ (V∩translated V (realEmbed t)).ncard≤B^2) :
    addEnergy A ≤ (1+B^2)*A.card^2 := by
  apply energy_of_diffBound
  intro t ht
  obtain ⟨hf,hB⟩ := hBezout t ht
  exact (diffCount_le_intersection A hA hf).trans hB

/-- Components of a genuine topological set as actual subsets. -/
def componentsOf {X : Type*} [TopologicalSpace X] (S : Set X) : Set (Set X) :=
  connectedComponentIn S '' S

/-- An actual cell witness through x in S and its shifted endpoint y in S.
The two image cell labels remain constant on the connected component of x
in the doubly cut set. -/
lemma cell_labels_of_component {n k : ℕ} (π : RealCoords n → RealCoords k)
    (hπ : Continuous π) {U : Set (RealCoords k)}
    {W : Set (RealCoords n)} (t : RealCoords n)
    {x x' : RealCoords n}
    (hx : x∈W) (hx' : x' ∈ connectedComponentIn W x)
    (hW1 : W ⊆ π ⁻¹' U) (hW2 : W ⊆ (fun z => π (z-t)) ⁻¹' U) :
    connectedComponentIn U (π x)=connectedComponentIn U (π x') ∧
    connectedComponentIn U (π (x-t))=connectedComponentIn U (π (x'-t)) := by
  have h1 := hπ.image_connectedComponentIn_subset hx (mem_image_of_mem π hx')
  have h2 := connectedComponentIn_mono (π x) (show π '' W ⊆ U from image_subset_iff.mpr hW1)
  have hcont : Continuous (fun z : RealCoords n => π (z-t)) := hπ.comp (continuous_id.sub continuous_const)
  have h3 := hcont.image_connectedComponentIn_subset hx (mem_image_of_mem _ hx')
  have h4 := connectedComponentIn_mono (π (x-t)) (show (fun z => π (z-t)) '' W ⊆ U from image_subset_iff.mpr hW2)
  exact ⟨connectedComponentIn_eq (h2 h1),connectedComponentIn_eq (h4 h3)⟩

/-- Real doubly cut translated intersection. For a polynomial partition use
U={z | q(z)≠0}; labels are precisely the components of U. -/
def doublyCut {n k : ℕ} (V : Set (RealCoords n)) (π : RealCoords n → RealCoords k)
    (U : Set (RealCoords k)) (t : RealCoords n) : Set (RealCoords n) :=
  {x | x∈V ∧ x-t∈V ∧ π x∈U ∧ π (x-t)∈U}

/-- Exact injection from ordered contributing cell pairs into genuine
connected components of the doubly cut set. The finite component bound
itself is a geometric theorem, but the transfer to pair count is proven. -/
theorem crossing_le_components {n k : ℕ}
    (V : Set (RealCoords n)) (π : RealCoords n → RealCoords k) (hπ : Continuous π)
    (U : Set (RealCoords k)) (I : Finset ℕ) (cell : ℕ→Finset (RealCoords n))
    (label : ℕ→Set (RealCoords k))
    (hlabelinj : Set.InjOn label (I:Set ℕ))
    (hcell : ∀ i∈I, ∀ x∈cell i, x∈V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i)
    (t : RealCoords n) (hfin : (componentsOf (doublyCut V π U t)).Finite) :
    ((I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)).card ≤
      (componentsOf (doublyCut V π U t)).ncard := by
  classical
  let S := (I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)
  let W := doublyCut V π U t
  have hw : ∀ p∈S, ∃ x : RealCoords n,
      x∈W ∧ connectedComponentIn U (π x)=label p.1 ∧
        connectedComponentIn U (π (x-t))=label p.2 := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hi := Finset.mem_product.mp hh.1
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hh.2
    have hz' := Finset.mem_filter.mp hz
    have hm := Finset.mem_product.mp hz'.1
    have h1 := hcell _ hi.1 _ hm.1
    have h2 := hcell _ hi.2 _ hm.2
    have hy : z.1-t=z.2 := by rw [←hz'.2,sub_sub_cancel]
    exact ⟨z.1,⟨h1.1,by rw [hy]; exact h2.1,h1.2.1,by rw [hy]; exact h2.2.1⟩,h1.2.2,by rw [hy]; exact h2.2.2⟩
  let F : ℕ×ℕ → Set (RealCoords n) := fun p =>
    if hp : p∈S then connectedComponentIn W (Classical.choose (hw p hp)) else ∅
  have hF : ∀ (p : ℕ×ℕ) (hp : p∈S), F p=connectedComponentIn W (Classical.choose (hw p hp)) := by
    intro p hp
    simp [F,hp]
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply Finset.card_le_card_of_injOn F
  · intro p hp
    rw [hfin.mem_toFinset]
    exact ⟨Classical.choose (hw p hp),(Classical.choose_spec (hw p hp)).1,(hF p hp).symm⟩
  · intro p hp q hq heq
    have hsp := Classical.choose_spec (hw p hp)
    have hsq := Classical.choose_spec (hw q hq)
    have hcomp : connectedComponentIn W (Classical.choose (hw p hp)) =
        connectedComponentIn W (Classical.choose (hw q hq)) :=
      (hF p hp).symm.trans (heq.trans (hF q hq))
    have hQmem := mem_connectedComponentIn hsq.1
    rw [←hcomp] at hQmem
    have hlabels := cell_labels_of_component π hπ t hsp.1 hQmem
      (fun _ hx => hx.2.2.1) (fun _ hx => hx.2.2.2)
    rw [hsp.2.1,hsq.2.1,hsp.2.2,hsq.2.2] at hlabels
    have hpi := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hqi := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hlabelinj hpi.1 hqi.1 hlabels.1) (hlabelinj hpi.2 hqi.2 hlabels.2)

end R163.Actual
