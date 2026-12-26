import R339.CSWZTreeDescendantUniform
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def maxDescendants {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h n:ℕ):ℕ:=
  (J.image (Z h)).sup fun y=>(descSet J Z h n y).card

lemma maxDescendants_ge {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(h n:ℕ){y:A}(hy:y∈J.image (Z h)):
    (descSet J Z h n y).card≤ maxDescendants J Z h n:=Finset.le_sup (f:=fun y=>(descSet J Z h n y).card) hy

lemma maxDescendants_exists {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(h n:ℕ):
    ∃y∈J.image (Z h),maxDescendants J Z h n=(descSet J Z h n y).card:=by
  obtain ⟨y,hy,hMax⟩:=Finset.exists_max_image (J.image (Z h)) (fun y=>(descSet J Z h n y).card) (hJ.image _)
  exact ⟨y,hy,le_antisymm (Finset.sup_le fun z hz=>hMax z hz) (maxDescendants_ge J Z h n hy)⟩

lemma maxDescendants_pos {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(h n:ℕ):
    0< maxDescendants J Z h n:=by
  obtain ⟨x,hx⟩:=hJ
  have H:=Finset.card_pos.mpr (descSet_nonempty (Finset.mem_image_of_mem (Z h) hx) (j:=n))
  exact H.trans_le (maxDescendants_ge J Z h n (Finset.mem_image_of_mem _ hx))

lemma maxDescendants_antitone {I A:Type*}(J:Finset I)(Z:ℕ→I→A)(hZ:NestedMaps Z){h j n:ℕ}(hij:h≤j):
    maxDescendants J Z j n≤ maxDescendants J Z h n:=by
  apply Finset.sup_le
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
  have hsub:fiberSet J (Z j) (Z j x)⊆fiberSet J (Z h) (Z h x):=by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,hZ h j hij a x (Finset.mem_filter.mp ha).2⟩
  exact (Finset.card_le_card (Finset.image_subset_image hsub)).trans (maxDescendants_ge J Z h n (Finset.mem_image_of_mem _ hx))

lemma maxDescendants_comparable {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    {h n:ℕ}(hhn:h≤n){K:ℝ}(hK:1≤K)
    (hU:∀j≤n,∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card)
    {y:A}(hy:y∈J.image (Z h)):
    (maxDescendants J Z h n:ℝ)≤K^2*(descSet J Z h n y).card:=by
  obtain ⟨z,hz,he⟩:=maxDescendants_exists J hJ Z h n
  rw [he]
  exact nested_descendants_comparable J hJ Z hZ hhn hK (hU h hhn) (hU n le_rfl) hz hy

/-- Actual branching logarithm recovered from maximum terminal
descendants. Every intermediate descendant count is close to a
single branching increment (factor K²). All cardinalities refer to
actual fibers of the original nested incidence maps. -/
theorem actual_branching_log {I A:Type*}(J:Finset I)(hJ:J.Nonempty)(Z:ℕ→I→A)(hZ:NestedMaps Z)
    (n:ℕ){K L:ℝ}(hK:1≤K)(hL:1<L)
    (hU:∀j≤n,∀a∈J.image (Z j),∀b∈J.image (Z j),(fiberSet J (Z j) a).card≤K*(fiberSet J (Z j) b).card):
    ∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀h j:ℕ,h≤j→j≤n→∀y∈J.image (Z h),
      |Real.log ((descSet J Z h j y).card:ℝ)/Real.log L-(g j-g h)|≤2*Real.log K/Real.log L:=by
  let D:=fun h:ℕ=>(maxDescendants J Z h n:ℝ)
  let g:=fun h:ℕ=>(Real.log (D 0)-Real.log (D h))/Real.log L
  have hD:∀h,0<D h:=fun h=>by unfold D;exact_mod_cast maxDescendants_pos J hJ Z h n
  have hLogL:0<Real.log L:=Real.log_pos hL
  refine ⟨g,?_,by simp [g],?_⟩
  · intro a b hab
    unfold g
    apply div_le_div_of_nonneg_right _ hLogL.le
    have H:Real.log (D b)≤Real.log (D a):=Real.log_le_log (hD b) (by unfold D;exact_mod_cast maxDescendants_antitone J Z hZ (n:=n) hab)
    linarith
  · intro h j hij hjn y hy
    let C:ℝ:=(descSet J Z h j y).card
    let E:ℝ:=(descSet J Z h n y).card
    have hC:0<C:=by unfold C; exact_mod_cast Finset.card_pos.mpr (descSet_nonempty (j:=j) hy)
    have hE:0<E:=by unfold E; exact_mod_cast Finset.card_pos.mpr (descSet_nonempty (j:=n) hy)
    have hDlow:D h≤K^2*E:=maxDescendants_comparable J hJ Z hZ (hij.trans hjn) hK hU hy
    have hDup:E≤D h:=by unfold E D;exact_mod_cast maxDescendants_ge J Z h n hy
    have hSum:E=∑z∈descSet J Z h j y,((descSet J Z j n z).card:ℝ):=by unfold E;exact_mod_cast nested_descendant_sum J Z hZ hij hjn y
    have hLsum:E≤C*D j:=by
      rw [hSum]
      calc
        _≤∑z∈descSet J Z h j y,D j:=Finset.sum_le_sum fun z hz=>by unfold D;exact_mod_cast maxDescendants_ge J Z j n (descSet_subset J Z h j y hz)
        _=_:=by simp [C]
    have hUsum:C*D j≤K^2*E:=by
      rw [hSum]
      calc
        _=∑z∈descSet J Z h j y,D j:=by simp [C]
        _≤∑z∈descSet J Z h j y,K^2*((descSet J Z j n z).card:ℝ):=Finset.sum_le_sum fun z hz=>maxDescendants_comparable J hJ Z hZ hjn hK hU (descSet_subset J Z h j y hz)
        _=_:=by rw [Finset.mul_sum]
    have hKpos:0<K:=by linarith
    have h1:Real.log (D h)≤2*Real.log K+Real.log C+Real.log (D j):=by
      have H:=Real.log_le_log (hD h) (hDlow.trans (mul_le_mul_of_nonneg_left hLsum (sq_nonneg _)))
      rwa [Real.log_mul (pow_ne_zero _ hKpos.ne') (mul_ne_zero hC.ne' (hD j).ne'),Real.log_pow,Real.log_mul hC.ne' (hD j).ne',Nat.cast_ofNat,←add_assoc] at H
    have h2:Real.log C+Real.log (D j)≤2*Real.log K+Real.log (D h):=by
      have H:=Real.log_le_log (mul_pos hC (hD j)) (hUsum.trans (mul_le_mul_of_nonneg_left hDup (sq_nonneg _)))
      rwa [Real.log_mul hC.ne' (hD j).ne',Real.log_mul (pow_ne_zero _ hKpos.ne') (hD h).ne',Real.log_pow,Nat.cast_ofNat] at H
    change |Real.log C/Real.log L-(g j-g h)|≤_
    unfold g
    rw [show Real.log C/Real.log L-((Real.log (D 0)-Real.log (D j))/Real.log L-(Real.log (D 0)-Real.log (D h))/Real.log L)=(Real.log C+Real.log (D j)-Real.log (D h))/Real.log L by ring,abs_div,abs_of_pos hLogL]
    apply div_le_div_of_nonneg_right _ hLogL.le
    exact abs_le.mpr ⟨by linarith,by linarith⟩
end
end R339.CSWZ
