import R339.CSWZGaussianCellBounds
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def lineGridCell (a h:ℝ)(i:ℕ):Set ℝ:=Ico (a+i*h) (a+(i+1)*h)
lemma lineGridCell_measurable (a h:ℝ)(i:ℕ):MeasurableSet (lineGridCell a h i):=measurableSet_Ico
lemma lineGridCell_disjoint (a:ℝ){h:ℝ}(hh:0<h):Pairwise (fun i j:ℕ=>Disjoint (lineGridCell a h i) (lineGridCell a h j)):=by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  change a+(i:ℝ)*h ≤ x∧x<a+((i:ℝ)+1)*h at hx
  change a+(j:ℝ)*h ≤ x∧x<a+((j:ℝ)+1)*h at hy
  rcases Nat.lt_or_gt_of_ne hne with H|H
  · have H':(i:ℝ)+1 ≤ j:=by exact_mod_cast (Nat.succ_le_of_lt H)
    linarith [mul_le_mul_of_nonneg_right H' hh.le,hx.2,hy.1]
  · have H':(j:ℝ)+1 ≤ i:=by exact_mod_cast (Nat.succ_le_of_lt H)
    linarith [mul_le_mul_of_nonneg_right H' hh.le,hy.2,hx.1]

lemma lineGridCell_subset (a:ℝ){h:ℝ}(hh:0<h){N:ℕ}(i:Fin N):
    lineGridCell a h i ⊆ Ico a (a+N*h):=by
  intro x hx
  change a+(i.val:ℝ)*h ≤ x∧x<a+((i.val:ℝ)+1)*h at hx
  constructor
  · linarith [hx.1,show 0 ≤ (i.val:ℝ)*h by positivity]
  · have H:(i.val:ℝ)+1 ≤ N:=by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
    linarith [hx.2,mul_le_mul_of_nonneg_right H hh.le]

lemma lineGridCell_cover (a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    (⋃i:Fin N,lineGridCell a h i)=Ico a (a+N*h):=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact lineGridCell_subset a hh i hi
  · intro hx
    let t:ℝ:=(x-a)/h
    have ht:0 ≤ t:=div_nonneg (sub_nonneg.mpr hx.1) hh.le
    have htN:t<N:=(div_lt_iff₀ hh).mpr (by linarith [hx.2])
    let i:Fin N:=⟨⌊t⌋₊,(Nat.floor_lt ht).mpr htN⟩
    refine Set.mem_iUnion.mpr ⟨i,?_⟩
    have h1:((⌊t⌋₊:ℕ):ℝ) ≤ t:=Nat.floor_le ht
    have h2:t<((⌊t⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one t
    change a+((⌊t⌋₊:ℕ):ℝ)*h ≤ x∧x<a+(((⌊t⌋₊:ℕ):ℝ)+1)*h
    exact ⟨by linarith [(le_div_iff₀ hh).mp h1],by linarith [(div_lt_iff₀ hh).mp h2]⟩

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def rectGridCell {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):Set E:=
  {x|∀j,basisCoord b j x∈lineGridCell a h (i j)}
def rectGridBox {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(N:ℕ):Set E:=
  {x|∀j,basisCoord b j x∈Ico a (a+N*h)}

lemma rectGridCell_measurable {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):
    MeasurableSet (rectGridCell b a h i):=by
  have he:rectGridCell b a h i=⋂j,(basisCoord b j)⁻¹' lineGridCell a h (i j):=by ext x;simp [rectGridCell]
  rw [he]
  exact MeasurableSet.iInter fun j=>(lineGridCell_measurable a h (i j)).preimage (basisCoord b j).continuous.measurable

lemma rectGridCell_cover {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    (⋃i:Fin d→Fin N,rectGridCell b a h i)=rectGridBox b a h N:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hx
    exact fun j=>lineGridCell_subset a hh (i j) (hi j)
  · intro hx
    have H:∀j:Fin d,∃i:Fin N,basisCoord b j x∈lineGridCell a h i:=by
      intro j
      have H:basisCoord b j x∈⋃i:Fin N,lineGridCell a h i:=by rw [lineGridCell_cover a hh];exact hx j
      exact Set.mem_iUnion.mp H
    choose i hi using H
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

def rectGridPartition {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    FiniteCells (Option (Fin d→Fin N)) E where
  cell:=fun
    | some i=>rectGridCell b a h i
    | none=>(rectGridBox b a h N)ᶜ
  measurable:=by
    intro i
    cases i with
    | none=>
      change MeasurableSet (rectGridBox b a h N)ᶜ
      rw [←rectGridCell_cover b a hh]
      exact (MeasurableSet.iUnion (rectGridCell_measurable b a h)).compl
    | some i=>exact rectGridCell_measurable b a h i
  disjoint:=by
    intro i j hij
    cases i with
    | none=>
      cases j with
      | none=>exact (hij rfl).elim
      | some j=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact hx (fun k=>lineGridCell_subset a hh (j k) (hy k))
    | some i=>
      cases j with
      | none=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        exact hy (fun k=>lineGridCell_subset a hh (i k) (hx k))
      | some j=>
        apply Set.disjoint_left.mpr
        intro x hx hy
        have hne:i≠j:=fun H=>hij (congrArg some H)
        obtain ⟨k,hk⟩:=Function.ne_iff.mp hne
        exact Set.disjoint_left.mp (lineGridCell_disjoint a hh (fun H=>hk (Fin.ext H))) (hx k) (hy k)
  cover:=by
    ext x
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    by_cases hx:x∈rectGridBox b a h N
    · have H:x∈⋃i:Fin d→Fin N,rectGridCell b a h i:=by rw [rectGridCell_cover b a hh];exact hx
      obtain ⟨i,hi⟩:=Set.mem_iUnion.mp H
      exact ⟨some i,hi⟩
    · exact ⟨none,hx⟩

def lineGridParent {N M:ℕ}(hM:0<M)(i:Fin (N*M)):Fin N:=
  ⟨i.val/M,(Nat.div_lt_iff_lt_mul hM).mpr i.isLt⟩
lemma lineGrid_refine (a:ℝ){h:ℝ}(hh:0<h){N M:ℕ}(hM:0<M)(i:Fin (N*M)):
    lineGridCell a (h/M) i ⊆ lineGridCell a h (lineGridParent hM i):=by
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hLeft:((i.val/M:ℕ):ℝ)*(M:ℝ) ≤ i.val:=by exact_mod_cast Nat.div_mul_le_self i.val M
  have hRight:(i.val:ℝ)+1 ≤ (((i.val/M:ℕ):ℝ)+1)*(M:ℝ):=by
    have H:=Nat.mod_lt i.val hM
    have HH:=Nat.mod_add_div i.val M
    have h: i.val+1 ≤ (i.val/M+1)*M:=by
      rw [Nat.add_mul,one_mul,Nat.mul_comm (i.val/M) M]
      omega
    exact_mod_cast h
  intro x hx
  change a+(i.val:ℝ)*(h/M) ≤ x∧x<a+((i.val:ℝ)+1)*(h/M) at hx
  change a+((i.val/M:ℕ):ℝ)*h ≤ x∧x<a+(((i.val/M:ℕ):ℝ)+1)*h
  have HL:=mul_le_mul_of_nonneg_right hLeft (show 0 ≤ h/M by positivity)
  have HR:=mul_le_mul_of_nonneg_right hRight (show 0 ≤ h/M by positivity)
  have he:(M:ℝ)*(h/M)=h:=by field_simp
  rw [mul_assoc,he] at HL
  rw [mul_assoc,he] at HR
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

def rectGridParent {d N M:ℕ}(hM:0<M):Option (Fin d→Fin (N*M))→Option (Fin d→Fin N):=
  Option.map (fun i j=>lineGridParent hM (i j))

lemma rectGridPartition_refinement {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)
    (N M:ℕ)(hM:0<M):
    refinesCells (rectGridPartition b a (h:=h/M) (by positivity) (N*M))
      (rectGridPartition b a hh N) (rectGridParent hM):=by
  intro i
  cases i with
  | none=>
    change (rectGridBox b a (h/M) (N*M))ᶜ ⊆ (rectGridBox b a h N)ᶜ
    have he:((N*M:ℕ):ℝ)*(h/M)=N*h:=by push_cast;field_simp;ring
    have he':rectGridBox b a (h/M) (N*M)=rectGridBox b a h N:=by unfold rectGridBox;rw [he]
    rw [he']
  | some i=>
    intro x hx
    exact fun j=>lineGrid_refine a hh hM (i j) (hx j)

end
end R339.CSWZ
