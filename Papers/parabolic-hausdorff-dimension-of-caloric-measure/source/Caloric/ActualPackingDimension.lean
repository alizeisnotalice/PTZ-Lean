import Caloric.ActualDimensions
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Genuine packing premeasure and its countably stabilized measure
for arbitrary metric subsets; no replacement by upper box dimension.
The premeasure takes the supremum over finite disjoint open ball
packings, equivalent to countable packings by nonnegative sums. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory

section Metric
variable {X : Type*} [MetricSpace X]

def IsBallPacking (E : Set X) (δ : ℝ≥0) (A : Finset X) (r : X→ℝ≥0) : Prop :=
  (↑A : Set X)⊆E ∧ (∀ x∈A,0<r x ∧ r x≤δ) ∧
    (↑A : Set X).PairwiseDisjoint (fun x=>ball x (r x:ℝ))

/-- Literal diameter weights (2r)^s in the standard packing
premeasure, with actual disjoint balls. -/
def packingAtScale (s : ℝ≥0) (δ : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨆ (A : Finset X) (r : X→ℝ≥0) (_ : IsBallPacking E δ A r),
    ∑ x∈A,((↑(2*r x):ℝ≥0∞)^(s:ℝ))

def packingPremeasure (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0) (_ : 0<δ),packingAtScale s δ E

/-- Countable-cover stabilization: the packing outer-measure value.
The cover sets need not be Borel, exactly as required for packing
dimension rather than a box-dimension surrogate. -/
def packingOuter (s : ℝ≥0) (E : Set X) : ℝ≥0∞ :=
  ⨅ (A : ℕ→Set X) (_ : E⊆⋃ i,A i),∑' i,packingPremeasure s (A i)

def packingDimension (E : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : packingOuter s E=0),(s:ℝ≥0∞)

theorem packingAtScale_mono (s δ) {E F : Set X} (h : E⊆F) :
    packingAtScale s δ E≤packingAtScale s δ F := by
  apply iSup_le
  intro A
  apply iSup_le
  intro r
  apply iSup_le
  intro hr
  have hF : IsBallPacking F δ A r := ⟨hr.1.trans h,hr.2⟩
  exact le_iSup_of_le A (le_iSup_of_le r (le_iSup (fun _ : IsBallPacking F δ A r=>∑ x∈A,((↑(2*r x):ℝ≥0∞)^(s:ℝ))) hF))

theorem packingPremeasure_mono (s : ℝ≥0) {E F : Set X} (h : E⊆F) :
    packingPremeasure s E≤packingPremeasure s F := by
  unfold packingPremeasure
  apply le_iInf
  intro δ
  apply le_iInf
  intro hδ
  exact (iInf_le_of_le δ (iInf_le _ hδ)).trans (packingAtScale_mono s δ h)

theorem packingOuter_eq_top_of_positive_members
    [MeasurableSpace X] (μ : Measure X) {E : Set X} {s : ℝ≥0}
    (hE : 0<μ E)
    (h : ∀ F⊆E,0<μ F→packingPremeasure s F=∞) :
    packingOuter s E=∞ := by
  apply top_unique
  unfold packingOuter
  apply le_iInf
  intro A
  apply le_iInf
  intro hA
  have hcover : E⊆⋃ i,E∩A i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hA hx)
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have hp : ∃ i,0<μ (E∩A i) := by
    by_contra! hn
    have hh := (measure_mono hcover).trans (measure_iUnion_le (μ:=μ) (fun i=>E∩A i))
    have hzero : ∑' i,μ (E∩A i)=0 := by
      have he : (fun i=>μ (E∩A i))=0 := funext (fun i=>nonpos_iff_eq_zero.mp (hn i))
      rw [he];simp
    rw [hzero] at hh
    exact hE.not_ge hh
  obtain ⟨i,hi⟩ := hp
  have hInf := h (E∩A i) inter_subset_left hi
  have hInf' := packingPremeasure_mono s (inter_subset_right : E∩A i⊆A i)
  rw [hInf] at hInf'
  exact hInf'.trans (le_tsum (fun i=>packingPremeasure s (A i)) i)

theorem packingDimension_ge_of_outer_top {E : Set X} {d : ℝ≥0}
    (h : ∀ s<d,packingOuter s E=∞) :
    (d:ℝ≥0∞)≤packingDimension E := by
  unfold packingDimension
  apply le_iInf
  intro s
  apply le_iInf
  intro hs
  by_contra! hn
  have ht := h s (by exact_mod_cast hn)
  rw [hs] at ht
  exact ENNReal.zero_ne_top ht

theorem packingNumber_finite_of_totallyBounded {E : Set X}
    (hE : TotallyBounded E) {r : ℝ≥0} (hr : 0<r) :
    packingNumber r E≠⊤ := by
  obtain ⟨A,hs,hA,hcov⟩ := exists_finite_isCover_of_totallyBounded
    (show r/2≠0 by positivity) hE
  have h := (packingNumber_two_mul_le_externalCoveringNumber (r/2) E).trans hcov.externalCoveringNumber_le_encard
  rw [show 2*(r/2)=r by ring] at h
  exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hA) h

/-- True separated packing centers with a closed ball cover, obtained
from the finite maximum rather than a hypothetical net. -/
theorem finite_maximal_packing {E : Set X} (hE : TotallyBounded E)
    {r : ℝ≥0} (hr : 0<r) :
    ∃ A : Finset X,(↑A : Set X)⊆E ∧ IsSeparated (r:ℝ≥0∞) (↑A : Set X) ∧
      IsCover r E (↑A : Set X) := by
  let C := maximalSeparatedSet r E
  have hfin := packingNumber_finite_of_totallyBounded hE hr
  have hC : C.Finite := Set.encard_ne_top_iff.mp
    (by rw [show C=maximalSeparatedSet r E from rfl,encard_maximalSeparatedSet hfin];exact hfin)
  refine ⟨hC.toFinset,?_,?_,?_⟩
  · rw [hC.coe_toFinset];exact maximalSeparatedSet_subset
  · rw [hC.coe_toFinset];exact isSeparated_maximalSeparatedSet
  · rw [hC.coe_toFinset];exact isCover_maximalSeparatedSet hfin

theorem equal_thirdRadius_ballPacking {E : Set X} {A : Finset X}
    {r δ : ℝ≥0} (hr : 0<r) (hδ : r/3≤δ) (hA : (↑A : Set X)⊆E)
    (hsep : IsSeparated (r:ℝ≥0∞) (↑A : Set X)) :
    IsBallPacking E δ A (fun _=>r/3) := by
  refine ⟨hA,fun x hx=>⟨by positivity,hδ⟩,?_⟩
  intro x hx y hy hxy
  apply ball_disjoint_ball
  have hd : (r:ℝ)<dist x y := by
    have he : (r:ℝ≥0∞)<edist x y := hsep hx hy hxy
    rw [edist_dist] at he
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0≤(r:ℝ) by positivity)).mp (by simpa using he)
  push_cast
  linarith

variable [MeasurableSpace X] [BorelSpace X]

/-- A genuine finite centered packing has mass large enough to cover
a positive outer-measure set, including nonmeasurable subsets. -/
theorem finite_packing_mass_bound (μ : Measure X) {E : Set X}
    {A : Finset X} {r : ℝ≥0} (hr : 0<r)
    (hcov : IsCover r E (↑A : Set X)) {q : ℝ≥0∞}
    (hm : ∀ x∈A,μ (ball x (2*(r:ℝ)))≤q) :
    μ E≤(A.card:ℝ≥0∞)*q := by
  have hsub : E⊆⋃ x∈A,ball x (2*(r:ℝ)) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcov hx
    refine mem_iUnion₂.mpr ⟨y,hy,?_⟩
    rw [mem_ball]
    have hd : dist x y≤(r:ℝ) := by
      have h := hxy
      change edist x y≤(r:ℝ≥0∞) at h
      rw [edist_dist] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (by simpa using h)
    linarith
  calc
    μ E≤μ (⋃ x∈A,ball x (2*(r:ℝ))) := measure_mono hsub
    _≤∑ x∈A,μ (ball x (2*(r:ℝ))) := measure_biUnion_finset_le _ _
    _≤∑ x∈A,q := Finset.sum_le_sum hm
    _=(A.card:ℝ≥0∞)*q := by simp [nsmul_eq_mul]

/-- Generic rigorous packing lower at arbitrarily small radii.
The only quantitative hypothesis is a true measure ball bound and
its scalar rate. The conclusion is the actual packing premeasure,
without any box-dimension or measurable-cover relaxation. -/
theorem packingPremeasure_top_of_sparse_mass (μ : Measure X)
    {E F : Set X} (hF : F⊆E) (hE : TotallyBounded E) (hpos : 0<μ F)
    {s : ℝ≥0} (r : ℕ→ℝ≥0) (q : ℕ→ℝ≥0∞)
    (hr : ∀ j,0<r j) (hq : ∀ j,q j≠0 ∧ q j≠∞)
    (hm : ∀ j, ∀ x∈E,μ (ball x (2*(r j:ℝ)))≤q j)
    (hsmall : Tendsto r atTop (𝓝 0))
    (hRate : ∀ K : ℝ≥0,∀ᶠ j in atTop,
      (K:ℝ≥0∞)*q j≤μ F*((↑(2*(r j/3)):ℝ≥0∞)^(s:ℝ))) :
    packingPremeasure s F=∞ := by
  apply top_unique
  unfold packingPremeasure
  apply le_iInf
  intro δ
  apply le_iInf
  intro hδ
  apply top_le_iff.mpr
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro K
  have hδev : ∀ᶠ j in atTop,r j<δ := hsmall.eventually_lt_const hδ
  obtain ⟨j,hjδ,hjR⟩ := (hδev.and (hRate K)).exists
  obtain ⟨A,hA,hsep,hcov⟩ := finite_maximal_packing (hE.subset hF) (hr j)
  have hmA := finite_packing_mass_bound μ (hr j) hcov
    (fun x hx=>hm j x (hF (hA hx)))
  have hrad : r j/3≤δ := (div_le_self (show 0≤r j from zero_le) (by norm_num)).trans hjδ.le
  have hp := equal_thirdRadius_ballPacking (hr j) hrad hA hsep
  have hle : (∑ x∈A,((↑(2*(r j/3)):ℝ≥0∞)^(s:ℝ)))≤packingAtScale s δ F :=
    le_iSup_of_le A (le_iSup_of_le (fun _=>r j/3) (le_iSup (fun _ : IsBallPacking F δ A (fun _=>r j/3)=>∑ x∈A,((↑(2*(r j/3)):ℝ≥0∞)^(s:ℝ))) hp))
  let w : ℝ≥0∞ := ((↑(2*(r j/3)):ℝ≥0∞)^(s:ℝ))
  have hmul : (K:ℝ≥0∞)*q j≤((A.card:ℝ≥0∞)*w)*q j := by
    calc
      _≤μ F*w := hjR
      _≤((A.card:ℝ≥0∞)*q j)*w := mul_le_mul_left hmA _
      _=((A.card:ℝ≥0∞)*w)*q j := by ac_rfl
  have hk : (K:ℝ≥0∞)≤(A.card:ℝ≥0∞)*w :=
    (ENNReal.mul_le_mul_iff_left (hq j).1 (hq j).2).mp hmul
  exact hk.trans (by simpa [w,nsmul_eq_mul] using hle)

end Metric

end Caloric.Actual
