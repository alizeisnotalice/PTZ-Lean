import Caloric.ActualSelectionBoxTable
import Caloric.ActualSelectionGrid

/-! Actual labelled physical measure→box masses. The disjoint spatial
bins split every true label's time marginal. This proves the measure
receiver for eq:boxes without postulating a density for the full
space-time law. Only the actual conditional label-time marginal has
a density, as in the source. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Function Finset

variable {Z E:Type*}[MeasurableSpace Z][MeasurableSpace E][Fintype E][MeasurableSingletonClass E]

def selectionBoxEvent (x:Z→ℤ)(t:Z→ℝ)(R:ℝ)(u k:ℤ):Set Z :=
  {z|x z=u ∧ t z∈selectionTimeBin R k}

def selectionLabelEvent (x:Z→ℤ)(t:Z→ℝ)(e:Z→E)(R:ℝ)(u k:ℤ)(j:E):Set Z :=
  selectionBoxEvent x t R u k ∩ {z|e z=j}

lemma selectionBoxEvent_measurable {x:Z→ℤ}{t:Z→ℝ}(hx:Measurable x)(ht:Measurable t)
    (R:ℝ)(u k:ℤ):MeasurableSet (selectionBoxEvent x t R u k):=
  (measurableSet_eq_fun hx measurable_const).inter (ht (selectionTimeBin_measurable R k))

lemma selectionLabelEvent_measurable {x:Z→ℤ}{t:Z→ℝ}{e:Z→E}
    (hx:Measurable x)(ht:Measurable t)(he:Measurable e)(R:ℝ)(u k:ℤ)(j:E):
    MeasurableSet (selectionLabelEvent x t e R u k j):=
  (selectionBoxEvent_measurable hx ht R u k).inter (measurableSet_eq_fun he measurable_const)

lemma selectionLabelEvent_disjoint_label (x:Z→ℤ)(t:Z→ℝ)(e:Z→E)(R:ℝ)(u k:ℤ):
    Pairwise (Disjoint on selectionLabelEvent x t e R u k):=by
  intro a b hab
  change Disjoint (selectionLabelEvent x t e R u k a) (selectionLabelEvent x t e R u k b)
  rw [Set.disjoint_left]
  intro z ha hb
  exact hab (ha.2.symm.trans hb.2)

lemma selectionLabelEvent_disjoint_space (x:Z→ℤ)(t:Z→ℝ)(e:Z→E)(R:ℝ)(k:ℤ)(j:E):
    Pairwise (Disjoint on fun u=>selectionLabelEvent x t e R u k j):=by
  intro a b hab
  change Disjoint (selectionLabelEvent x t e R a k j) (selectionLabelEvent x t e R b k j)
  rw [Set.disjoint_left]
  intro z ha hb
  exact hab (ha.1.1.symm.trans hb.1.1)

lemma actual_selection_mass_split (μ:Measure Z)(x:Z→ℤ)(t:Z→ℝ)(e:Z→E)
    (hx:Measurable x)(ht:Measurable t)(he:Measurable e)(R:ℝ)(S:ℤ→Finset E)
    (hSupp:∀ᵐz∂μ,e z∈S (x z))(u k:ℤ):
    μ (selectionBoxEvent x t R u k)=∑j∈S u,μ (selectionLabelEvent x t e R u k j):=by
  classical
  have hAE:selectionBoxEvent x t R u k=ᵐ[μ]⋃j∈S u,selectionLabelEvent x t e R u k j:=by
    filter_upwards [hSupp] with z hz
    constructor
    · intro hBox
      refine mem_iUnion.mpr ⟨e z,mem_iUnion.mpr ⟨?_,hBox,rfl⟩⟩
      rwa [hBox.1] at hz
    · intro hIn
      obtain ⟨j,hj⟩:=mem_iUnion.mp hIn
      obtain ⟨_,hh⟩:=mem_iUnion.mp hj
      exact hh.1
  rw [measure_congr hAE,measure_biUnion_finset ((selectionLabelEvent_disjoint_label x t e R u k).set_pairwise (S u:Set E))
    (fun j _=>selectionLabelEvent_measurable hx ht he R u k j)]

lemma actual_selection_space_partition (μ:Measure Z)(x:Z→ℤ)(t:Z→ℝ)(e:Z→E)
    (hx:Measurable x)(ht:Measurable t)(he:Measurable e)(R:ℝ)(k:ℤ)(j:E):
    (∑'u,μ (selectionLabelEvent x t e R u k j))=μ {z|t z∈selectionTimeBin R k∧e z=j}:=by
  rw [←measure_iUnion (selectionLabelEvent_disjoint_space x t e R k j)
    (fun u=>selectionLabelEvent_measurable hx ht he R u k j)]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu⟩:=mem_iUnion.mp hz
    exact ⟨hu.1.2,hu.2⟩
  · intro hz
    exact mem_iUnion.mpr ⟨x z,⟨rfl,hz.1⟩,hz.2⟩

/-- Literal actual measurable partition energy: no full joint spatial
density is needed, and support contributes only the number of labels
meeting one spatial bin. -/
theorem actual_selection_measure_box_energy (μ:Measure Z)(x:Z→ℤ)(t:Z→ℝ)(e:Z→E)
    (hx:Measurable x)(ht:Measurable t)(he:Measurable e)(S:ℤ→Finset E)(M:ℕ)
    (hSupp:∀ᵐz∂μ,e z∈S (x z))(hCard:∀u,(S u).card≤M)
    (f:E→ℝ→ℝ≥0∞)(hf:∀j,Measurable (f j))
    (hDensity:∀j V,MeasurableSet V→μ {z|t z∈V∧e z=j}=∫⁻s in V,f j s)
    {R:ℝ}(hR:0<R){q:ℝ}(hq:1<q):
    (∑'i:ℤ×ℤ,(μ (selectionBoxEvent x t R i.1 i.2))^q)≤
      (M:ℝ≥0∞)^(q-1)*(ENNReal.ofReal (R^2))^(q-1)*(∑j,∫⁻s,(f j s)^q) := by
  apply actual_selection_box_table (fun u k j=>μ (selectionLabelEvent x t e R u k j))
    (fun u k=>μ (selectionBoxEvent x t R u k)) S M hCard
    (actual_selection_mass_split μ x t e hx ht he R S hSupp) f hf hR _ hq
  intro k j
  rw [actual_selection_space_partition μ x t e hx ht he R k j,hDensity j _ (selectionTimeBin_measurable R k)]

lemma selectionGridBox_event {R:ℝ}(hR:0<R)(i:SelectionGridIndex):
    selectionGridBox R i=selectionBoxEvent (fun z:SpaceTime 1=>⌊z.1 0/R⌋)
      (fun z=>timeValue z.2) R i.1 i.2:=by
  ext z
  change (⌊z.1 0/R⌋,⌊timeValue z.2/R^2⌋)=i↔_
  rcases i with ⟨u,k⟩
  rw [Prod.mk.injEq]
  exact and_congr_right' (selectionTimeBin_mem hR (timeValue z.2) k).symm

end Caloric.Actual
