import GridSqrt.TransitionLaw
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.ENNReal.BigOperators

/-! Actual finite independent product rectangles, conditional product law,
and exact counted-pattern binomial probability. Draft proof source. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

universe u v
variable {ι : Type u} [Fintype ι]
  {X : ι→Type v} [∀ i,MeasurableSpace (X i)]
  (μ : ∀ i,Measure (X i)) [∀ i,IsProbabilityMeasure (μ i)]

/-- Genuine conditional product law on a measurable rectangle with all
coordinate conditions having positive probability. -/
theorem conditional_pi_rectangle (A : ∀ i,Set (X i))
    (hA : ∀ i,MeasurableSet (A i)) (hA0 : ∀ i,μ i (A i)≠0) :
    cond (Measure.pi μ) (Set.univ.pi A)=
      Measure.pi (fun i=>cond (μ i) (A i)) := by
  letI (i : ι) : IsProbabilityMeasure (cond (μ i) (A i)) :=
    cond_isProbabilityMeasure (hA0 i)
  symm
  apply Measure.pi_eq
  intro B hB
  rw [cond_apply (MeasurableSet.univ_pi hA)]
  have he : Set.univ.pi A ∩ Set.univ.pi B =
      Set.univ.pi (fun i=>A i∩B i) := by
    ext w
    simp [Set.mem_pi,forall_and]
  rw [he,Measure.pi_pi,Measure.pi_pi]
  simp_rw [cond_apply (hA _)]
  rw [Finset.prod_mul_distrib,ENNReal.prod_inv_distrib]
  exact fun _ _ j _ _ => Or.inr (measure_ne_top _ _)

/-- Actual index pattern of occurrences, restricted to an arbitrary
finite selection S. No artificial binomial random variable. -/
def occurrencePattern (S : Finset ι) (A : ∀ i,Set (X i)) (w : ∀ i,X i) :
    Finset ι := S.filter (fun i=>w i∈A i)

def occurrenceCount (S : Finset ι) (A : ∀ i,Set (X i)) (w : ∀ i,X i) :
    ℕ := (occurrencePattern S A w).card

def exactPattern (S D : Finset ι) (A : ∀ i,Set (X i)) : Set (∀ i,X i) :=
  {w | occurrencePattern S A w=D}

def patternRectangle (S D : Finset ι) (A : ∀ i,Set (X i)) (i : ι) : Set (X i) :=
  if i∈D then A i else if i∈S then (A i)ᶜ else Set.univ

theorem exactPattern_eq {S D : Finset ι} (hD : D⊆S) (A : ∀ i,Set (X i)) :
    exactPattern S D A=Set.univ.pi (patternRectangle S D A) := by
  ext w
  constructor
  · intro hw i _
    change occurrencePattern S A w=D at hw
    unfold patternRectangle
    by_cases hi : i∈D
    · rw [if_pos hi]
      have h' : i∈occurrencePattern S A w := by rwa [hw]
      exact (Finset.mem_filter.mp h').2
    · rw [if_neg hi]
      by_cases his : i∈S
      · rw [if_pos his]
        intro ha
        exact hi (by rw [←hw]; exact Finset.mem_filter.mpr ⟨his,ha⟩)
      · rw [if_neg his]
        exact Set.mem_univ _
  · intro hw
    change occurrencePattern S A w=D
    ext i
    have h := hw i (Set.mem_univ _)
    unfold patternRectangle at h
    unfold occurrencePattern
    rw [Finset.mem_filter]
    by_cases hi : i∈D
    · rw [if_pos hi] at h
      simp [hi,hD hi,h]
    · rw [if_neg hi] at h
      by_cases his : i∈S
      · rw [if_pos his] at h
        have hn : w i∉A i := h
        simp [hi,his,hn]
      · simp [hi,his]

theorem exactPattern_measurable {S D : Finset ι} (hD : D⊆S)
    (A : ∀ i,Set (X i)) (hA : ∀ i,MeasurableSet (A i)) :
    MeasurableSet (exactPattern S D A) := by
  rw [exactPattern_eq hD]
  apply MeasurableSet.univ_pi
  intro i
  unfold patternRectangle
  split_ifs <;> first | exact hA i | exact (hA i).compl | exact MeasurableSet.univ

/-- Exact product probability of every D-pattern among selected coordinates
when selected coordinate events have common probability p. -/
theorem exactPattern_real {S D : Finset ι} (hD : D⊆S)
    (A : ∀ i,Set (X i)) (hA : ∀ i,MeasurableSet (A i))
    {p : ℝ} (hp : ∀ i∈S,(μ i).real (A i)=p) :
    (Measure.pi μ).real (exactPattern S D A)=
      p^D.card*(1-p)^(S.card-D.card) := by
  rw [exactPattern_eq hD,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have he (i : ι) : ((μ i) (patternRectangle S D A i)).toReal =
      if i∈D then p else if i∈S then 1-p else 1 := by
    unfold patternRectangle
    by_cases hi : i∈D
    · rw [if_pos hi,if_pos hi]
      exact hp i (hD hi)
    · rw [if_neg hi,if_neg hi]
      by_cases his : i∈S
      · rw [if_pos his,if_pos his,←Measure.real,
          measureReal_compl (hA i),hp i his,probReal_univ]
      · simp [his]
  simp_rw [he]
  rw [Finset.prod_ite,Finset.prod_const]
  have he' : ∏ i∈Finset.univ.filter (fun i=>i∉D),
      (if i∈S then 1-p else 1) = ∏ i∈S\D,(1-p:ℝ) := by
    rw [←Finset.prod_filter]
    congr 1
    ext i
    simp [and_comm]
  rw [he',Finset.prod_const,Finset.card_sdiff_of_subset hD]
  simp

/-- A counted-pattern event is a disjoint finite union over the k-element
subsets of the actual selected index set S. -/
theorem occurrenceCount_real (S : Finset ι) (A : ∀ i,Set (X i))
    (hA : ∀ i,MeasurableSet (A i)) {p : ℝ}
    (hp : ∀ i∈S,(μ i).real (A i)=p) (k : ℕ) :
    (Measure.pi μ).real {w | occurrenceCount S A w=k} =
      (S.card.choose k:ℝ)*p^k*(1-p)^(S.card-k) := by
  classical
  have hs (D : Finset ι) (hD : D∈S.powersetCard k) : D⊆S :=
    (Finset.mem_powersetCard.mp hD).1
  have hc (D : Finset ι) (hD : D∈S.powersetCard k) : D.card=k :=
    (Finset.mem_powersetCard.mp hD).2
  have he : {w | occurrenceCount S A w=k} =
      ⋃ D∈S.powersetCard k, exactPattern S D A := by
    ext w
    constructor
    · intro hw
      refine mem_iUnion.mpr ⟨occurrencePattern S A w,mem_iUnion.mpr ⟨?_,rfl⟩⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,hw⟩
    · intro hw
      simp only [mem_iUnion] at hw
      obtain ⟨D,hD,hw⟩ := hw
      change occurrencePattern S A w=D at hw
      change (occurrencePattern S A w).card=k
      rw [hw,hc D hD]
  have hDisj : Set.PairwiseDisjoint (↑(S.powersetCard k) : Set (Finset ι))
      (fun D=>exactPattern S D A) := by
    intro D hD E hE hne
    change Disjoint (exactPattern S D A) (exactPattern S E A)
    rw [Set.disjoint_left]
    intro w hwD hwE
    exact hne (hwD.symm.trans hwE)
  rw [he,measureReal_biUnion_finset hDisj
    (fun D hD=>exactPattern_measurable (hs D hD) A hA)
    (fun D hD=>measure_ne_top _ _)]
  calc
    _ = ∑ D∈S.powersetCard k,p^k*(1-p)^(S.card-k) := by
      apply Finset.sum_congr rfl
      intro D hD
      rw [exactPattern_real μ (hs D hD) A hA hp,hc D hD]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard];ring

end GridSqrt
