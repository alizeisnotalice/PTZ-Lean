import R407.ActualHaar

/-! Borel orbit transversal from least isolating basis element. This is an
alternative to the Frobenius/lexicographic selection of Lemma 2.1. -/
namespace R407
open Set MeasureTheory TopologicalSpace Function
noncomputable section
open Classical

section Generic
variable {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable (act : Γ → X → X)
  (hone : ∀ x,act 1 x=x)
  (hmul : ∀ g h x,act (g*h) x=act g (act h x))
  (hc : ∀ g,Continuous (act g))
variable (A : Set X)
  (hA : MeasurableSet A)
  (hstable : ∀ g x,x ∈ A → act g x ∈ A)
  (hiso : ∀ x ∈ A, ∃ U:Set X, IsOpen U ∧ x ∈ U ∧ ∀ g:Γ,g ≠ 1 → act g x ∉ U)

/-- A countable basis enumeration, allowing harmless repetitions. -/
lemma countableBasis_seq [Nonempty X] :
    ∃ B : ℕ → Set X, (∀ n,IsOpen (B n)) ∧
      ∀ U:Set X,IsOpen U → ∀ x ∈ U, ∃ n,x ∈ B n ∧ B n ⊆ U := by
  have hb : (countableBasis X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U,hU,_,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open (show x ∈ (univ:Set X) by simp) isOpen_univ
    exact ⟨U,hU⟩
  obtain ⟨B,hB⟩ := (countable_countableBasis X).exists_eq_range hb
  refine ⟨B,?_,?_⟩
  · intro n
    exact isOpen_of_mem_countableBasis (by rw [hB]; exact mem_range_self n)
  · intro U hU x hx
    obtain ⟨V,hV,hxV,hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hU
    rw [hB] at hV
    obtain ⟨n,rfl⟩ := hV
    exact ⟨n,hxV,hVU⟩

def isolatingCell (B : ℕ → Set X) (n:ℕ) : Set X := by
  classical
  exact B n ∩ ⋂ g:Γ, if g = 1 then univ else (act g ⁻¹' B n)ᶜ

lemma mem_isolatingCell (B : ℕ → Set X) (n:ℕ) (x:X) :
    x ∈ isolatingCell act B n ↔ x ∈ B n ∧ ∀ g:Γ,g ≠ 1 → act g x ∉ B n := by
  simp only [isolatingCell,mem_inter_iff,mem_iInter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun g hg=>?_⟩
    simpa [hg] using h g
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun g=>?_⟩
    by_cases hg:g = 1
    · simp [hg]
    · simpa [hg] using h g hg

include hc in
lemma measurable_isolatingCell (B : ℕ → Set X) (hB : ∀n,IsOpen (B n)) (n:ℕ) :
    MeasurableSet (isolatingCell act B n) := by
  unfold isolatingCell
  apply (hB n).measurableSet.inter
  apply MeasurableSet.iInter
  intro g
  split_ifs
  · exact MeasurableSet.univ
  · exact ((hB n).measurableSet.preimage (hc g).measurable).compl

def chosenCell (B : ℕ → Set X) (n:ℕ) : Set X :=
  A ∩ isolatingCell act B n ∩ ⋂ m:Fin n,⋂ g:Γ,(act g ⁻¹' isolatingCell act B m)ᶜ

def chosenDomain (B : ℕ → Set X) : Set X := ⋃ n,chosenCell act A B n

lemma mem_chosenCell (B:ℕ → Set X) (n:ℕ) (x:X) :
    x ∈ chosenCell act A B n ↔ x ∈ A ∧ x ∈ isolatingCell act B n ∧
      ∀ m:ℕ,m < n → ∀ g:Γ,act g x ∉ isolatingCell act B m := by
  simp only [chosenCell,mem_inter_iff,mem_iInter,mem_compl_iff,mem_preimage]
  constructor
  · rintro ⟨⟨ha,hx⟩,h⟩
    exact ⟨ha,hx,fun m hm g=>h ⟨m,hm⟩ g⟩
  · rintro ⟨ha,hx,h⟩
    exact ⟨⟨ha,hx⟩,fun m g=>h m m.isLt g⟩

include hc hA in
lemma measurable_chosenDomain (B:ℕ → Set X) (hB:∀ n,IsOpen (B n)) :
    MeasurableSet (chosenDomain act A B) := by
  apply MeasurableSet.iUnion
  intro n
  unfold chosenCell
  refine (hA.inter (measurable_isolatingCell act hc B hB n)).inter ?_
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro g
  exact ((measurable_isolatingCell act hc B hB m).preimage (hc g).measurable).compl

include hone hmul hstable hiso in
lemma chosen_exists (B:ℕ → Set X) (hbase:∀ U:Set X,IsOpen U → ∀x ∈ U,∃n,x ∈ B n ∧ B n ⊆ U)
    {x:X} (hx:x ∈ A) :
    ∃ g:Γ,act g x ∈ chosenDomain act A B := by
  obtain ⟨U,hU,hxU,hisoU⟩ := hiso x hx
  obtain ⟨n,hxn,hsubset⟩ := hbase U hU x hxU
  have hex : ∃ n:ℕ,∃g:Γ,act g x ∈ isolatingCell act B n := by
    refine ⟨n,1,?_⟩
    rw [hone,mem_isolatingCell]
    exact ⟨hxn,fun g hg h=>hisoU g hg (hsubset h)⟩
  obtain ⟨g,hg⟩ := Nat.find_spec hex
  refine ⟨g,mem_iUnion.mpr ⟨Nat.find hex,(mem_chosenCell act A B _ _).mpr ⟨hstable g x hx,hg,?_⟩⟩⟩
  intro m hm a ha
  apply (Nat.find_min hex hm)
  exact ⟨a*g,by rwa [hmul]⟩

include hone hmul in
lemma chosen_unique (B:ℕ → Set X) {x:X} {g:Γ}
    (hx:x ∈ chosenDomain act A B) (hg:act g x ∈ chosenDomain act A B) : g = 1 := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hg
  obtain ⟨hxA,hxI,hxmin⟩ := (mem_chosenCell act A B n x).mp hn
  obtain ⟨hyA,hyI,hymin⟩ := (mem_chosenCell act A B m _).mp hm
  have hnm : n ≤ m := by
    by_contra! h
    apply hxmin m h g
    exact hyI
  have hmn : m ≤ n := by
    by_contra! h
    apply hymin n h g⁻¹
    rwa [← hmul,inv_mul_cancel,hone]
  have he : n=m := le_antisymm hnm hmn
  subst m
  by_cases he : g = 1
  · exact he
  · exfalso
    exact ((mem_isolatingCell act B n x).mp hxI).2 g he ((mem_isolatingCell act B n _).mp hyI).1

include hone hmul hc hA hstable hiso in
/-- Genuine measurable transversal of the free action on A. -/
theorem actual_Borel_transversal [Nonempty X] :
    ∃ D:Set X, MeasurableSet D ∧ D ⊆ A ∧
      (∀ x ∈ A,∃ g:Γ, act g x ∈ D) ∧
      ∀ x ∈ D,∀g:Γ,act g x ∈ D → g = 1 := by
  obtain ⟨B,hB,hbase⟩ := countableBasis_seq (X:=X)
  refine ⟨chosenDomain act A B,measurable_chosenDomain act hc A hA B hB,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ((mem_chosenCell act A B n x).mp hn).1
  · exact fun x hx=>chosen_exists act hone hmul A hstable hiso B hbase hx
  · exact fun x hx g hg=>chosen_unique act hone hmul A B hx hg

end Generic
end
end R407
