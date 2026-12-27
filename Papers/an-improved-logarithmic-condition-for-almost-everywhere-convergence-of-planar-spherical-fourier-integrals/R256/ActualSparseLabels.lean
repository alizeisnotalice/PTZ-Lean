import R256.ActualSparsePhysicalInput

/-! Split the actual generated random stopping nodes into deterministic
time labels, preserving genuine adaptedness, disjoint good masks,
and the half-mass test, without assuming an abstract sparse family. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {H : Type*} [NormedAddCommGroup H]

abbrev SparseLabel (N : ℕ) := Fin (N+1) × Fin (N+1)

def sparseLabelA (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) : Set Ω :=
  {x|sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val}

def sparseLabelE (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) : Set Ω :=
  sparseLabelA m F K N i∩sparseGood m F K N i.1.val

theorem sparseLabelA_subset_active (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    sparseLabelA m F K N i⊆sparseActive m F K N i.1.val := by
  intro x hx
  change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val≤N
  change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at hx
  rw [hx]
  exact Nat.le_of_lt_succ i.2.isLt

theorem sparseLabelE_pairwiseDisjoint (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (sparseLabelE m F K N)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro x hi hj
  by_cases he : i.1=j.1
  · have h1 := hi.1
    have h2 := hj.1
    change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at h1
    change sparseStop (fun t=>m t x) (fun t=>F t x) K N j.1.val=j.2.val at h2
    rw [he] at h1
    exact hij (Prod.ext he (Fin.ext (h1.symm.trans h2)))
  · have hd := sparseGood_pairwiseDisjoint m F K N (show i.1.val≠j.1.val from fun H=>he (Fin.ext H))
    exact Set.disjoint_left.mp hd hi.2 hj.2

section Measurable
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem sparseLabelA_measurable (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    MeasurableSet[filt i.2.val] (sparseLabelA m F K N i) :=
  (sparseStop_isStoppingTime filt m F hm hF K N i.1.val).measurableSet_eq_of_countable i.2.val

theorem sparseLabelE_measurable (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ) (i : SparseLabel N) :
    MeasurableSet (sparseLabelE m F K N i) := by
  apply ((filt.le _) _ (sparseLabelA_measurable filt m F hm hF K N i)).inter
  exact ((filt.le N) _ ((sparseStop_isStoppingTime filt m F hm hF K N i.1.val) N)).diff
    ((filt.le N) _ ((sparseStop_isStoppingTime filt m F hm hF K N (i.1.val+1)) N))

/-- The deterministic-label budget has exactly half the mass, with
no conditional independence of the generated stopping family assumed. -/
theorem sparseLabel_half_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hm : ∀ n,Measurable[filt n] (m n))
    (hF : ∀ n,Measurable[filt n] (F n)) (K : ℝ) (N : ℕ)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[filt s] D→
      μ (D∩{x|sparseNext (fun t=>m t x) (fun t=>F t x) K N s≤N})≤(1/2:ℝ≥0∞)*μ D)
    (i : SparseLabel N) (D : Set Ω) (hD : MeasurableSet[filt i.2.val] D) :
    (1/2:ℝ≥0∞)*μ (D∩sparseLabelA m F K N i)≤μ (D∩sparseLabelE m F K N i) := by
  let A := sparseLabelA m F K N i
  let B := sparseActive m F K N (i.1.val+1)
  let W := {x|sparseNext (fun t=>m t x) (fun t=>F t x) K N i.2.val≤N}
  have hA : MeasurableSet[filt i.2.val] A := sparseLabelA_measurable filt m F hm hF K N i
  have hB : MeasurableSet B := (filt.le N) _ ((sparseStop_isStoppingTime filt m F hm hF K N (i.1.val+1)) N)
  have he : D∩A∩B=D∩A∩W := by
    ext x
    constructor
    · rintro ⟨⟨hd,ha⟩,hb⟩
      refine ⟨⟨hd,ha⟩,?_⟩
      change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at ha
      change sparseNext (fun t=>m t x) (fun t=>F t x) K N
        (sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val)≤N at hb
      rwa [ha] at hb
    · rintro ⟨⟨hd,ha⟩,hw⟩
      refine ⟨⟨hd,ha⟩,?_⟩
      change sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val=i.2.val at ha
      change sparseNext (fun t=>m t x) (fun t=>F t x) K N
        (sparseStop (fun t=>m t x) (fun t=>F t x) K N i.1.val)≤N
      rwa [ha]
  have hBad := hlocal i.2.val (Nat.le_of_lt_succ i.2.isLt) (D∩A) (hD.inter hA)
  change μ (D∩A∩W)≤(1/2:ℝ≥0∞)*μ (D∩A) at hBad
  rw [←he] at hBad
  have hGood : D∩sparseLabelE m F K N i=(D∩A)\(D∩A∩B) := by
    ext x
    change x∈D∩(A∩sparseGood m F K N i.1.val) ↔_
    have hs := sparseLabelA_subset_active m F K N i
    simp only [sparseGood,mem_inter_iff,mem_diff]
    change ((x∈D)∧((x∈A)∧(x∈sparseActive m F K N i.1.val ∧ x∉B)))↔_
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      exact ⟨⟨h1,h2⟩,fun H=>h4 H.2⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h2,hs h2,fun H=>h3 ⟨⟨h1,h2⟩,H⟩⟩
  rw [hGood,measure_diff inter_subset_left
    (((filt.le _) _ (hD.inter hA)).inter hB).nullMeasurableSet (measure_ne_top μ _)]
  have hh : (1/2:ℝ≥0∞)=1-(1/2) := by norm_num
  rw [hh,ENNReal.sub_mul (fun _ _=>measure_ne_top μ _),one_mul]
  exact tsub_le_tsub_left hBad _
end Measurable

/-- The scalar finite sparse operator on the actual deterministic labels
is exactly the mass paid by the generated random stopping recursion. -/
theorem actual_sparse_label_sum (μ : Measure Ω) (filt : Filtration ℕ m0)
    (m : ℕ→Ω→H) (g : Ω→ℝ) (K : ℝ) (N : ℕ) (x : Ω) :
    actualSparseAveraging μ filt (fun i:SparseLabel N=>i.2.val)
      (sparseLabelA m (fun t=>μ[g|filt t]) K N) g x=
      sparseNodeMass (fun t=>m t x) (fun t=>μ[g|filt t] x) K N := by
  let τ := fun j=>sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j
  let F := fun t=>μ[g|filt t] x
  unfold actualSparseAveraging
  rw [Fintype.sum_prod_type]
  have he (j:Fin (N+1)) : (∑ s:Fin (N+1),
      (sparseLabelA m (fun t=>μ[g|filt t]) K N (j,s)).indicator (μ[g|filt s.val]) x)=
        if τ j.val≤N then F (τ j.val) else 0 := by
    by_cases h : τ j.val≤N
    · let s : Fin (N+1) := ⟨τ j.val,Nat.lt_succ_of_le h⟩
      rw [if_pos h]
      rw [Finset.sum_eq_single s]
      · simp [sparseLabelA,s,τ,F]
      · intro a ha hna
        have H : τ j.val≠a.val := by intro hh; exact hna (Fin.ext hh.symm)
        simp [sparseLabelA,←show τ j.val=sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j.val from rfl,H]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro s _
      have H : τ j.val≠s.val := by
        intro hh
        exact h (hh ▸ Nat.le_of_lt_succ s.isLt)
      simp [sparseLabelA,←show τ j.val=sparseStop (fun t=>m t x) (fun t=>μ[g|filt t] x) K N j.val from rfl,H]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun t=>if τ t≤N then F (τ t) else 0) (N+1)]
  rfl

end
end R256.Actual
