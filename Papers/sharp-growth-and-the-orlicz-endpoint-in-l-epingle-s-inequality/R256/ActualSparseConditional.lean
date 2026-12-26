import R256.ActualSparseDomination

/-! Exact transfer from deterministic-start conditional crossing budgets
to the random stopping sigma-algebra and the disjoint sparse sets of the
actual recursion. No sparsity or model is assumed for the generated
random family. The local deterministic-start weak estimate remains the
input to this transfer. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω H : Type*} {mspace : MeasurableSpace Ω} [NormedAddCommGroup H]

def sparseActive (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) : Set Ω :=
  {ω | sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j≤N}

def sparseGood (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) : Set Ω :=
  sparseActive m F K N j\sparseActive m F K N (j+1)

theorem sparseActive_succ_subset (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N j : ℕ) :
    sparseActive m F K N (j+1)⊆sparseActive m F K N j := by
  intro ω h
  by_contra H
  have hle := sparseStop_le_sentinel (fun t=>m t ω) (fun t=>F t ω) K N j
  change ¬sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j≤N at H
  have he : sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j=N+1 := by omega
  change sparseNext (fun t=>m t ω) (fun t=>F t ω) K N
      (sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j)≤N at h
  rw [he,sparseNext_sentinel_fixed] at h
  omega

theorem sparseActive_antitone (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Antitone (sparseActive m F K N) := antitone_nat_of_succ_le (sparseActive_succ_subset m F K N)

theorem sparseGood_pairwiseDisjoint (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (K : ℝ) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (sparseGood m F K N)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with H|H
  · exact hi.2 (sparseActive_antitone m F K N (Nat.succ_le_of_lt H) hj.1)
  · exact hj.2 (sparseActive_antitone m F K N (Nat.succ_le_of_lt H) hi.1)

section Measurable
variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem sparse_random_conditional_budget (μ : Measure Ω) (f : Filtration ℕ mspace)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ) (hM : ∀ n,Measurable[f n] (m n))
    (hF : ∀ n,Measurable[f n] (F n)) (K : ℝ) (N j : ℕ) (q : ℝ≥0∞)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[f s] D →
      μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤q*μ D)
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace] D) :
    μ (D∩sparseActive m F K N (j+1))≤q*μ (D∩sparseActive m F K N j) := by
  let σ := fun ω=>sparseStop (fun t=>m t ω) (fun t=>F t ω) K N j
  let hσ := sparseStop_isStoppingTime f m F hM hF K N j
  let D' := fun s : Fin (N+1)=>D∩{ω | σ ω=s.val}
  let W := fun s : Fin (N+1)=>{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s.val≤N}
  have hD' (s : Fin (N+1)) : MeasurableSet[f s.val] (D' s) :=
    (hσ.measurableSet_inter_eq_iff D s.val).1 (hD.inter (hσ.measurableSet_eq_of_countable' s.val))
  have hDs (s : Fin (N+1)) : MeasurableSet (D' s) := (f.le _) _ (hD' s)
  have hWs (s : Fin (N+1)) : MeasurableSet (W s) := (f.le N) _
    ((sparseNext_isStoppingTime f m F hM hF K N (fun _=>s.val) (isStoppingTime_const f s.val)) N)
  have hdisj : Pairwise (Function.onFun Disjoint D') := by
    intro s t hst
    rw [Function.onFun,Set.disjoint_left]
    intro ω hs ht
    exact hst (Fin.ext (hs.2.symm.trans ht.2))
  have hdisjW : Pairwise (Function.onFun Disjoint (fun s=>D' s∩W s)) := by
    intro s t hst
    exact (hdisj hst).mono inter_subset_left inter_subset_left
  have hEq : D∩sparseActive m F K N j=⋃ s : Fin (N+1),D' s := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,D',sparseActive,mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨⟨σ ω,by exact Nat.lt_succ_of_le h2⟩,h1,rfl⟩
    · rintro ⟨s,h1,h2⟩
      refine ⟨h1,?_⟩
      change σ ω≤N
      rw [h2]
      exact Nat.le_of_lt_succ s.isLt
  have hEq' : D∩sparseActive m F K N (j+1)=⋃ s : Fin (N+1),D' s∩W s := by
    ext ω
    simp only [mem_inter_iff,mem_iUnion,D',W,sparseActive,mem_setOf_eq]
    constructor
    · rintro ⟨h1,h2⟩
      have h3 : σ ω≤N := sparseActive_succ_subset m F K N j h2
      exact ⟨⟨σ ω,by omega⟩,⟨h1,rfl⟩,h2⟩
    · rintro ⟨s,⟨h1,h2⟩,h3⟩
      refine ⟨h1,?_⟩
      change sparseNext (fun t=>m t ω) (fun t=>F t ω) K N (σ ω)≤N
      rwa [h2]
  rw [hEq,hEq',measure_iUnion hdisj hDs,
    measure_iUnion hdisjW (fun s=>(hDs s).inter (hWs s)),←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun s=>hlocal s.val (Nat.le_of_lt_succ s.isLt) (D' s) (hD' s))

/-- Genuine conditional sparse good-set budget. At q=1/2, this says every
stopped-sigma measurable test of an active node retains at least half its
mass on the disjoint good set. -/
theorem sparse_good_conditional_budget (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Filtration ℕ mspace) (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hM : ∀ n,Measurable[f n] (m n)) (hF : ∀ n,Measurable[f n] (F n))
    (K : ℝ) (N j : ℕ) (q : ℝ≥0∞) (hq : q≤1)
    (hlocal : ∀ s≤N,∀ D : Set Ω,MeasurableSet[f s] D →
      μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤q*μ D)
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace] D) :
    (1-q)*μ (D∩sparseActive m F K N j)≤μ (D∩sparseGood m F K N j) := by
  let A := sparseActive m F K N j
  let B := sparseActive m F K N (j+1)
  have hsub : B⊆A := sparseActive_succ_subset m F K N j
  have hAm : MeasurableSet A := (f.le N) _ ((sparseStop_isStoppingTime f m F hM hF K N j) N)
  have hBm : MeasurableSet B := (f.le N) _ ((sparseStop_isStoppingTime f m F hM hF K N (j+1)) N)
  have hDm : MeasurableSet D := (sparseStop_isStoppingTime f m F hM hF K N j).measurableSpace_le _ hD
  have hbudget := sparse_random_conditional_budget μ f m F hM hF K N j q hlocal D hD
  change μ (D∩B)≤q*μ (D∩A) at hbudget
  have he : D∩sparseGood m F K N j=(D∩A)\(D∩B) := by ext ω; simp [sparseGood,A,B]; tauto
  rw [he,measure_diff (inter_subset_inter_right D hsub) (hDm.inter hBm).nullMeasurableSet (measure_ne_top μ _)]
  change (1-q)*μ (D∩A)≤μ (D∩A)-μ (D∩B)
  rw [ENNReal.sub_mul (fun _ _=>measure_ne_top μ _),one_mul]
  exact tsub_le_tsub_left hbudget _
end Measurable
end
end R256.Actual
