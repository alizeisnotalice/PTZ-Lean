import R367.ActualQuantile
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

variable (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]

def cutOf (S : Set ℝ) : ℝ :=
  Classical.choose (nonatomic_half_cut (μ.restrict S))

lemma cutOf_left (S : Set ℝ) : μ (S ∩ Iic (cutOf μ S)) = μ S / 2 := by
  have h := (Classical.choose_spec (nonatomic_half_cut (μ.restrict S))).1
  change (μ.restrict S) (Iic (cutOf μ S)) = (μ.restrict S) univ / 2 at h
  rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,inter_comm] at h
  exact h

lemma cutOf_right (S : Set ℝ) : μ (S ∩ Ioi (cutOf μ S)) = μ S / 2 := by
  have h := (Classical.choose_spec (nonatomic_half_cut (μ.restrict S))).2
  change (μ.restrict S) (Ioi (cutOf μ S)) = (μ.restrict S) univ / 2 at h
  rw [Measure.restrict_apply measurableSet_Ioi,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,inter_comm] at h
  exact h

/-- Direct recursively ordered labels for genuine consecutive equal-mass time cuts. -/
def cutLabel : ℕ → ℝ → ℕ
  | 0, _ => 0
  | n+1, t => 2*cutLabel n t +
      if t ≤ cutOf μ {u | cutLabel n u = cutLabel n t} then 0 else 1

def cutCell (n i : ℕ) : Set ℝ := {t | cutLabel μ n t = i}

def splitPoint (n i : ℕ) : ℝ := cutOf μ (cutCell μ n i)

lemma label_succ (n : ℕ) (t : ℝ) : cutLabel μ (n+1) t =
    2*cutLabel μ n t + if t ≤ splitPoint μ n (cutLabel μ n t) then 0 else 1 := rfl

lemma label_zero (t : ℝ) : cutLabel μ 0 t = 0 := rfl

lemma label_lt (n : ℕ) (t : ℝ) : cutLabel μ n t < 2^n := by
  induction n with
  | zero => simp [cutLabel]
  | succ n ih => rw [label_succ,pow_succ]; split_ifs <;> omega

lemma label_measurable (n : ℕ) : Measurable (cutLabel μ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun t:ℝ=>2*cutLabel μ n t + if t ≤ splitPoint μ n (cutLabel μ n t) then 0 else 1)
    have hm : Measurable (fun t : ℝ => splitPoint μ n (cutLabel μ n t)) :=
      (measurable_of_countable (splitPoint μ n)).comp ih
    exact (measurable_const.mul ih).add (Measurable.ite (measurableSet_le measurable_id hm)
      measurable_const measurable_const)

lemma cell_measurable (n i : ℕ) : MeasurableSet (cutCell μ n i) :=
  (measurableSet_singleton i).preimage (label_measurable μ n)

lemma cell_zero : cutCell μ 0 0 = univ := by ext t; simp [cutCell,cutLabel]

lemma cell_left (n i : ℕ) :
    cutCell μ (n+1) (2*i) = cutCell μ n i ∩ Iic (splitPoint μ n i) := by
  ext t
  change (cutLabel μ (n+1) t = 2*i) ↔ cutLabel μ n t = i ∧ t ≤ splitPoint μ n i
  rw [label_succ]
  split_ifs with h
  · constructor
    · intro ht
      have hi : cutLabel μ n t = i := by omega
      exact ⟨hi,hi ▸ h⟩
    · rintro ⟨hi,_⟩; omega
  · constructor
    · omega
    · rintro ⟨hi,h'⟩
      exact False.elim (h (hi.symm ▸ h'))

lemma cell_right (n i : ℕ) :
    cutCell μ (n+1) (2*i+1) = cutCell μ n i ∩ Ioi (splitPoint μ n i) := by
  ext t
  change (cutLabel μ (n+1) t = 2*i+1) ↔ cutLabel μ n t = i ∧ splitPoint μ n i < t
  rw [label_succ]
  split_ifs with h
  · constructor
    · omega
    · rintro ⟨hi,h'⟩
      exact False.elim (not_lt_of_ge (hi ▸ h) h')
  · constructor
    · intro ht
      have hi : cutLabel μ n t = i := by omega
      exact ⟨hi,lt_of_not_ge (hi ▸ h)⟩
    · rintro ⟨hi,_⟩; omega

lemma label_parent (n : ℕ) (t : ℝ) : cutLabel μ (n+1) t / 2 = cutLabel μ n t := by
  rw [label_succ]
  split_ifs <;> omega

lemma cell_mass (n i : ℕ) (hi : i < 2^n) : μ (cutCell μ n i) = μ univ / (2:ℝ≥0∞)^n := by
  induction n generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simp [cell_zero]
  | succ n ih =>
    rw [pow_succ] at hi ⊢
    have hsmall : i/2 < 2^n := by omega
    have e : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
    have hdiv : μ (cutCell μ n (i/2)) / 2 = μ univ / ((2:ℝ≥0∞)^n * 2) := by
      rw [ih _ hsmall,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (by simp) (by simp)]
      ac_rfl
    rcases e with e|e
    · have hcell : cutCell μ (n+1) i = cutCell μ n (i/2) ∩ Iic (splitPoint μ n (i/2)) := by
        conv_lhs => rw [e]
        exact cell_left μ n (i/2)
      rw [hcell,splitPoint,cutOf_left,hdiv]
    · have hcell : cutCell μ (n+1) i = cutCell μ n (i/2) ∩ Ioi (splitPoint μ n (i/2)) := by
        conv_lhs => rw [e]
        exact cell_right μ n (i/2)
      rw [hcell,splitPoint,cutOf_right,hdiv]

lemma cell_pairwise (n : ℕ) : Pairwise (fun i j => Disjoint (cutCell μ n i) (cutCell μ n j)) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro t h1 h2
  exact hij (h1.symm.trans h2)

lemma cells_cover (n : ℕ) : (⋃ i ∈ range (2^n), cutCell μ n i) = univ := by
  ext t
  refine ⟨fun _ => trivial,fun _=>?_⟩
  exact mem_iUnion.2 ⟨cutLabel μ n t,mem_iUnion.2 ⟨mem_range.2 (label_lt μ n t),rfl⟩⟩

end
end R367
