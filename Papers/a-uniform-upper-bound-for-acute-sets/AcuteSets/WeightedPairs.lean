import AcuteSets.GapMoments

noncomputable section
namespace AcuteSets
open Set
open scoped InnerProductSpace BigOperators

/-- Finite unnormalized weighted pair sum, preserving every original
matching index. This replaces expectation notation with exact sums. -/
def weightedPairs {ι : Type*} (E : Finset ι) (w : ι→ℝ) (F : ι→ι→ℝ) : ℝ :=
  ∑ i∈E,∑ j∈E,w i*w j*F i j

variable {ι : Type*}

theorem weightedPairs_congr (E : Finset ι) (w : ι→ℝ) {F G : ι→ι→ℝ}
    (h : ∀ i∈E,∀ j∈E,F i j=G i j) : weightedPairs E w F=weightedPairs E w G := by
  unfold weightedPairs
  exact Finset.sum_congr rfl (fun i hi=>Finset.sum_congr rfl (fun j hj=>by rw [h i hi j hj]))

theorem weightedPairs_mono (E : Finset ι) (w : ι→ℝ) (hw : ∀ i∈E,0≤w i) {F G : ι→ι→ℝ}
    (h : ∀ i∈E,∀ j∈E,F i j≤G i j) : weightedPairs E w F≤weightedPairs E w G := by
  unfold weightedPairs
  exact Finset.sum_le_sum fun i hi=>Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left (h i hi j hj) (mul_nonneg (hw i hi) (hw j hj))

theorem weightedPairs_add (E : Finset ι) (w : ι→ℝ) (F G : ι→ι→ℝ) :
    weightedPairs E w (fun i j=>F i j+G i j)=weightedPairs E w F+weightedPairs E w G := by
  simp only [weightedPairs,mul_add,Finset.sum_add_distrib]

theorem weightedPairs_const_mul (E : Finset ι) (w : ι→ℝ) (F : ι→ι→ℝ) (c : ℝ) :
    weightedPairs E w (fun i j=>c*F i j)=c*weightedPairs E w F := by
  unfold weightedPairs
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weightedPairs_swap (E : Finset ι) (w : ι→ℝ) (F : ι→ι→ℝ) :
    weightedPairs E w (fun i j=>F j i)=weightedPairs E w F := by
  unfold weightedPairs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weightedPairs_first (E : Finset ι) (w f : ι→ℝ) :
    weightedPairs E w (fun i _=>f i)=(∑ i∈E,w i)*(∑ i∈E,w i*f i) := by
  unfold weightedPairs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weightedPairs_second (E : Finset ι) (w f : ι→ℝ) :
    weightedPairs E w (fun _ j=>f j)=(∑ i∈E,w i)*(∑ i∈E,w i*f i) := by
  exact (weightedPairs_swap E w (fun i _=>f i)).trans (weightedPairs_first E w f)

/-- A single positive actual ordered pair gives positive weighted sum;
this is the strict cancellation needed in the manuscript. -/
theorem weightedPairs_positive (E : Finset ι) (w : ι→ℝ) (F : ι→ι→ℝ)
    (hw : ∀ i∈E,0<w i) (hF : ∀ i∈E,∀ j∈E,0≤F i j)
    {i j : ι} (hi : i∈E) (hj : j∈E) (hij : 0<F i j) : 0<weightedPairs E w F := by
  have hp : 0<w i*w j*F i j := mul_pos (mul_pos (hw i hi) (hw j hj)) hij
  apply hp.trans_le
  unfold weightedPairs
  exact (Finset.single_le_sum (f:=fun q=>w i*w q*F i q) (fun q hq=>mul_nonneg (mul_nonneg (hw i hi).le (hw q hq).le) (hF i hi q hq)) hj).trans
    (Finset.single_le_sum (fun p hp=>Finset.sum_nonneg (fun q hq=>mul_nonneg (mul_nonneg (hw p hp).le (hw q hq).le) (hF p hp q hq))) hi)

/-- The exact weighted sum of the two row sums, common to both spread
estimates. -/
theorem weightedPairs_row_sums (E : Finset ι) (w : ι→ℝ) (g : ι→ι→ℝ) :
    weightedPairs E w (fun i j=>(∑ t∈E,g i t)+(∑ t∈E,g j t))=
      2*(∑ i∈E,w i)*(∑ i∈E,w i*(∑ t∈E,g i t)) := by
  rw [weightedPairs_add,weightedPairs_first,weightedPairs_second]
  ring

end AcuteSets
