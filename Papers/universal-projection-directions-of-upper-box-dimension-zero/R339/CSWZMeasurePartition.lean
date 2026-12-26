import R339.CSWZEntropyIncrement
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 3000000

structure FiniteCells (I E:Type*) [MeasurableSpace E] where
  cell:I→Set E
  measurable:∀i,MeasurableSet (cell i)
  disjoint:Pairwise (fun i j=>Disjoint (cell i) (cell j))
  cover:⋃i,cell i=Set.univ

variable {E I J:Type*} [MeasurableSpace E] [Fintype I] [Fintype J]

def cellWeight (μ:Measure E)(P:FiniteCells I E)(i:I):ℝ:=(μ (P.cell i)).toReal
def cellEntropy (μ:Measure E)(P:FiniteCells I E):ℝ:=shannon Finset.univ (cellWeight μ P)

lemma cellWeight_nonneg (μ:Measure E)(P:FiniteCells I E)(i:I):0≤cellWeight μ P i:=ENNReal.toReal_nonneg
lemma cellWeight_le_one (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(i:I):cellWeight μ P i≤1:=by
  unfold cellWeight
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (by rw [←measure_univ (μ:=μ)];exact measure_mono (subset_univ _))
lemma cellWeight_sum (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E):
    ∑i,cellWeight μ P i=1:=by
  unfold cellWeight
  rw [←ENNReal.toReal_sum (fun i hi=>measure_ne_top _ _),←measure_biUnion_finset
    (fun i _ j _ hne=>P.disjoint hne) (fun i hi=>P.measurable i)]
  simpa [P.cover]

def refinesCells (P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J):Prop:=
  ∀i,P.cell i⊆Q.cell (f i)

lemma refinesCells_union (P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)(hR:refinesCells P Q f)(j:J):
    Q.cell j=⋃i∈Finset.univ.filter (fun i=>f i=j),P.cell i:=by
  ext x
  simp only [Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hx
    have hU:x∈⋃i,P.cell i:=by rw [P.cover];trivial
    obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hU
    have hf:f i=j:=by
      by_contra hn
      exact Set.disjoint_left.mp (Q.disjoint hn) (hR i hi) hx
    exact ⟨i,hf,hi⟩
  · rintro ⟨i,rfl,hi⟩
    exact hR i hi

lemma refinesCells_mass (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f)(j:J):
    pushWeight Finset.univ (cellWeight μ P) f j=cellWeight μ Q j:=by
  unfold pushWeight cellWeight
  rw [←ENNReal.toReal_sum (fun i hi=>measure_ne_top _ _),←measure_biUnion_finset
    (fun i _ j _ hne=>P.disjoint hne) (fun i hi=>P.measurable i),←refinesCells_union P Q f hR j]

lemma refinesCells_empty_outside (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f)(j:J)(hj:j∉Finset.univ.image f):cellWeight μ Q j=0:=by
  rw [←refinesCells_mass μ P Q f hR]
  unfold pushWeight
  have he:Finset.univ.filter (fun i=>f i=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hj (Finset.mem_image.mpr ⟨i,Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
  rw [he,Finset.sum_empty]

lemma refinesCells_entropy (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f):
    shannon (Finset.univ.image f) (pushWeight Finset.univ (cellWeight μ P) f)=cellEntropy μ Q:=by
  unfold cellEntropy shannon
  simp_rw [refinesCells_mass μ P Q f hR]
  exact Finset.sum_subset (Finset.subset_univ _) fun j hj hnot=>by rw [refinesCells_empty_outside μ P Q f hR j hnot,Real.negMulLog_zero]

theorem cell_entropy_refinement_monotone (μ:Measure E)[IsFiniteMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)(f:I→J)
    (hR:refinesCells P Q f):cellEntropy μ Q≤cellEntropy μ P:=by
  rw [←refinesCells_entropy μ P Q f hR]
  exact shannon_push_le _ _ _ (fun i _=>cellWeight_nonneg μ P i)

theorem cell_entropy_good_increment (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)
    (f:I→J)(hR:refinesCells P Q f)(G:Finset J){a:ℝ}(ha:0≤a)
    (hSmall:∀j∈G,∀i:I,f i=j→cellWeight μ P i≤Real.exp (-a)*cellWeight μ Q j):
    a*(∑j∈G,cellWeight μ Q j)≤cellEntropy μ P-cellEntropy μ Q:=by
  let G':=G∩(Finset.univ.image f)
  have hE:∑j∈G',cellWeight μ Q j=∑j∈G,cellWeight μ Q j:=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro j hj hnot
    apply refinesCells_empty_outside μ P Q f hR
    intro hi
    exact hnot (Finset.mem_inter.mpr ⟨hj,hi⟩)
  have hSum:∑j∈G',pushWeight Finset.univ (cellWeight μ P) f j=∑j∈G',cellWeight μ Q j:=by simp_rw [refinesCells_mass μ P Q f hR]
  rw [←hE,←refinesCells_entropy μ P Q f hR,←hSum]
  exact shannon_increment_good_cells _ _ f (fun i _=>cellWeight_nonneg μ P i) G' Finset.inter_subset_right ha
    (fun j hj i hi he=>by rw [refinesCells_mass μ P Q f hR];exact hSmall j (Finset.mem_inter.mp hj).1 i he)

theorem cell_entropy_bounded_refinement (μ:Measure E)[IsProbabilityMeasure μ](P:FiniteCells I E)(Q:FiniteCells J E)
    (f:I→J)(hR:refinesCells P Q f){K:ℕ}(hK:0<K)
    (hCard:∀j:J,(Finset.univ.filter fun i=>f i=j).card≤K):
    cellEntropy μ P-cellEntropy μ Q≤Real.log K:=by
  rw [←refinesCells_entropy μ P Q f hR]
  exact shannon_bounded_refinement _ _ _ (fun i _=>cellWeight_nonneg μ P i) (cellWeight_sum μ P) hK (fun j hj=>hCard j)

end
end R339.CSWZ
