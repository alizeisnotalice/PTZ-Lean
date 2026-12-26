import R339.CSWZFiniteLawConvolution
import R339.CSWZEntropyTruncation
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma pushWeight_comp_inj {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(hg:Function.Injective g)(j:J):
    pushWeight S w (g∘f) (g j)=pushWeight S w f j:=by
  unfold pushWeight
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter,Function.comp_apply,hg.eq_iff]
  · simp

lemma partitionEntropy_inj {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(hg:Function.Injective g):
    partitionEntropy S w (g∘f)=partitionEntropy S w f:=by
  unfold partitionEntropy shannon
  rw [←Finset.image_image,Finset.sum_image (fun x hx y hy h=>hg h)]
  simp_rw [pushWeight_comp_inj S w f g hg]

variable {E J:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Fintype J]

/-- Cell entropy of a genuine finite probability measure equals
Shannon entropy of its actual finite point-label partition, with
all empty cells removed at no entropy cost. -/
theorem finiteLaw_cellEntropy (P:FinProbability E)(Q:FiniteCells J E)(f:E→J)
    (hF:∀x∈P.points,∀j,x∈Q.cell j↔f x=j):
    cellEntropy P.law Q=partitionEntropy P.points P.weights f:=by
  have hW:∀j,cellWeight P.law Q j=pushWeight P.points P.weights f j:=by
    intro j
    unfold cellWeight FinProbability.law
    rw [show (finiteLaw P.points P.weights id (Q.cell j)).toReal=
      (finiteLaw P.points P.weights id).real (Q.cell j) from rfl,finiteLaw_apply_real _ _ _ P.nonneg _ (Q.measurable j)]
    unfold pushWeight
    apply Finset.sum_congr
    · ext x
      simp only [Finset.mem_filter,id_eq]
      exact ⟨fun H=>⟨H.1,(hF x H.1 j).mp H.2⟩,fun H=>⟨H.1,(hF x H.1 j).mpr H.2⟩⟩
    · simp
  unfold cellEntropy partitionEntropy shannon
  simp_rw [hW]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj hnot
  have he:P.points.filter (fun x=>f x=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hnot (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
  simp [pushWeight,he]

end
end R339.CSWZ
