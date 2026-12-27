import R256.ActualBinaryWindowTail
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.Fintype.BigOperators

/-! Connect the exact recursive fair-bit average to the genuine uniform
probability measure on length-n Boolean vectors. -/
namespace R256.Actual
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev BinaryLeaf (n:ℕ) := List.Vector Bool n

def binaryLeafConsEquiv (n:ℕ) : BinaryLeaf (n+1) ≃ Bool×BinaryLeaf n where
  toFun p := (p.head,p.tail)
  invFun q := List.Vector.cons q.1 q.2
  left_inv := List.Vector.cons_head_tail
  right_inv := by intro q; cases q; simp

theorem binaryAverage_eq_sum (n:ℕ) (F : List Bool→ℝ) :
    binaryAverage n F=(∑ p : BinaryLeaf n,F p.val)/(2:ℝ)^n := by
  induction n generalizing F with
  |zero =>
    haveI : Unique (BinaryLeaf 0) := ⟨inferInstance,fun _=>Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    simp [binaryAverage]
    congr 1
    symm
    exact List.length_eq_zero_iff.mp (List.Vector.length_val _)
  |succ n ih =>
    have hs : (∑ p : BinaryLeaf (n+1),F p.val)=
        ∑ q:Bool×BinaryLeaf n,F (q.1::q.2.val) := by
      apply Fintype.sum_equiv (binaryLeafConsEquiv n)
      intro p
      change F p.val=F (p.head::p.tail.val)
      congr 1
      exact congrArg Subtype.val (List.Vector.cons_head_tail p).symm
    rw [binaryAverage,ih (fun p=>F (false::p)),ih (fun p=>F (true::p)),hs,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
    ring

instance binaryLeafMeasurableSpace (n:ℕ) : MeasurableSpace (BinaryLeaf n) := ⊤

instance binaryLeafDiscreteMeasurable (n:ℕ) : DiscreteMeasurableSpace (BinaryLeaf n) :=
  ⟨fun _=>MeasurableSpace.measurableSet_top⟩

def binaryLeafMeasure (n:ℕ) : Measure (BinaryLeaf n) :=
  (PMF.uniformOfFintype (BinaryLeaf n)).toMeasure

instance binaryLeafProbabilityMeasure (n:ℕ) : IsProbabilityMeasure (binaryLeafMeasure n) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem binaryLeafMeasure_event (n:ℕ) (E:List Bool→Prop) :
    binaryLeafMeasure n {p|E p.val}=ENNReal.ofReal (binaryProbability n E) := by
  unfold binaryLeafMeasure binaryProbability
  rw [binaryAverage_eq_sum,Finset.sum_boole,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
  simp only [PMF.uniformOfFintype,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSpace.measurableSet_top,
    Finset.card_univ,Fintype.card_congr (Equiv.vectorEquivFin Bool n),Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
  rfl

end
end R256.Actual
