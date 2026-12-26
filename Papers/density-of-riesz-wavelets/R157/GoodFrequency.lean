import R157.CenteredResidues
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

def badLattice (d:ℕ):Set (X d):=
  ⋃i:Fin d,⋃k:ℤ,{x | x i=(k:ℝ)/2}
lemma badLattice_measurable (d:ℕ):MeasurableSet (badLattice d):=
  MeasurableSet.iUnion (fun i=>MeasurableSet.iUnion (fun k=>(coord_measurable i) (measurableSet_singleton _)))
lemma badLattice_null (d:ℕ):volume (badLattice d)=0:=
  measure_iUnion_null (fun i=>measure_iUnion_null (fun k=>coordinate_hyperplane_null i (k/2)))
abbrev FreqAction (d:ℕ):Type:=Bool ⊕ (ZVec d ⊕ Unit)
def action (B:Aut d):FreqAction d→X d→X d
  | .inl true => B
  | .inl false => B.symm
  | .inr (.inl k) => fun x=>x+latticeVec k
  | .inr (.inr _) => Neg.neg
lemma action_measurable (B:Aut d)(a:FreqAction d):Measurable (action B a):=by
  rcases a with (a|a)
  · cases a
    · exact B.symm.continuous.measurable
    · exact B.continuous.measurable
  · rcases a with (k|_)
    · exact measurable_id.add_const _
    · exact measurable_neg
lemma action_quasi (B:Aut d)(a:FreqAction d):QuasiMeasurePreserving (action B a) volume volume:=by
  rcases a with (a|a)
  · cases a
    · exact MeasureTheory.Measure.ContinuousLinearMap.quasiMeasurePreserving volume B.symm.toContinuousLinearMap (LinearEquiv.isUnit_det' B.symm.toLinearEquiv).ne_zero
    · exact MeasureTheory.Measure.ContinuousLinearMap.quasiMeasurePreserving volume B.toContinuousLinearMap (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
  · rcases a with (k|_)
    · exact (measurePreserving_add_right (volume:Measure (X d)) (latticeVec k)).quasiMeasurePreserving
    · change QuasiMeasurePreserving (fun x:X d=>-x) volume volume
      simpa only [neg_one_smul] using Measure.quasiMeasurePreserving_smul (μ:=volume) (r:=(-1:ℝ)) (by norm_num)

def wordAction (B:Aut d):List (FreqAction d)→X d→X d
 | [] => id
 | a::w => action B a ∘ wordAction B w
lemma wordAction_measurable (B:Aut d)(w:List (FreqAction d)):Measurable (wordAction B w):=by
  induction w with
  |nil=>exact measurable_id
  |cons a w ih=>exact (action_measurable B a).comp ih
lemma wordAction_quasi (B:Aut d)(w:List (FreqAction d)):QuasiMeasurePreserving (wordAction B w) volume volume:=by
  induction w with
  |nil=>exact MeasurePreserving.id volume |>.quasiMeasurePreserving
  |cons a w ih=>exact (action_quasi B a).comp ih
lemma wordAction_append (B:Aut d)(w v:List (FreqAction d)):wordAction B (w++v)=wordAction B w ∘ wordAction B v:=by
  induction w with
  |nil=>rfl
  |cons a w ih=>simp [wordAction,ih,Function.comp_assoc]

/-- Remove the countable saturation of lattice boundary hyperplanes
under all affine generators and reflection. The remaining conull
set is invariant under every one of these operations. -/
def goodFreq (B:Aut d):Set (X d):=
  ⋂w:List (FreqAction d),(wordAction B w) ⁻¹' (badLattice d)ᶜ
lemma goodFreq_measurable (B:Aut d):MeasurableSet (goodFreq B):=
  MeasurableSet.iInter (fun w=>(wordAction_measurable B w) (badLattice_measurable d).compl)
lemma goodFreq_conull (B:Aut d):volume (goodFreq B)ᶜ=0:=by
  rw [goodFreq,Set.compl_iInter]
  apply measure_iUnion_null
  intro w
  rw [←Set.preimage_compl,compl_compl]
  exact (wordAction_quasi B w).preimage_null (badLattice_null d)
lemma goodFreq_action (B:Aut d){x:X d}(hx:x∈goodFreq B)(a:FreqAction d):action B a x∈goodFreq B:=by
  apply Set.mem_iInter.mpr
  intro w
  have h:=Set.mem_iInter.mp hx (w++[a])
  rw [wordAction_append] at h
  exact h
lemma goodFreq_B (B:Aut d){x:X d}(hx:x∈goodFreq B):B x∈goodFreq B:=goodFreq_action B hx (.inl true)
lemma goodFreq_Binv (B:Aut d){x:X d}(hx:x∈goodFreq B):B⁻¹ x∈goodFreq B:=goodFreq_action B hx (.inl false)
lemma goodFreq_zpow (B:Aut d){x:X d}(hx:x∈goodFreq B)(j:ℤ):(B^j) x∈goodFreq B:=by
  have hNat:∀k:ℕ,(B^k) x∈goodFreq B:=by
    intro k
    induction k with
    |zero=>exact hx
    |succ k ih=>rw [pow_succ',aut_mul_apply];exact goodFreq_B B ih
  have hInv:∀k:ℕ,(B⁻¹^k) x∈goodFreq B:=by
    intro k
    induction k with
    |zero=>exact hx
    |succ k ih=>rw [pow_succ',aut_mul_apply];exact goodFreq_Binv B ih
  cases j with
  |ofNat k=>simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hNat k
  |negSucc k=>
    have h : Int.negSucc k = -(↑(k+1):ℤ):=by omega
    rw [h,zpow_neg,zpow_natCast,←inv_pow]
    exact hInv (k+1)
lemma goodFreq_lattice (B:Aut d){x:X d}(hx:x∈goodFreq B)(k:ZVec d):x+latticeVec k∈goodFreq B:=
  goodFreq_action B hx (.inr (.inl k))
lemma goodFreq_neg (B:Aut d){x:X d}(hx:x∈goodFreq B):-x∈goodFreq B:=goodFreq_action B hx (.inr (.inr ()))
lemma goodFreq_no_half (B:Aut d){x:X d}(hx:x∈goodFreq B)(i:Fin d)(k:ℤ):x i≠(k:ℝ)/2:=by
  have H:=Set.mem_iInter.mp hx []
  intro he
  exact H (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,he⟩⟩)
lemma goodFreq_nonzero (B:Aut (d+1)){x:X (d+1)}(hx:x∈goodFreq B):x≠0:=by
  intro h
  exact goodFreq_no_half B hx 0 0 (by simp [h])
lemma goodFreq_residue (B:Aut d){x:X d}(hx:x∈goodFreq B):residue x∈goodFreq B∧residue x∈openCube d:=by
  have H:residue x∈goodFreq B:=by rw [residue,sub_eq_add_neg,←latticeVec_neg];exact goodFreq_lattice B hx _
  refine ⟨H,fun i=>⟨?_,(residue_bounds x i).2⟩⟩
  exact lt_of_le_of_ne (residue_bounds x i).1 (fun h=>goodFreq_no_half B H i (-1) (by rw [←h];norm_num))
end
end R157
