import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Data.Set.Countable
namespace R157
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {H Q:Type*}

/-- Explicit countable revelation of the low part of the dual tiling.
The two embeddings come from the small-shell residue map and the far
shell representative, respectively. -/
def revealStage (a:H↪Q)(b:Q↪H):ℕ→Set H
 | 0 => (Set.range b)ᶜ
 | n+1 =>b '' (a '' revealStage a b n)
def revealLow (a:H↪Q)(b:Q↪H):Set H:=⋃n,revealStage a b n
def revealHigh (a:H↪Q)(b:Q↪H):Set Q:=(a '' revealLow a b)ᶜ
lemma revealStage_positive_range (a:H↪Q)(b:Q↪H)(n:ℕ):
    revealStage a b (n+1)⊆Set.range b:=fun x ⟨y,_,hy⟩=>⟨y,hy⟩
lemma revealStage_disjoint (a:H↪Q)(b:Q↪H):
    Pairwise (fun n m=>Disjoint (revealStage a b n) (revealStage a b m)):=by
  intro n
  induction n with
  | zero =>
    intro m hm
    cases m with
    |zero=> exact (hm rfl).elim
    |succ m=>
      exact Set.disjoint_left.mpr fun x hx hy=>hx (revealStage_positive_range a b m hy)
  |succ n ih=>
    intro m hm
    cases m with
    |zero=>
      exact Set.disjoint_left.mpr fun x hx hy=>hy (revealStage_positive_range a b n hx)
    |succ m=>
      apply Set.disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,⟨u,hu,hu'⟩,hy'⟩:=hx
      obtain ⟨z,⟨v,hv,hv'⟩,hz'⟩:=hy
      have hY:y=z:=b.injective (hy'.trans hz'.symm)
      have hU:u=v:=a.injective (hu'.trans (hY.trans hv'.symm))
      exact (Set.disjoint_left.mp (ih (fun h=>hm (congrArg Nat.succ h))) hu (hU.symm ▸ hv))

lemma revealLow_eq (a:H↪Q)(b:Q↪H):
    revealLow a b=(Set.range b)ᶜ ∪ b '' (a '' revealLow a b):=by
  ext x
  constructor
  · rintro hx
    obtain ⟨n,hn⟩:=Set.mem_iUnion.mp hx
    cases n with
    |zero=> exact Or.inl hn
    |succ n=> exact Or.inr (Set.image_mono (Set.image_mono (Set.subset_iUnion _ n)) hn)
  · rintro (h|⟨y,⟨z,hz,hzy⟩,hyx⟩)
    · exact Set.mem_iUnion.mpr ⟨0,h⟩
    · obtain ⟨n,hn⟩:=Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨n+1,⟨y,⟨z,hn,hzy⟩,hyx⟩⟩

lemma revealLow_preimage (a:H↪Q)(b:Q↪H):
    b ⁻¹' revealLow a b=a '' revealLow a b:=by
  ext y
  change b y∈revealLow a b↔_
  conv_lhs => rw [revealLow_eq]
  simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_range_self,not_true_eq_false,false_or]
  exact ⟨fun ⟨z,hz,he⟩=>b.injective he ▸ hz,fun h=>⟨y,h,rfl⟩⟩

/-- The regions carried by the small-shell and the far-shell maps are
exactly complementary on the dilation representative space. -/
lemma reveal_partition_H (a:H↪Q)(b:Q↪H):
    Disjoint (revealLow a b) (b '' revealHigh a b) ∧
    revealLow a b ∪ b '' revealHigh a b=Set.univ:=by
  constructor
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨y,hy,hyx⟩
    have h:b y∈revealLow a b:=hyx.symm ▸ hx
    exact hy (show y∈a '' revealLow a b by rw [←revealLow_preimage];exact h)
  · ext x
    simp only [Set.mem_univ,iff_true,Set.mem_union]
    by_cases h:x∈revealLow a b
    · exact Or.inl h
    · have hx:x∈Set.range b:=by
        by_contra H
        exact h (Set.mem_iUnion.mpr ⟨0,H⟩)
      obtain ⟨y,hy⟩:=hx
      refine Or.inr ⟨y,?_,hy⟩
      intro hy'
      apply h
      rw [←hy]
      change y∈b ⁻¹' revealLow a b
      rw [revealLow_preimage]
      exact hy'

lemma reveal_partition_Q (a:H↪Q)(b:Q↪H):
    Disjoint (a '' revealLow a b) (revealHigh a b)∧
    a '' revealLow a b∪revealHigh a b=Set.univ:=by
  exact ⟨disjoint_compl_right,Set.union_compl_self _⟩

variable [MeasurableSpace H][MeasurableSpace Q]
lemma revealStage_measurable (a:H↪Q)(b:Q↪H)(ha:MeasurableEmbedding a)(hb:MeasurableEmbedding b)(n:ℕ):
    MeasurableSet (revealStage a b n):=by
  induction n with
  |zero=> exact hb.measurableSet_range.compl
  |succ n ih=>exact hb.measurableSet_image.mpr (ha.measurableSet_image.mpr ih)
lemma revealLow_measurable (a:H↪Q)(b:Q↪H)(ha:MeasurableEmbedding a)(hb:MeasurableEmbedding b):
    MeasurableSet (revealLow a b):=MeasurableSet.iUnion (revealStage_measurable a b ha hb)
lemma revealHigh_measurable (a:H↪Q)(b:Q↪H)(ha:MeasurableEmbedding a)(hb:MeasurableEmbedding b):
    MeasurableSet (revealHigh a b):=(ha.measurableSet_image.mpr (revealLow_measurable a b ha hb)).compl

theorem revealStage_mass (a:H↪Q)(b:Q↪H)(ha:MeasurableEmbedding a)(hb:MeasurableEmbedding b)
    (μ:Measure H)(r:ℝ≥0∞)(h:∀s: Set H,MeasurableSet s→μ (b '' (a '' s))=r*μ s)(n:ℕ):
    μ (revealStage a b n)=r^n*μ (revealStage a b 0):=by
  induction n with
  |zero=>simp
  |succ n ih=>
    change μ (b '' (a '' revealStage a b n))=r^(n+1)*μ (revealStage a b 0)
    rw [h _ (revealStage_measurable a b ha hb n),ih,pow_succ]
    ac_rfl
/-- Exact geometric cost ledger for the revealed small part. -/
theorem revealLow_mass (a:H↪Q)(b:Q↪H)(ha:MeasurableEmbedding a)(hb:MeasurableEmbedding b)
    (μ:Measure H)(r:ℝ≥0∞)(hr:r<1)
    (h:∀s:Set H,MeasurableSet s→μ (b '' (a '' s))=r*μ s):
    μ (revealLow a b)=(1-r)⁻¹*μ (revealStage a b 0):=by
  unfold revealLow
  rw [measure_iUnion (revealStage_disjoint a b) (revealStage_measurable a b ha hb)]
  rw [tsum_congr (fun n=>revealStage_mass a b ha hb μ r h n),ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
end
end R157
