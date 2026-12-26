import Mathlib
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}
abbrev Time (N:ℕ):Type:=Fin (N+1)
abbrev Interval (N:ℕ):Type:=Time N×Time N

/-- A finite family of ordered, mutually disjoint intervals. Adjacent
endpoints are allowed; this is the exact source disjoint convention. -/
def DisjointFamily (S:Finset (Interval N)):Prop:=
  (∀p∈S,p.1<p.2) ∧ ∀p∈S,∀q∈S,p≠q→p.2≤q.1∨q.2≤p.1

lemma disjointFamily_subset {S T:Finset (Interval N)}(h:DisjointFamily S)(hT:T⊆S):DisjointFamily T:=
  ⟨fun p hp=>h.1 p (hT hp),fun p hp q hq hne=>h.2 p (hT hp) q (hT hq) hne⟩

lemma disjointFamily_empty (N:ℕ):DisjointFamily (∅:Finset (Interval N)):=by simp [DisjointFamily]

variable {E:Type*}[NormedAddCommGroup E]
def FiniteJumpFamily (a:Time N→E)(lam:ℝ)(S:Finset (Interval N)):Prop:=
  DisjointFamily S ∧∀p∈S,lam<‖a p.2-a p.1‖

/-- Literal finite N_lam via maximum over all genuine disjoint families. -/
def allFamilies (N:ℕ):Finset (Finset (Interval N)):=(Finset.univ:Finset (Interval N)).powerset
lemma mem_allFamilies (S:Finset (Interval N)):S∈allFamilies N:=Finset.mem_powerset.mpr (Finset.subset_univ _)

def finiteJumpCount (a:Time N→E)(lam:ℝ):ℕ:=
  ((allFamilies N).filter (FiniteJumpFamily a lam)).sup Finset.card

lemma finiteJumpCount_ge {a:Time N→E}{lam:ℝ}{S:Finset (Interval N)}(h:FiniteJumpFamily a lam S):
    S.card≤finiteJumpCount a lam:=Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨mem_allFamilies _,h⟩)

lemma finiteJumpCount_antitone (a:Time N→E):Antitone (finiteJumpCount a):=by
  intro lam t ht
  unfold finiteJumpCount
  apply Finset.sup_mono
  intro S hS
  have h:FiniteJumpFamily a t S:=(Finset.mem_filter.mp hS).2
  exact Finset.mem_filter.mpr ⟨mem_allFamilies _,h.1,fun p hp=>ht.trans_lt (h.2 p hp)⟩

/-- Actual finite power variation, indexed by all disjoint intervals. -/
def finiteVariationPower (a:Time N→E)(r:ℝ):ℝ≥0∞:=
  ((allFamilies N).filter DisjointFamily).sup (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^r))

def finiteVariation (a:Time N→E)(r:ℝ):ℝ≥0∞:=finiteVariationPower a r^(1/r)

lemma finiteVariationPower_ge {a:Time N→E}{r:ℝ}{S:Finset (Interval N)}(h:DisjointFamily S):
    (∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^r))≤finiteVariationPower a r:=by
  unfold finiteVariationPower
  have hm:S∈(allFamilies N).filter DisjointFamily:=Finset.mem_filter.mpr ⟨mem_allFamilies _,h⟩
  exact Finset.le_sup (f:=fun T:Finset (Interval N)=>∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^r)) hm

lemma finiteJumpCount_variation_power {a:Time N→E}{r lam:ℝ}(hr:0<r)(hlam:0<lam):
    ENNReal.ofReal (lam^r)*(finiteJumpCount a lam:ℝ≥0∞)≤finiteVariationPower a r:=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily a lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he]
  have h:FiniteJumpFamily a lam S:=(Finset.mem_filter.mp hS).2
  refine le_trans ?_ (finiteVariationPower_ge (r:=r) h.1)
  have hC:(∑p∈S,ENNReal.ofReal (lam^r))=ENNReal.ofReal (lam^r)*(S.card:ℝ≥0∞):=by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [←hC]
  apply Finset.sum_le_sum
  intro p hp
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam.le (h.2 p hp).le hr.le)

lemma finiteJumpFamily_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ)(S:Finset (Interval N)):
    MeasurableSet {x:X|FiniteJumpFamily (a x) lam S}:=by
  have h: {x:X|FiniteJumpFamily (a x) lam S}=
      (if DisjointFamily S then ⋂p∈S,{x:X|lam<‖a x p.2-a x p.1‖} else ∅):=by
    ext x
    unfold FiniteJumpFamily
    split_ifs with H <;> simp [H]
  rw [h]
  split_ifs
  · exact MeasurableSet.biInter S.finite_toSet.countable fun p hp=>measurableSet_lt measurable_const ((ha p.2).sub (ha p.1)).norm
  · exact MeasurableSet.empty

lemma finiteJumpCount_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ):
    Measurable (fun x=>finiteJumpCount (a x) lam):=by
  classical
  unfold finiteJumpCount
  have hC(S:Finset (Finset (Interval N))):Measurable (fun x=>(S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card):=by
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℕ)))
    | @insert T S hT ih=>
      have he:(fun x=>((insert T S).filter (FiniteJumpFamily (a x) lam)).sup Finset.card)=
          fun x=>if FiniteJumpFamily (a x) lam T then max T.card ((S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card)
            else (S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card:=by
        funext x
        by_cases h:FiniteJumpFamily (a x) lam T
        · rw [Finset.filter_insert,if_pos h,if_pos h,Finset.sup_insert]
        · rw [Finset.filter_insert,if_neg h,if_neg h]
      rw [he]
      exact Measurable.ite (finiteJumpFamily_measurable a ha lam T) (measurable_const.max ih) ih
  exact hC _
end
end R324
