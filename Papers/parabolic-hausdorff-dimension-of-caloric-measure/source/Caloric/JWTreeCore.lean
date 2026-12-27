import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic
/-
Compact binary-tree flow port from the independently checked R339
Frostman sources. These are a new Lean-4.36 source candidate, not
verified declarations; same-level and measure-construction APIs must
be replayed at the new pin. No source result of Jones–Wolff is assumed.
-/
namespace Caloric.JWFrostman
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
abbrev Word (D:ℕ):=Fin D→Bool
abbrev Paths (D:ℕ):=ℕ→Word D
abbrev Param (D:ℕ):=Fin D→ℝ

def prefixCylinder {D:ℕ}(a:ℕ)(ω:Paths D):Set (Paths D):={ξ|∀j<a,ξ j=ω j}
lemma prefixCylinder_pi {D:ℕ}(a:ℕ)(ω:Paths D):
    prefixCylinder a ω=Set.pi (Finset.range a:Finset ℕ) (fun j=>{ω j}) :=by
  ext ξ
  simp [prefixCylinder,Set.mem_pi,Finset.mem_range]
lemma prefixCylinder_measurable {D:ℕ}(a:ℕ)(ω:Paths D):MeasurableSet (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact MeasurableSet.pi (Finset.range a).finite_toSet.countable (fun _ _=>measurableSet_singleton _)
lemma prefixCylinder_open {D:ℕ}(a:ℕ)(ω:Paths D):IsOpen (prefixCylinder a ω):=by
  rw [prefixCylinder_pi]
  exact isOpen_set_pi (Finset.range a).finite_toSet fun _ _=>isOpen_discrete _
def pathExtend {D A:ℕ}(w:Fin A→Word D):Paths D:=fun a=>if h:a<A then w ⟨a,h⟩ else fun _=>false
abbrev Node(D:ℕ):=Σn:ℕ,Fin n→Word D
def nodeOf {D:ℕ}(ω:Paths D)(n:ℕ):Node D:=⟨n,fun i=>ω i.val⟩
def nodeExtend {D:ℕ}(v:Node D):Paths D:=pathExtend v.2
def nodeCylinder {D:ℕ}(v:Node D):Set (Paths D):=
  {ω|∀i:Fin v.1,ω i.val=v.2 i}
def Ancestor {D:ℕ}(u v:Node D):Prop:=
  ∃h:u.1≤v.1,∀i:Fin u.1,u.2 i=v.2 ⟨i.val,i.isLt.trans_le h⟩
def StrictAncestor {D:ℕ}(u v:Node D):Prop:=Ancestor u v∧u.1<v.1

lemma nodeExtend_mem {D:ℕ}(v:Node D):nodeExtend v∈nodeCylinder v:=by
  intro i
  simp [nodeExtend,pathExtend,i.isLt]
lemma nodeOf_mem {D:ℕ}(ω:Paths D)(n:ℕ):ω∈nodeCylinder (nodeOf ω n):=fun _=>rfl
lemma nodeOf_eq_of_mem {D:ℕ}{v:Node D}{ω:Paths D}(h:ω∈nodeCylinder v):
    nodeOf ω v.1=v:=by
  cases v with | mk n w =>
  change (⟨n,fun i:Fin n=>ω i.val⟩:Node D)=⟨n,w⟩
  congr 1
  exact funext h
lemma nodeCylinder_prefix {D:ℕ}(v:Node D):
    nodeCylinder v=prefixCylinder v.1 (nodeExtend v):=by
  ext ω
  constructor
  · intro h j hj
    have H:=h ⟨j,hj⟩
    simpa [nodeExtend,pathExtend,hj] using H
  · intro h i
    have H:=h i.val i.isLt
    simpa [nodeExtend,pathExtend,i.isLt] using H
lemma nodeCylinder_open {D:ℕ}(v:Node D):IsOpen (nodeCylinder v):=by rw [nodeCylinder_prefix];exact prefixCylinder_open _ _
lemma nodeCylinder_closed {D:ℕ}(v:Node D):IsClosed (nodeCylinder v):=by
  have H:nodeCylinder v=⋂i:Fin v.1,{ω:Paths D|ω i.val=v.2 i}:=by ext ω;simp [nodeCylinder]
  rw [H]
  exact isClosed_iInter fun i=>isClosed_eq (continuous_apply i.val) continuous_const
lemma nodeCylinder_measurable {D:ℕ}(v:Node D):MeasurableSet (nodeCylinder v):=(nodeCylinder_closed v).measurableSet
lemma ancestor_subset {D:ℕ}{u v:Node D}(h:Ancestor u v):nodeCylinder v⊆nodeCylinder u:=by
  obtain ⟨hle,hEq⟩:=h
  intro ω hω i
  exact (hω ⟨i.val,i.isLt.trans_le hle⟩).trans (hEq i).symm
lemma ancestor_of_common {D:ℕ}{u v:Node D}{ω:Paths D}(hu:ω∈nodeCylinder u)(hv:ω∈nodeCylinder v)
    (hle:u.1≤v.1):Ancestor u v:=⟨hle,fun i=>(hu i).symm.trans (hv ⟨i.val,i.isLt.trans_le hle⟩)⟩
lemma ancestor_refl {D:ℕ}(v:Node D):Ancestor v v:=ancestor_of_common (nodeExtend_mem v) (nodeExtend_mem v) le_rfl
lemma ancestor_trans {D:ℕ}{u v w:Node D}(hu:Ancestor u v)(hv:Ancestor v w):Ancestor u w:=
  ancestor_of_common (ancestor_subset hu (ancestor_subset hv (nodeExtend_mem w))) (nodeExtend_mem w)
    (hu.choose.trans hv.choose)
lemma ancestor_eq_of_len {D:ℕ}{u v:Node D}(h:Ancestor u v)(he:u.1=v.1):u=v:=by
  have hu:=nodeOf_eq_of_mem (ancestor_subset h (nodeExtend_mem v))
  have hv:=nodeOf_eq_of_mem (nodeExtend_mem v)
  rw [he] at hu
  exact hu.symm.trans hv
lemma ancestors_finite {D:ℕ}(v:Node D):{u:Node D|Ancestor u v}.Finite:=by
  refine ((Finset.range (v.1+1)).image (nodeOf (nodeExtend v))).finite_toSet.subset ?_
  intro u hu
  exact Finset.mem_image.mpr ⟨u.1,Finset.mem_range.mpr (Nat.lt_succ_of_le hu.choose),
    nodeOf_eq_of_mem (ancestor_subset hu (nodeExtend_mem v))⟩
lemma strictAncestor_trans {D:ℕ}{u v w:Node D}(hu:StrictAncestor u v)(hv:Ancestor v w):StrictAncestor u w:=
  ⟨ancestor_trans hu.1 hv,hu.2.trans_le hv.choose⟩

def rootNode (D:ℕ):Node D:=⟨0,Fin.elim0⟩
lemma rootCylinder (D:ℕ):nodeCylinder (rootNode D)=univ:=by ext ω;simp [nodeCylinder,rootNode]
lemma root_ancestor {D:ℕ}(v:Node D):Ancestor (rootNode D) v:=⟨Nat.zero_le _,fun i=>Fin.elim0 i⟩

def coverSet {D:ℕ}(T:Set (Node D)):Set (Paths D):=⋃v∈T,nodeCylinder v
lemma coverSet_open {D:ℕ}(T:Set (Node D)):IsOpen (coverSet T):=
  isOpen_biUnion fun v _=>nodeCylinder_open v
lemma coverSet_mono {D:ℕ}{T U:Set (Node D)}(h:T⊆U):coverSet T⊆coverSet U:=by
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω
  obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨h hvT,hvω⟩⟩
lemma coverSet_union {D:ℕ}(T U:Set (Node D)):coverSet (T∪U)=coverSet T∪coverSet U:=by
  ext ω
  simp only [coverSet,Set.mem_union,Set.mem_iUnion]
  constructor
  · rintro ⟨v,hv,hω⟩
    rcases hv with h|h
    · exact Or.inl ⟨v,h,hω⟩
    · exact Or.inr ⟨v,h,hω⟩
  · rintro (⟨v,hv,hω⟩|⟨v,hv,hω⟩)
    · exact ⟨v,Or.inl hv,hω⟩
    · exact ⟨v,Or.inr hv,hω⟩

def minimalCover {D:ℕ}(T:Set (Node D)):Set (Node D):={v∈T|¬∃u∈T,StrictAncestor u v}
lemma minimalCover_subset {D:ℕ}(T:Set (Node D)):minimalCover T⊆T:=fun _ h=>h.1
lemma minimalCover_ancestor {D:ℕ}(T:Set (Node D)){v:Node D}(hv:v∈T):
    ∃u∈minimalCover T,Ancestor u v:=by
  let L:ℕ→Prop:=fun l=>∃u∈T,u.1=l∧Ancestor u v
  have he:∃l,L l:=⟨v.1,v,hv,rfl,ancestor_refl v⟩
  obtain ⟨u,hu,huLen,huA⟩:=Nat.find_spec he
  refine ⟨u,⟨hu,?_⟩,huA⟩
  rintro ⟨w,hw,hA⟩
  have H: L w.1:=⟨w,hw,rfl,ancestor_trans hA.1 huA⟩
  have hMin:=Nat.find_min' he H
  have hStrict:=hA.2
  omega
lemma minimalCover_cover {D:ℕ}(T:Set (Node D)):coverSet (minimalCover T)=coverSet T:=by
  refine subset_antisymm (coverSet_mono (minimalCover_subset T)) ?_
  intro ω hω
  obtain ⟨v,hv⟩:=mem_iUnion.mp hω
  obtain ⟨hvT,hvω⟩:=mem_iUnion.mp hv
  obtain ⟨u,hu,hA⟩:=minimalCover_ancestor T hvT
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,ancestor_subset hA hvω⟩⟩
lemma minimalCover_antichain {D:ℕ}(T:Set (Node D)){u v:Node D}(hu:u∈minimalCover T)(hv:v∈minimalCover T)
    (hA:Ancestor u v):u=v:=by
  apply ancestor_eq_of_len hA
  apply le_antisymm hA.choose
  by_contra! h
  exact hv.2 ⟨u,hu.1,hA,h⟩

def coverCost {D:ℕ}(q:ℝ≥0∞)(T:Set (Node D)):ℝ≥0∞:=∑'v:Node D,if v∈T then q^v.1 else 0
lemma coverCost_mono {D:ℕ}(q:ℝ≥0∞){T U:Set (Node D)}(h:T⊆U):coverCost q T≤coverCost q U:=by
  apply ENNReal.tsum_le_tsum
  intro v
  by_cases hv:v∈T
  · simp [hv,h hv]
  · simp [hv]
lemma coverCost_singleton {D:ℕ}(q:ℝ≥0∞)(v:Node D):coverCost q {v}=q^v.1:=by
  unfold coverCost
  simp only [Set.mem_singleton_iff]
  rw [tsum_eq_single v]
  · simp
  · intro w hw;simp [hw]
lemma coverCost_empty {D:ℕ}(q:ℝ≥0∞):coverCost (D:=D) q ∅=0:=by simp [coverCost]
lemma coverCost_union_inter {D:ℕ}(q:ℝ≥0∞)(T U:Set (Node D)):
    coverCost q (T∪U)+coverCost q (T∩U)=coverCost q T+coverCost q U:=by
  unfold coverCost
  rw [←ENNReal.tsum_add,←ENNReal.tsum_add]
  apply tsum_congr
  intro v
  by_cases ht:v∈T <;> by_cases hu:v∈U <;> simp [ht,hu]
def capacity {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):ℝ≥0∞:=⨅ (T:Set (Node D)) (_:E⊆coverSet T),coverCost q T
lemma capacity_le_coverCost {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{T:Set (Node D)}(h:E⊆coverSet T):
    capacity q E≤coverCost q T:=iInf_le_of_le T (iInf_le _ h)
lemma capacity_mono {D:ℕ}(q:ℝ≥0∞){E F:Set (Paths D)}(h:E⊆F):capacity q E≤capacity q F:=by
  exact le_iInf fun T=>le_iInf fun hT=>capacity_le_coverCost q (h.trans hT)
lemma capacity_le_one {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):capacity q E≤1:=by
  have H:E⊆coverSet ({rootNode D}:Set (Node D)):=by
    intro ω _
    exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨rfl,rootCylinder D ▸ mem_univ _⟩⟩
  exact (capacity_le_coverCost q H).trans_eq (by rw [coverCost_singleton];exact pow_zero q)
lemma capacity_finite {D:ℕ}(q:ℝ≥0∞)(E:Set (Paths D)):capacity q E≠⊤:=ne_top_of_le_ne_top (by simp) (capacity_le_one q E)
lemma capacity_empty {D:ℕ}(q:ℝ≥0∞):capacity (D:=D) q ∅=0:=le_antisymm
  ((capacity_le_coverCost q (T:=∅) (empty_subset _)).trans_eq (coverCost_empty q)) (zero_le)
lemma capacity_exists_cover {D:ℕ}(q:ℝ≥0∞){E:Set (Paths D)}{a:ℝ≥0∞}(h:capacity q E<a):
    ∃T:Set (Node D),E⊆coverSet T∧coverCost q T<a:=by
  unfold capacity at h
  simpa only [iInf_lt_iff,exists_prop] using h
lemma nodeCylinder_basis {D:ℕ}(U:Set (Paths D))(hU:IsOpen U){ω:Paths D}(hω:ω∈U):
    ∃n:ℕ,nodeCylinder (nodeOf ω n)⊆U:=by
  have H:U∈nhds ω:=hU.mem_nhds hω
  rw [nhds_pi,Filter.mem_pi'] at H
  obtain ⟨I,V,hV,hSub⟩:=H
  obtain ⟨n,hn⟩:=I.exists_nat_subset_range
  refine ⟨n,?_⟩
  intro ξ hξ
  apply hSub
  intro i hi
  have hh:i<n:=Finset.mem_range.mp (hn (by simpa using hi))
  have hEq:ξ i=ω i:=hξ ⟨i,hh⟩
  rw [hEq]
  exact mem_of_mem_nhds (hV i)

lemma open_eq_coverSet {D:ℕ}(U:Set (Paths D))(hU:IsOpen U):
    U=coverSet {v:Node D|nodeCylinder v⊆U}:=by
  apply subset_antisymm
  · intro ω hω
    obtain ⟨n,hn⟩:=nodeCylinder_basis U hU hω
    exact mem_iUnion.mpr ⟨nodeOf ω n,mem_iUnion.mpr ⟨hn,nodeOf_mem ω n⟩⟩
  · intro ω hω
    obtain ⟨v,hv⟩:=mem_iUnion.mp hω
    obtain ⟨hvU,hvω⟩:=mem_iUnion.mp hv
    exact hvU hvω

end
end Caloric.JWFrostman
