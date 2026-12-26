import R339.FrostmanCapacitySubmodular
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def uniformWeight (D:ℕ):ℝ≥0∞:=((2:ℝ≥0∞)^D)⁻¹
lemma uniformWeight_pos (D:ℕ):0<uniformWeight D:=ENNReal.inv_pos.mpr (ENNReal.pow_ne_top (by norm_num))
lemma uniformWeight_ne_top (D:ℕ):uniformWeight D≠⊤:=ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))
lemma uniform_cylinder_mass {D:ℕ}(v:Node D):pathMeasure D (nodeCylinder v)=uniformWeight D^v.1:=by
  rw [nodeCylinder_prefix,prefixCylinder_mass]
  rfl

def subtreeCover {D:ℕ}(v:Node D)(T:Set (Node D)):Set (Node D):={w∈T|Ancestor v w}
lemma subtreeCover_subset {D:ℕ}(v:Node D)(T:Set (Node D)):subtreeCover v T⊆T:=fun _ h=>h.1
lemma subtreeCover_covers {D:ℕ}(v:Node D)(T:Set (Node D))(h:nodeCylinder v⊆coverSet T)
    (hn:¬∃u∈T,Ancestor u v):nodeCylinder v⊆coverSet (subtreeCover v T):=by
  intro ω hω
  obtain ⟨u,hu⟩:=mem_iUnion.mp (h hω)
  obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
  have hL:v.1≤u.1:=by
    apply le_of_not_gt
    intro hL'
    exact hn ⟨u,huT,ancestor_of_common huω hω hL'.le⟩
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨⟨huT,ancestor_of_common hω huω hL⟩,huω⟩⟩

/-- Every descendant cover of a whole cylinder costs at least the
cylinder itself when the total weight of its children is no smaller
than its own. Proof uses actual uniform product measure. -/
lemma subtreeCover_cost_lower {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(v:Node D)(T:Set (Node D))
    (hT:∀w∈T,Ancestor v w)(hCover:nodeCylinder v⊆coverSet T):
    q^v.1 ≤ coverCost q T:=by
  let p:=uniformWeight D
  have hp0:p≠0:=(uniformWeight_pos D).ne'
  have hpT:p≠⊤:=uniformWeight_ne_top D
  have hpPow0:p^v.1≠0:=pow_ne_zero _ hp0
  have hpPowT:p^v.1≠⊤:=ENNReal.pow_ne_top hpT
  have hMass: p^v.1 ≤ (∑' w:Node D,if w∈T then p^w.1 else 0):=by
    rw [←uniform_cylinder_mass]
    let U:Node D→Set (Paths D):=fun w=>if w∈T then nodeCylinder w else ∅
    have he:coverSet T=⋃w,U w:=by
      ext ω
      simp [coverSet,U,Set.mem_iUnion,apply_ite]
    unfold p
    refine (measure_mono hCover).trans ?_
    rw [he]
    refine (measure_iUnion_le U).trans_eq ?_
    apply tsum_congr fun w=>?_
    by_cases hw:w∈T <;> simp [U,hw,uniform_cylinder_mass]
  have hWeighted:q^v.1*p^v.1≤q^v.1*(∑'w:Node D,if w∈T then p^w.1 else 0):=mul_le_mul_left' hMass _
  have hSum:q^v.1*(∑'w:Node D,if w∈T then p^w.1 else 0)≤p^v.1*coverCost q T:=by
    unfold coverCost
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro w
    by_cases hw:w∈T
    · simp only [hw,if_true]
      have hA:=hT w hw
      have he:w.1=v.1+(w.1-v.1):=(Nat.add_sub_of_le hA.choose).symm
      rw [he,pow_add,pow_add]
      have H:p^(w.1-v.1)≤q^(w.1-v.1):=pow_le_pow_left' hq _
      calc
        q^v.1*(p^v.1*p^(w.1-v.1))≤q^v.1*(p^v.1*q^(w.1-v.1)):=
          mul_le_mul_left' (mul_le_mul_left' H _) _
        _=_:=by ring
    · simp [hw]
  apply (ENNReal.mul_le_mul_left hpPow0 hpPowT).mp
  rw [mul_comm (p^v.1) (q^v.1)]
  exact hWeighted.trans hSum

def ancestorSatisfied {D:ℕ}(T:Set (Node D))(v:Node D):Prop:=∃u∈T,Ancestor u v

/-- Replace all descendants of v in a cover by v itself if v has no
covering ancestor. Both covered sets and previously satisfied
ancestor requirements persist, while cost does not increase. -/
lemma satisfy_one_ancestor {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))(v:Node D)
    (hCover:nodeCylinder v⊆coverSet T):
    ∃U:Set (Node D),coverSet T⊆coverSet U∧coverCost q U≤coverCost q T∧
      ancestorSatisfied U v∧(∀w,ancestorSatisfied T w→ancestorSatisfied U w):=by
  by_cases h:ancestorSatisfied T v
  · exact ⟨T,le_rfl,le_rfl,h,fun _ H=>H⟩
  · let A:=subtreeCover v T
    let U: Set (Node D):=(T\A)∪{v}
    have hA:=subtreeCover_cost_lower hq v A (fun w hw=>hw.2) (subtreeCover_covers v T hCover h)
    have hT:coverCost q T=coverCost q (T\A)+coverCost q A:=by
      rw [←coverCost_union_disjoint q (Set.disjoint_sdiff_left)]
      congr 1
      exact (Set.diff_union_of_subset (subtreeCover_subset v T)).symm
    refine ⟨U,?_ ,?_ ,⟨v,Or.inr rfl,ancestor_refl _⟩,?_⟩
    · intro ω hω
      obtain ⟨u,hu⟩:=mem_iUnion.mp hω
      obtain ⟨huT,huω⟩:=mem_iUnion.mp hu
      by_cases h:u∈A
      · exact mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Or.inr rfl,ancestor_subset h.2 huω⟩⟩
      · exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨Or.inl ⟨huT,h⟩,huω⟩⟩
    · unfold U
      have H:=coverCost_union_inter q (T\A) {v}
      rw [coverCost_singleton] at H
      have H1:coverCost q ((T\A)∪{v})≤coverCost q (T\A)+q^v.1:=by rw [←H];exact le_self_add
      exact H1.trans ((add_le_add_left hA _).trans_eq hT.symm)
    · intro w hw
      obtain ⟨u,hu,huw⟩:=hw
      by_cases h:u∈A
      · exact ⟨v,Or.inr rfl,ancestor_trans h.2 huw⟩
      · exact ⟨u,Or.inl ⟨hu,h⟩,huw⟩

lemma satisfy_finite_ancestors {D:ℕ}{q:ℝ≥0∞}(hq:uniformWeight D≤q)(T:Set (Node D))(V:Finset (Node D))
    (hCover:∀v∈V,nodeCylinder v⊆coverSet T):
    ∃U:Set (Node D),coverSet T⊆coverSet U∧coverCost q U≤coverCost q T∧
      ∀v∈V,ancestorSatisfied U v:=by
  induction V using Finset.induction_on with
  | empty => exact ⟨T,le_rfl,le_rfl,by simp⟩
  | @insert v V hv ih =>
    obtain ⟨U,hU,hCost,hDone⟩:=ih (fun w hw=>hCover w (Finset.mem_insert_of_mem hw))
    obtain ⟨W,hW,hWcost,hvW,hPreserve⟩:=satisfy_one_ancestor hq U v
      ((hCover v (Finset.mem_insert_self _ _)).trans hU)
    refine ⟨W,hU.trans hW,hWcost.trans hCost,?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hvW
    · exact hPreserve w (hDone w hw)
end
end R339.Frostman
