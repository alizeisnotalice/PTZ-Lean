import Directional.Chart
namespace Directional
open Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1500000

section Topology
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

/-- Points of S all of whose neighborhoods meet S in an uncountable set. -/
def condensationSubset (S : Set X) : Set X :=
  {x∈S | ∀ U∈𝓝 x, ¬(U∩S).Countable}

theorem noncondensation_countable (S : Set X) : (S\condensationSubset S).Countable := by
  classical
  obtain ⟨b,hbc,_,hb⟩:=TopologicalSpace.exists_countable_basis X
  let v := {U∈b | (U∩S).Countable}
  have hc : (⋃ U∈v,U∩S).Countable :=
    Countable.biUnion (hbc.mono (fun _ hu=>hu.1)) (fun _ hu=>hu.2)
  apply hc.mono
  intro x hx
  have hh : ¬ (∀ U∈𝓝 x, ¬(U∩S).Countable) := fun H=>hx.2 ⟨hx.1,H⟩
  push_neg at hh
  obtain ⟨U,hU,hUc⟩:=hh
  obtain ⟨B,hBb,hxB,hBU⟩ := (IsTopologicalBasis.mem_nhds_iff hb).mp hU
  have hBc:(B∩S).Countable:=hUc.mono (show B∩S ⊆ U∩S from fun _ h=>⟨hBU h.1,h.2⟩)
  exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨⟨hBb,hBc⟩,hxB,hx.1⟩⟩

theorem condensation_uncountable {S : Set X} (hS:¬S.Countable):
    ¬(condensationSubset S).Countable := by
  intro h
  have hc := h.union (noncondensation_countable S)
  apply hS
  exact hc.mono (fun x hx=>by by_cases H:x∈condensationSubset S
                              · exact Or.inl H
                              · exact Or.inr ⟨hx,H⟩)
end Topology

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- For two distinct points in h=1, a genuine real linear form takes
values zero and one at those points. -/
lemma chart_two_point_form (h : Form V) {x y : V} (hx:h x=1) (hy:h y=1) (hxy:x≠y):
    ∃ l:Form V,l x=0∧l y=1:=by
  let k:Form V:=(innerSL ℝ (y-x)).toLinearMap
  have hk:k y-k x=⟪y-x,y-x⟫_ℝ:=by simp [k,innerSL_apply,inner_sub_right,inner_sub_left]
  have hp:0<k y-k x:=by rw [hk];exact real_inner_self_pos.mpr (sub_ne_zero.mpr hxy.symm)
  refine ⟨(k y-k x)⁻¹•(k-k x•h),?_,?_⟩
  · simp [hx]
  · simp only [LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,hy,mul_one]
    exact inv_mul_cancel₀ hp.ne'

/-- An uncountable subset of an actual affine chart has arbitrary full
binary tree depth at every positive tolerance. The same denominator h
works at all vertices and at every depth. -/
theorem uncountable_chart_hasTree (h:Form V) {η:ℝ} (hη:0<η)
    (n:ℕ) (S:Set V) (hS:¬S.Countable) (hh:∀ u∈S,h u=1):
    HasTree h η n S := by
  induction n generalizing S with
  | zero =>
    have hn:S.Nonempty:=Set.nonempty_iff_ne_empty.mpr (fun he=>hS (he.symm ▸ Set.countable_empty))
    obtain ⟨u,hu⟩:=hn
    exact ⟨u,hu,by rw [hh u hu];norm_num⟩
  | succ n ih =>
    have hc:=condensation_uncountable hS
    obtain ⟨u,hu,v,hv,huv⟩:=Set.not_subsingleton_iff.mp (fun hs=>hc hs.countable)
    obtain ⟨l,hlu,hlv⟩:=chart_two_point_form h (hh u hu.1) (hh v hv.1) huv
    have hopen (i:ℝ):IsOpen {x:V | |l x-i|<η}:=isOpen_lt
      (l.continuous_of_finiteDimensional.sub continuous_const).abs continuous_const
    let U0: Set V := {x | |l x-0|<η}
    let U1: Set V := {x | |l x-1|<η}
    have hu0:u∈U0:=by change |l u-0|<η;rw [hlu];simpa using hη
    have hv1:v∈U1:=by change |l v-1|<η;rw [hlv];simpa using hη
    have h0:¬(U0∩S).Countable:=hu.2 U0 ((hopen 0).mem_nhds hu0)
    have h1:¬(U1∩S).Countable:=hv.2 U1 ((hopen 1).mem_nhds hv1)
    have hs0:U0∩S⊆band h l η 0 S:=by
      intro x hx
      refine ⟨hx.2,by rw [hh x hx.2];norm_num,?_⟩
      change |l x/h x-0|≤η
      rw [hh x hx.2,div_one]
      exact hx.1.le
    have hs1:U1∩S⊆band h l η 1 S:=by
      intro x hx
      refine ⟨hx.2,by rw [hh x hx.2];norm_num,?_⟩
      change |l x/h x-1|≤η
      rw [hh x hx.2,div_one]
      exact hx.1.le
    exact ⟨l,(ih _ h0 (fun x hx=>hh x hx.2)).mono hs0,
      (ih _ h1 (fun x hx=>hh x hx.2)).mono hs1⟩

theorem finiteRank_chart_countable {η:ℝ} (hη:0<η) {S:Set V}
    (hfin:HasFiniteRank η S) (h:Form V): (actualChart h S).Countable:=by
  by_contra! hunc
  obtain ⟨k,hk⟩:=finiteRank_iff_bounded_depth.mp hfin
  exact hk h ((actualChart_tree_iff h η k S).mp
    (uncountable_chart_hasTree h hη k _ hunc (fun _ hx=>actualChart_subset h S hx)))

end Euclidean

section ActualSphere
abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
def coordForm {d:ℕ} (i:Fin d):Form (EVec d):= EuclideanSpace.projₗ i

lemma normalizeChart_norm {d:ℕ} (h:Form (EVec d)) {u:EVec d} (hu:‖u‖=1) :
    ‖normalizeChart h u‖=|h u|⁻¹:=by simp [normalizeChart,norm_smul,hu,Real.norm_eq_abs,abs_inv]

lemma normalizeChart_inj_pos {d:ℕ} (h:Form (EVec d)) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1):
    Set.InjOn (normalizeChart h) {u∈S|0<h u}:=by
  intro x hx y hy he
  have hx' := normalizeChart_norm h (hS x hx.1)
  have hy' := normalizeChart_norm h (hS y hy.1)
  have heq : |h x|⁻¹=|h y|⁻¹:=by rw [←hx',←hy',he]
  rw [abs_of_pos hx.2,abs_of_pos hy.2] at heq
  have hxy:h x=h y:=inv_injective heq
  have hrecover (u:EVec d) (hu:h u≠0):h u•normalizeChart h u=u:=by
    simp [normalizeChart,smul_smul,hu]
  rw [←hrecover x hx.2.ne',he,hxy,hrecover y hy.2.ne']

lemma normalizeChart_inj_neg {d:ℕ} (h:Form (EVec d)) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1):
    Set.InjOn (normalizeChart h) {u∈S|h u<0}:=by
  intro x hx y hy he
  have hx' := normalizeChart_norm h (hS x hx.1)
  have hy' := normalizeChart_norm h (hS y hy.1)
  have heq : |h x|⁻¹=|h y|⁻¹:=by rw [←hx',←hy',he]
  rw [abs_of_neg hx.2,abs_of_neg hy.2] at heq
  have hxy:h x=h y:=neg_injective (inv_injective heq)
  have hrecover (u:EVec d) (hu:h u≠0):h u•normalizeChart h u=u:=by
    simp [normalizeChart,smul_smul,hu]
  rw [←hrecover x hx.2.ne,he,hxy,hrecover y hy.2.ne]

theorem finiteRank_sphere_countable {d:ℕ} {η:ℝ} (hη:0<η) (S:Set (EVec d))
    (hS:∀ u∈S,‖u‖=1) (hfin:HasFiniteRank η S): S.Countable := by
  classical
  have hpos (i:Fin d):({u∈S|0<coordForm i u}).Countable := by
    apply countable_of_injective_of_countable_image (normalizeChart_inj_pos _ _ hS)
    exact (finiteRank_chart_countable hη hfin (coordForm i)).mono
      (image_mono (show {u∈S|0<coordForm i u}⊆{u∈S|coordForm i u≠0} from fun _ hu=>⟨hu.1,hu.2.ne'⟩))
  have hneg (i:Fin d):({u∈S|coordForm i u<0}).Countable := by
    apply countable_of_injective_of_countable_image (normalizeChart_inj_neg _ _ hS)
    exact (finiteRank_chart_countable hη hfin (coordForm i)).mono
      (image_mono (show {u∈S|coordForm i u<0}⊆{u∈S|coordForm i u≠0} from fun _ hu=>⟨hu.1,hu.2.ne⟩))
  have hc:(⋃ i:Fin d,({u∈S|0<coordForm i u}∪{u∈S|coordForm i u<0})).Countable :=
    countable_iUnion (fun i=>(hpos i).union (hneg i))
  apply hc.mono
  intro u hu
  have hun:u≠0:=by intro he;simpa [he] using hS u hu
  have hex:∃ i:Fin d,coordForm i u≠0:=by
    apply Classical.byContradiction
    intro H
    push_neg at H
    apply hun
    ext i
    exact H i
  obtain ⟨i,hi⟩:=hex
  exact mem_iUnion.mpr ⟨i,(lt_or_gt_of_ne hi).elim (fun H=>Or.inr ⟨hu,H⟩)
    (fun H=>Or.inl ⟨hu,H⟩)⟩
end ActualSphere
end
end Directional
