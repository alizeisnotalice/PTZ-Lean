import R407.ActualSimpleFieldNorm
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 330000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def finiteSimpleSubmodule:Submodule ℂ (CoreSimpleFn (Γ:=Γ) D) where
  carrier:={q|orbitDomainMeasure D {x:D|q x≠0}<∞}
  zero_mem':=by simp
  add_mem':=by
    intro q r hq hr
    have hsub:{x:D|(q+r) x≠0}⊆{x:D|q x≠0}∪{x:D|r x≠0}:=by
      intro x hx
      by_contra hn
      have hqn:q x=0:=by by_contra h;exact hn (Or.inl h)
      have hrn:r x=0:=by by_contra h;exact hn (Or.inr h)
      exact hx (by simp [hqn,hrn])
    exact (measure_mono hsub).trans_lt (measure_union_le _ _ |>.trans_lt (ENNReal.add_lt_top.mpr ⟨hq,hr⟩))
  smul_mem':=by
    intro c q hq
    have hsub:{x:D|(c•q) x≠0}⊆{x:D|q x≠0}:=by intro x hx hn;exact hx (by simp [show q x=0 from hn])
    exact (measure_mono hsub).trans_lt hq

abbrev FiniteCoreSimple:=finiteSimpleSubmodule (Γ:=Γ) D

variable (p:ℝ)[Fact (1≤p)]

def coreSimpleTraceMap : FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualTraceLpCore (Γ:=Γ) D hD p where
  toFun q:=⟨coreSimpleOp D hD q.val,coreSimpleOp_mem D hD q.val,
    coreSimpleOp_moment_finite D hD q.val q.property (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p))⟩
  map_add' q r:=Subtype.ext (coreSimpleOp_add D hD q.val r.val)
  map_smul' c q:=Subtype.ext (coreSimpleOp_smul D hD c q.val)

def coreSimpleFieldMap :FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toFun q:=coreSimpleBochner D p q.val q.property
  map_add' q r:=by
    let v:=coreSimpleBochner D p q.val q.property
    let w:=coreSimpleBochner D p r.val r.property
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p (q+r).val (q+r).property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p r.val r.property),Lp.coeFn_add v w] with x h1 h2 h3 h4
    change coreSimpleBochner D p (q+r).val (q+r).property x=(v+w) x
    rw [h4]
    change coreSimpleBochner D p (q+r).val (q+r).property x=v x+w x
    change coreSimpleBochner D p (q+r).val (q+r).property x=_ at h1
    change v x=_ at h2
    change w x=_ at h3
    rw [h1,h2,h3]
    exact coreValueCompletion_add p (q.val x) (r.val x)
  map_smul' c q:=by
    let v:=coreSimpleBochner D p q.val q.property
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (coreSimpleValue_memLp D p (c•q).val (c•q).property),
      MemLp.coeFn_toLp (coreSimpleValue_memLp D p q.val q.property),Lp.coeFn_smul c v] with x h1 h2 h3
    change coreSimpleBochner D p (c•q).val (c•q).property x=(c•v) x
    rw [h3]
    change coreSimpleBochner D p (c•q).val (c•q).property x=c•v x
    change coreSimpleBochner D p (c•q).val (c•q).property x=_ at h1
    change v x=_ at h2
    rw [h1,h2]
    exact coreValueCompletion_smul p c (q.val x)

lemma coreSimpleMaps_norm (q:FiniteCoreSimple (Γ:=Γ) D):
    ‖coreSimpleFieldMap D p q‖=‖coreSimpleTraceMap D hD p q‖:=
  coreSimpleBochner_norm_eq D hD p q.val q.property

lemma coreSimpleMaps_eq_of_trace_eq (q r:FiniteCoreSimple (Γ:=Γ) D)
    (h:coreSimpleTraceMap D hD p q=coreSimpleTraceMap D hD p r):
    coreSimpleFieldMap D p q=coreSimpleFieldMap D p r:=by
  have h1:coreSimpleFieldMap D p (q-r)=coreSimpleFieldMap D p q-coreSimpleFieldMap D p r:=map_sub (coreSimpleFieldMap D p) q r
  have h2:coreSimpleTraceMap D hD p (q-r)=coreSimpleTraceMap D hD p q-coreSimpleTraceMap D hD p r:=map_sub (coreSimpleTraceMap D hD p) q r
  have he:‖coreSimpleFieldMap D p q-coreSimpleFieldMap D p r‖=0:=calc
    _=‖coreSimpleFieldMap D p (q-r)‖:=congrArg norm h1.symm
    _=‖coreSimpleTraceMap D hD p (q-r)‖:=coreSimpleMaps_norm D hD p (q-r)
    _=‖coreSimpleTraceMap D hD p q-coreSimpleTraceMap D hD p r‖:=congrArg norm h2
    _=0:=by rw [h,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

abbrev TraceSimpleRange:=LinearMap.range (coreSimpleTraceMap (Γ:=Γ) D hD p)

def traceSimpleChoice (x:TraceSimpleRange (Γ:=Γ) D hD p):FiniteCoreSimple (Γ:=Γ) D:=Classical.choose x.property
lemma traceSimpleChoice_spec (x:TraceSimpleRange (Γ:=Γ) D hD p):
    coreSimpleTraceMap D hD p (traceSimpleChoice D hD p x)=x.val:=Classical.choose_spec x.property

lemma traceSimpleChoice_field_eq (x:TraceSimpleRange (Γ:=Γ) D hD p)(q:FiniteCoreSimple (Γ:=Γ) D)
    (hq:coreSimpleTraceMap D hD p q=x.val):
    coreSimpleFieldMap D p (traceSimpleChoice D hD p x)=coreSimpleFieldMap D p q:=
  coreSimpleMaps_eq_of_trace_eq D hD p _ _ ((traceSimpleChoice_spec D hD p x).trans hq.symm)

/-- The canonical simple range of the actual trace Lp space embeds isometrically
and linearly in its genuine Bochner counterpart. Well-definedness follows
from the true trace norm identity, not an injection field or hypothesis. -/
def traceSimpleIsometry :TraceSimpleRange (Γ:=Γ) D hD p→ₗᵢ[ℂ]ActualSchattenFieldLp (Γ:=Γ) p (orbitDomainMeasure D) where
  toLinearMap:={
    toFun:=fun x=>coreSimpleFieldMap D p (traceSimpleChoice D hD p x)
    map_add':=by
      intro x y
      rw [traceSimpleChoice_field_eq D hD p (x+y) (traceSimpleChoice D hD p x+traceSimpleChoice D hD p y) (by
        rw [map_add,traceSimpleChoice_spec,traceSimpleChoice_spec];rfl),map_add]
    map_smul':=by
      intro c x
      rw [traceSimpleChoice_field_eq D hD p (c•x) (c•traceSimpleChoice D hD p x) (by
        rw [map_smul,traceSimpleChoice_spec];rfl),map_smul]
      rfl }
  norm_map' x:=by
    change ‖coreSimpleFieldMap D p (traceSimpleChoice D hD p x)‖=‖x.val‖
    rw [coreSimpleMaps_norm D hD p,traceSimpleChoice_spec]

lemma traceSimpleIsometry_of_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    traceSimpleIsometry D hD p ⟨coreSimpleTraceMap D hD p q,⟨q,rfl⟩⟩=coreSimpleFieldMap D p q:=
  traceSimpleChoice_field_eq D hD p _ q rfl

end
end R407
