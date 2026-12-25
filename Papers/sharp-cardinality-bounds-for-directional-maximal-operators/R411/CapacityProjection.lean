import R411.CapacityGeometry
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma hyperplane_empty_interior {d:ℕ}{z:DVec d}(hz:z≠0):
    interior {v:DVec d|inner ℝ z v=0}=∅:=by
  let S:Submodule ℝ (DVec d):=(ℝ∙z)ᗮ
  have eq:(S:Set (DVec d))={v:DVec d|inner ℝ z v=0}:=by
    ext v;exact Submodule.mem_orthogonal_singleton_iff_inner_right
  by_contra! H
  have hs:(interior (S:Set (DVec d))).Nonempty:=by rwa [eq]
  have top:=S.eq_top_of_nonempty_interior' hs
  have m:z∈S:=top ▸ Submodule.mem_top
  change z∈(S:Set (DVec d)) at m
  rw [eq] at m
  change inner ℝ z z=0 at m
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at m
  exact hz m

/-- Every finite family of nonzero vectors admits one common direction
with all inner products nonzero, by actual closed hyperplane avoidance. -/
theorem finite_avoid_hyperplanes {d:ℕ}{I:Type}[Fintype I](a:I→DVec d)(h:∀ i,a i≠0):
    ∃ v:DVec d,∀ i,inner ℝ (a i) v≠0:=by
  let H (i:I):Set (DVec d):={v|inner ℝ (a i) v=0}
  have C:∀ i,IsClosed (H i):=fun i=>isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have E:∀ i,interior (H i)=∅:=fun i=>hyperplane_empty_interior (h i)
  have U:=Arrangement.finite_union_empty_interior H C E
  by_contra! neg
  have all:(⋃ i,H i)=univ:=eq_univ_of_forall fun v=>mem_iUnion.mpr (neg v)
  rw [all,interior_univ] at U
  exact Set.univ_nonempty.ne_empty U

theorem separating_direction {d:ℕ}(hd:0<d){Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y):
    ∃ v:DVec d,v≠0 ∧ Function.Injective (fun i=>inner ℝ v (y i)):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let u:DVec d:=(WithLp.equiv 2 _).symm (fun _=>1)
  have u0:u≠0:=by intro eq;have H:=congrArg (fun x:DVec d=>x ⟨0,hd⟩) eq;change (1:ℝ)=0 at H;norm_num at H
  let I := Option {p:Q×Q // p.1≠p.2}
  let a:I→DVec d:=fun i=>match i with
    | none=>u
    | some p=>y p.val.1-y p.val.2
  have A:∀ i,a i≠0:=by
    intro i;cases i with
    | none=>exact u0
    | some p=>exact sub_ne_zero.mpr (fun he=>p.property (inj he))
  obtain ⟨v,hv⟩:=finite_avoid_hyperplanes a A
  refine ⟨v,?_,?_⟩
  · intro E;have H:=hv none;rw [E,inner_zero_right] at H;exact H rfl
  · intro r s E
    by_contra ne
    have H:=hv (some ⟨(r,s),ne⟩)
    change inner ℝ (y r-y s) v≠0 at H
    beta_reduce at E
    rw [real_inner_comm,inner_sub_right,E,sub_self] at H
    exact H rfl
end
end R411.Capacity
