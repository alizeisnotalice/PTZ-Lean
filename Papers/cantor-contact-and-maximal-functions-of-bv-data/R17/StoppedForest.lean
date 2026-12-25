import R17.RefinementDefect

namespace R17
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stoppedEdgeWeight (parent:I→Option I) (p q:I):ℝ :=
  if parent q=some p then 1 else 0

/-- A stopped forest never duplicates a child's mass because every actual
nonroot node has exactly one declared parent. The total weighted child
mass minus internal mass is exactly terminal mass minus root mass. -/
theorem stoppedForest_mass_telescope (parent:I→Option I) (P:Finset I) (a:I→ℝ)
    (hp:∀p q,parent q=some p→p∈P):
    (∑ p∈P,((∑ q,stoppedEdgeWeight parent p q*a q)-a p)) =
      (∑ q∈univ\P,a q)-(∑ q∈univ.filter (fun q=>parent q=none),a q) := by
  rw [sum_sub_distrib,sum_comm]
  have Hchild :
      (∑ q,∑ p∈P,stoppedEdgeWeight parent p q*a q)=
        ∑ q∈univ.filter (fun q=>parent q≠none),a q := by
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    cases h:parent q with
    | none => simp [stoppedEdgeWeight,h]
    | some p =>
      simp_rw [stoppedEdgeWeight,h,Option.some.injEq,ite_mul,one_mul,zero_mul]
      rw [sum_ite_eq,if_pos (hp p q h)]
      simp
  rw [Hchild]
  have hRoot :
    (∑ q∈univ.filter (fun q=>parent q≠none),a q)+
      (∑ q∈univ.filter (fun q=>parent q=none),a q) = ∑ q,a q := by
    rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun q=>parent q=none) (f:=a),add_comm]
  have hLeaf :
    (∑ q∈univ\P,a q)+(∑q∈P,a q)=∑q,a q :=
      sum_sdiff (subset_univ P)
  linarith

/-- The exact squared-angle stopping cost for an arbitrary finite forest
of actual stopped nodes. Vector conservation is the only hypothesis:
ties/terminal leaves are allowed, and no scalar mass conservation is
assumed. This supplies the telescope in the marked-path proof of §4. -/
theorem stoppedForest_mark_charge (parent:I→Option I) (P M:Finset I)
    (a:I→ℝ) (θ:I→E) (ha:∀i,0≤a i) (hunit:∀i,‖θ i‖=1)
    (hp:∀p q,parent q=some p→p∈P)
    (hvec:∀p∈P,(∑q,(stoppedEdgeWeight parent p q*a q) • θ q)=a p • θ p)
    {ε:ℝ} (he:0<ε)
    (hmarked:∀q∈M,∃p,parent q=some p ∧ ε≤‖θ q-θ p‖) :
    (ε^2/2)*(∑ q∈M,a q)≤∑ q∈univ\P,a q := by
  have hdef (p:I) (hp':p∈P) :
    (∑ q,stoppedEdgeWeight parent p q*a q)-a p=
      (1/2:ℝ)*∑q,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 :=
    refinement_defect (stoppedEdgeWeight parent p) a θ (a p) (θ p) hunit (hunit p) (hvec p hp')
  have htotal:=stoppedForest_mass_telescope parent P a hp
  have H :
      (1/2:ℝ)*(∑ q,∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2) =
      (∑q∈univ\P,a q)-(∑q∈univ.filter (fun q=>parent q=none),a q) := by
    rw [sum_comm,mul_sum]
    refine (sum_congr rfl (fun p hp' => (hdef p hp').symm)).trans htotal
  have hweight (p q:I):0≤stoppedEdgeWeight parent p q:=by unfold stoppedEdgeWeight;split_ifs <;> norm_num
  have hsumnon (q:I):0≤∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 :=
    sum_nonneg (fun p _=>mul_nonneg (mul_nonneg (hweight p q) (ha q)) (sq_nonneg _))
  have hq (q:I) (hq:q∈M): ε^2*a q≤∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 := by
    obtain ⟨p,hqp,hθ⟩:=hmarked q hq
    have hpp := hp p q hqp
    have Hsingle:=single_le_sum (fun p _=>mul_nonneg
      (mul_nonneg (hweight p q) (ha q)) (sq_nonneg ‖θ q-θ p‖)) hpp
    have hf : stoppedEdgeWeight parent p q=1:=by simp [stoppedEdgeWeight,hqp]
    rw [hf,one_mul] at Hsingle
    exact (show ε^2*a q≤a q*‖θ q-θ p‖^2 from by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hθ 2) (ha q)).trans Hsingle
  have HS: ε^2*(∑q∈M,a q)≤∑q,∑p∈P,stoppedEdgeWeight parent p q*a q*‖θ q-θ p‖^2 := by
    rw [mul_sum]
    exact (sum_le_sum (fun q hq'=>hq q hq')).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ M) (fun q _ _=>hsumnon q))
  have hRootnon :0≤∑q∈univ.filter (fun q=>parent q=none),a q:=
    sum_nonneg (fun q _=>ha q)
  linarith

end
end R17
