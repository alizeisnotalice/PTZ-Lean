import R324.ActualJumpPerturbation
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Across disjoint genuine intervals crossing distinct blocks, each
starting block and each ending block is used at most once. -/
lemma crossBlock_inj_start {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.1) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
lemma crossBlock_inj_end {k:Time N→ℤ}(hk:Monotone k){T:Finset (Interval N)}
    (hT:DisjointFamily T)(hCross:∀p∈T,k p.1<k p.2):
    Set.InjOn (fun p:Interval N=>k p.2) (↑T:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases hT.2 p hp q hq hn with h|h
  · exact (not_le_of_gt (hCross q hq)) (by simpa only [he] using hk h)
  · exact (not_le_of_gt (hCross p hp)) (by simpa only [←he] using hk h)

/-- Actual finite short-error square estimate. All crossings cost at
most one start and end per shell; adjacent same-shell intervals are
charged to the single disjoint radial budget of that shell. -/
theorem finiteBlock_path_square_budget (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤B j)
    (T:Finset (Interval N))(hT:DisjointFamily T):
    ∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2)≤5*∑j∈S,B j:=by
  classical
  let T₀:=T.filter (fun p=>k p.1=k p.2)
  let T₁:=T.filter (fun p=>k p.1≠k p.2)
  let F:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖a p.2-a p.1‖^2)
  have hD0:DisjointFamily T₀:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hD1:DisjointFamily T₁:=disjointFamily_subset hT (Finset.filter_subset _ _)
  have hCross:∀p∈T₁,k p.1<k p.2:=by
    intro p hp
    exact lt_of_le_of_ne (hk (hD1.1 p hp).le) (Finset.mem_filter.mp hp).2
  have hEq:(∑p∈T₀,F p)+(∑p∈T₁,F p)=∑p∈T,F p:=Finset.sum_filter_add_sum_filter_not T _ F
  have h0:(∑p∈T₀,F p)≤∑j∈S,B j:=by
    rw [←Finset.sum_fiberwise_of_maps_to (s:=T₀) (t:=S) (g:=fun p=>k p.1) (fun p _=>hS p.1) F]
    apply Finset.sum_le_sum
    intro j hj
    apply hSame j hj _ (disjointFamily_subset hD0 (Finset.filter_subset _ _))
    intro p hp
    have hh:=Finset.mem_filter.mp hp
    exact ⟨hh.2,((Finset.mem_filter.mp hh.1).2).symm.trans hh.2⟩
  have hL:∑p∈T₁,B (k p.1)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_start hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.1)
  have hR:∑p∈T₁,B (k p.2)≤∑j∈S,B j:=by
    rw [←Finset.sum_image (crossBlock_inj_end hk hD1 hCross)]
    exact Finset.sum_le_sum_of_subset (by
      intro j hj;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp hj;exact hS p.2)
  have hP:∀p:Interval N,F p≤2*(B (k p.1)+B (k p.2)):=by
    intro p
    have h:=ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a p.2) (a p.1)) 2).trans
      (show (‖a p.2‖+‖a p.1‖)^2≤2*(‖a p.1‖^2+‖a p.2‖^2) by nlinarith only [sq_nonneg (‖a p.2‖-‖a p.1‖)]))
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h
    exact h.trans (mul_le_mul_left' (add_le_add (hOne _) (hOne _)) _)
  have h1:(∑p∈T₁,F p)≤4*∑j∈S,B j:=by
    refine (Finset.sum_le_sum (fun p _=>hP p)).trans ?_
    rw [←Finset.mul_sum,Finset.sum_add_distrib]
    exact (mul_le_mul_left' (add_le_add hL hR) 2).trans_eq (by ring)
  rw [←hEq]
  exact (add_le_add h0 h1).trans_eq (by ring)

theorem finiteBlock_jump_bound (a:Time N→E)(k:Time N→ℤ)(hk:Monotone k)
    (S:Finset ℤ)(hS:∀i,k i∈S)(B:ℤ→ℝ≥0∞)
    (hOne:∀i,ENNReal.ofReal (‖a i‖^2)≤B (k i))
    (hSame:∀j∈S,∀T:Finset (Interval N),DisjointFamily T→
      (∀p∈T,k p.1=j∧k p.2=j)→
      (∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤B j)
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞)≤5*∑j∈S,B j:=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily a lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨T,hT,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he]
  have hJ:FiniteJumpFamily a lam T:=(Finset.mem_filter.mp hT).2
  have h1:ENNReal.ofReal (lam^2)*(T.card:ℝ≥0∞)≤∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^2):=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2))
  exact h1.trans (finiteBlock_path_square_budget a k hk S hS B hOne hSame T hJ.1)
end
end R324
