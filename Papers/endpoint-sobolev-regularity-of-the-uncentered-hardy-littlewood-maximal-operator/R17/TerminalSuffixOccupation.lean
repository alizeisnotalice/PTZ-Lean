import R17.PrefixBirth
import R17.GeometricHistoryBudget

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Exchange arbitrary signed finite suffix rewards with initial
birth-time prefixes. This is purely a finite exact sum identity. -/
theorem suffix_prefix_exchange (N:ℕ) (P:ℕ→I→ℝ) (C:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),P m q*(∑k∈Icc m N,C k q))=
      ∑k∈range (N+1),∑q:I,(∑m∈range (k+1),P m q)*C k q:=by
  have H:∀m:(ℕ),Icc m N=(range (N+1)).filter (fun k=>m≤k):=by
    intro m
    ext k
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  calc
    _=∑q:I,∑m∈range (N+1),∑k∈range (N+1),P m q*(if m≤k then C k q else 0):=by
      simp_rw [H,sum_filter,mul_sum]
    _=∑q:I,∑k∈range (N+1),∑m∈range (N+1),P m q*(if m≤k then C k q else 0):=by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
    _=∑k∈range (N+1),∑q:I,∑m∈range (N+1),P m q*(if m≤k then C k q else 0):=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro q hq
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      have he:(range (N+1)).filter (fun m=>m≤k)=range (k+1):=by
        ext m
        have hk':=mem_range.mp hk
        simp only [mem_filter,mem_range]
        omega
      rw [he]
/-- Exact occupation of the actual terminal refinement tree, for all
suffix times and arbitrary actual prefix observables, including marks
that depend on the entire preceding refinement prefix. -/
theorem terminalBirth_suffix_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (hN:∀p,lev p≤N) (ha:∀p,0≤a p)
    (hgrowth:∀p,lev p<N→ a p≤childTotal parent a p)
    (f:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),terminalBirthMass parent a lev N m q*
      (∑k∈Icc m N,ancestralPullback parent (f k) (N-k) q))=
      ∑k∈range (N+1),∑q∈univ.filter (fun q=>lev q=k),a q*f k q:=by
  rw [suffix_prefix_exchange]
  apply sum_congr rfl
  intro k hk
  exact terminalBirth_occupation parent a lev N k (by have H:=mem_range.mp hk;omega) hlev hN ha hgrowth (f k)

lemma terminalBirthMass_le_arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (ha:∀p,0≤a p) (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p)
    (m:ℕ) (q:I):
    terminalBirthMass parent a lev N m q≤arrival parent a lev N q:=by
  have H:=single_le_sum (s:=range (m+1)) (fun j _=>terminalBirthMass_nonneg parent a lev N ha hgrowth j q)
    (mem_range.mpr (Nat.lt_succ_self m))
  rw [terminalBirthMass_partial] at H
  exact H.trans (cappedArrival_le_arrival parent a lev m ha hgrowth N q)

/-- A positive terminal-born mass lies at the true final level and has
a strictly positive prescribed prefix mass. In particular zero
interpolation paths can never create bogus terminal geometry. -/
lemma terminalBirthMass_positive_support (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (ha:∀p,0≤a p) (hgrowth:∀p q,parent q=some p→ a p≤childTotal parent a p)
    (m:ℕ) (q:I) (h:0<terminalBirthMass parent a lev N m q):
    lev q=N∧0<a q:=by
  have H:=h.trans_le (terminalBirthMass_le_arrival parent a lev N ha hgrowth m q)
  rw [arrival_occupation parent a lev hlev] at H
  split_ifs at H with he
  · exact ⟨he,H⟩
  · linarith

lemma prefixAt_parent {N k:ℕ} (hk:k+1≤N) (p:Fin (k+2)→I):
    prefixParent (prefixAt hk p)=some (prefixAt (show k≤N by omega) (Fin.init p)):=by
  have H:prefixChild (prefixAt (show k≤N by omega) (Fin.init p)) (by change k<N;omega)
      (p (Fin.last (k+1)))=prefixAt hk p:=by
    change (⟨⟨k+1,_⟩,Fin.snoc (Fin.init p) (p (Fin.last (k+1)))⟩:PrefixNode N I)=_
    rw [Fin.snoc_init_self]
    rfl
  rw [←H,prefixParent_child]

/-- The true ancestor pullback on an actual prefix is evaluation on its
literal truncated tuple, including all earlier labels. -/
theorem prefixAt_ancestor {N:ℕ} (f:PrefixNode N I→ℝ):
    ∀l k (hl:l≤k) (hk:k≤N) (p:Fin (k+1)→I),
    ancestralPullback prefixParent f l (prefixAt hk p)=
      f (prefixAt (show k-l≤N by omega) (fun j:Fin (k-l+1)=>p ⟨j.val,by have H:=j.isLt;omega⟩)):=by
  intro l
  induction l with
  | zero=>
    intro k hl hk p
    rw [ancestralPullback]
    congr
  | succ l ih=>
    intro k hl hk p
    cases k with
    | zero=>omega
    | succ k=>
      rw [ancestralPullback_parent prefixParent f l (prefixAt_parent hk p),
        ih k (by omega) (by omega) (Fin.init p)]
      have H:k-l=k+1-(l+1):=by omega
      apply congrArg f
      refine prefixNode_ext (by exact H) ?_
      intro j
      rfl

end
end R17
