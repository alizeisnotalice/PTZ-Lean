import R17.PrefixForest
import R17.PrefixMarkBudget

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualPrefixMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I):ℝ:=
  prefixMass w a (prefixLevel p) p.2

lemma actualPrefixMass_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) {N:ℕ} (p:PrefixNode N I):
    0≤actualPrefixMass w a p:=by
  unfold actualPrefixMass prefixMass
  exact mul_nonneg (prefixCoeff_nonneg w hw _ _) (ha _ _)

lemma actualPrefixMass_child (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I)
    (hp:prefixLevel p<N) (q:I):
    actualPrefixMass w a (prefixChild p hp q)=
      prefixMass w a (prefixLevel p+1) (Fin.snoc p.2 q):=rfl

lemma actualPrefixMass_growth (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p<N):
    actualPrefixMass w a p≤childTotal prefixParent (actualPrefixMass w a) p:=by
  rw [prefixNode_mass_children p hp]
  simp_rw [actualPrefixMass_child]
  exact prefixMass_scalar_refine w a hw ha (prefixLevel p) p.2

def prefixAt {N k:ℕ} (hk:k≤N) (p:Fin (k+1)→I):PrefixNode N I:=
  ⟨⟨k,by omega⟩,p⟩

lemma prefixAt_level {N k:ℕ} (hk:k≤N) (p:Fin (k+1)→I):prefixLevel (prefixAt hk p)=k:=rfl

lemma prefixAt_mass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N k:ℕ} (hk:k≤N) (p:Fin (k+1)→I):
    actualPrefixMass w a (prefixAt hk p)=prefixMass w a k p:=rfl

/-- Sum over the actual nodes of one level is exactly sum over all
finite prefixes of that length. -/
lemma sum_prefixAt {B:Type*} [AddCommMonoid B] {N k:ℕ} (hk:k≤N) (f:PrefixNode N I→B):
    (∑p:Fin (k+1)→I,f (prefixAt hk p))=
      ∑q∈(univ:Finset (PrefixNode N I)).filter (fun q=>prefixLevel q=k),f q:=by
  refine Finset.sum_bij (fun p _=>prefixAt hk p) ?_ ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro p hp q hq he
    have H:=heq_of_eq he
    have HV:HEq (prefixAt hk p).2 (prefixAt hk q).2 := by
      cases he
      exact HEq.rfl
    exact eq_of_heq HV
  · intro q hq
    have h:= (mem_filter.mp hq).2
    let p:Fin (k+1)→I:=fun i=>q.2 ⟨i.val,by have hi:=i.isLt;unfold prefixLevel at h;omega⟩
    refine ⟨p,mem_univ _,?_⟩
    refine prefixNode_ext (by simpa [prefixAt,prefixLevel] using h.symm) ?_
    intro i
    rfl
  · intro p _
    rfl

/-- The exact weighted marginal of an actual unrolled tree with any
scalar observable depending on the terminal label of each prefix. -/
lemma prefixMass_label_sum (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hc:∀k q,∑p,w k p q=1) (k:ℕ) (f:I→ℝ):
    (∑p:Fin (k+1)→I,prefixMass w a k p*f (p (Fin.last k)))=∑q,a k q*f q:=by
  have H:=prefixMass_level_total w (fun k q=>a k q*f q) hc k
  simpa only [prefixMass,mul_assoc] using H

/-- The terminal born-by-k population exactly recovers the per-level
observable of the original all-grid refinement. This is the actual
source path occupation, not an assumption on a terminal-path law. -/
theorem actualPrefix_terminal_occupation (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N k:ℕ} (hk:k≤N) (f:I→ℝ):
    (∑q:PrefixNode N I,(∑m∈range (k+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)*ancestralPullback prefixParent (fun p=>f (prefixLabel p)) (N-k) q)=
        ∑q,a k q*f q:=by
  have H:=terminalBirth_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N k hk
    (fun p q h=>prefixParent_level h) (fun p=>by change p.1.val≤N;exact Nat.le_of_lt_succ p.1.isLt)
    (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (fun p=>f (prefixLabel p))
  rw [H,←sum_prefixAt hk]
  exact prefixMass_label_sum w a hc k f

/-- Nonnegative terminal masses; total terminal population is the
true mass at the finest level, with no extraneous normalization. -/
theorem actualPrefix_terminal_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)=∑q,a N q:=by
  have H:=actualPrefix_terminal_occupation w a hw ha hc hg (N:=N) (k:=N) le_rfl (fun _=>1)
  simp only [Nat.sub_self,ancestralPullback,mul_one] at H
  exact H

end
end R17
