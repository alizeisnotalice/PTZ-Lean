import R17.TerminalPathRates

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prefixBirthLaw (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (N m:ℕ) (q:PrefixNode N I):ℝ:=
  terminalBirthMass prefixParent (actualPrefixMass w a) prefixLevel N m q

lemma prefixBirthLaw_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I):
    0≤prefixBirthLaw w a N m q:=by
  apply terminalBirthMass_nonneg _ _ _ _ (actualPrefixMass_nonneg w a hw ha)
  intro p q h
  exact actualPrefixMass_growth w a hw hg p (by have H:=prefixParent_level h
                                                have hN:prefixLevel q≤N:=Nat.le_of_lt_succ q.1.isLt
                                                omega)

lemma prefixBirthLaw_positive (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I) (h:0< prefixBirthLaw w a N m q):
    ∃p:Fin (N+1)→I,q=prefixAt le_rfl p∧prefixCoeff w N p≠0:=by
  have H:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h
      have hN:prefixLevel q≤N:=Nat.le_of_lt_succ q.1.isLt
      omega)) m q h
  let p:Fin (N+1)→I:=fun i=>q.2 ⟨i.val,by have Hi:=i.isLt;have H0:=H.1;unfold prefixLevel at H0;omega⟩
  have he:q=prefixAt le_rfl p:=by
    refine prefixNode_ext (by exact H.1) ?_
    intro i
    rfl
  refine ⟨p,he,?_⟩
  have H1:=H.2
  rw [he,prefixAt_mass] at H1
  unfold prefixMass at H1
  exact left_ne_zero_of_mul (ne_of_gt H1)

/-- Actual total terminal mass with all birth times and path indices. -/
lemma prefixBirthLaw_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q)=∑q,a N q:=
  actualPrefix_terminal_total w a hw ha hc hg N

def prefixLabelObservable {N:ℕ} (f:ℕ→I→ℝ) (k:ℕ) (q:PrefixNode N I):ℝ:=f k (prefixLabel q)

def prefixMarkedObservable {N:ℕ} (θ:ℕ→I→E) (ε:ℝ) (_k:ℕ) (q:PrefixNode N I):ℝ:=
    if prefixMarked θ ε (prefixLevel q) q.2 then 1 else 0

theorem prefixBirthLaw_suffix_label (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (f:ℕ→I→ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q))=
      ∑k∈range (N+1),∑q,a k q*f k q:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixLabelObservable f)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  exact prefixMass_label_sum w a hc k (f k)

theorem prefixBirthLaw_suffix_mark (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (θ:ℕ→I→E) (ε:ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q))=
      ∑k∈range (N+1),markedLevelMass w a θ ε k:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixMarkedObservable θ ε)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  unfold markedLevelMass
  apply sum_congr rfl
  intro p _
  change prefixMass w a k p*(if prefixMarked θ ε k p then 1 else 0)=_
  split_ifs <;> ring

lemma prefixBirthLaw_mark_total_le (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ):
    (∑k∈range (N+1),markedLevelMass w a θ ε k)≤
      (∑q,a 0 q)+(2/ε^2)*(∑q,a N q):=by
  have H:=prefixMark_total w a θ hw ha hc hθ hvec ε he.le N
  have H0:markedLevelMass w a θ ε 0=∑q,a 0 q:=by
    unfold markedLevelMass
    simp only [prefixMarked,if_true]
    exact prefixMass_level_total w a hc 0
  rw [sum_range_succ'] -- first slot followed by successor slots
  rw [H0]
  have Hd: (∑k∈range N,markedLevelMass w a θ ε (k+1))≤(2/ε^2)*(∑q,a N q):=by
    rw [show (2/ε^2)*(∑q,a N q)=(∑q,a N q)/(ε^2/2) by ring]
    apply (le_div_iff₀ (by positivity :0<ε^2/2)).mpr
    simpa [mul_comm] using H
  linarith

/-- Actual global occupation receiver. Once a bound on every positive
terminal suffix is proved from its own geometry and Markov dynamics,
the whole global spatial charge follows with no repetition factor.
The two charged observables here are exactly the per-cell angular
defect and the genuine path mark process. -/
theorem prefixGlobal_receiver (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ) (f e:ℕ→I→ℝ) (C₀ C₁ C₂:ℝ) (hC₂:0≤C₂)
    (hpath:∀m≤N,∀q:PrefixNode N I,0< prefixBirthLaw w a N m q→
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q)≤
        C₀+C₁*(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q)+
        C₂*∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q):
    (∑k∈range (N+1),∑q,a k q*f k q)≤
      C₀*(∑q,a N q)+C₁*(∑k∈range (N+1),∑q,a k q*e k q)+
      C₂*((∑q,a 0 q)+(2/ε^2)*(∑q,a N q)):=by
  let P:=prefixBirthLaw w a N
  let F:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q
  let A:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q
  let T:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q
  have H:∀q m,m≤N→P m q*F m q≤P m q*(C₀+C₁*A m q+C₂*T m q):=by
    intro q m hm
    have H0:=prefixBirthLaw_nonneg w a hw ha hg N m q
    by_cases h:P m q=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hpath m hm q (lt_of_le_of_ne H0 (Ne.symm h))) H0
  have HH:=sum_le_sum (s:=univ) (fun q _=>sum_le_sum (s:=range (N+1)) (fun m hm=>H q m (by have H:=mem_range.mp hm;omega)))
  have heq:∀q m,P m q*(C₀+C₁*A m q+C₂*T m q)=C₀*P m q+C₁*(P m q*A m q)+C₂*(P m q*T m q):=by intro q m;ring
  simp_rw [heq,sum_add_distrib,←mul_sum] at HH
  rw [prefixBirthLaw_total w a hw ha hc hg N] at HH
  have Hf:=prefixBirthLaw_suffix_label w a hw ha hc hg N f
  have He:=prefixBirthLaw_suffix_label w a hw ha hc hg N e
  have Hm:=prefixBirthLaw_suffix_mark w a hw ha hg N θ ε
  change _≤_ at HH
  change (∑q,∑m∈range (N+1),P m q*F m q)=_ at Hf
  change (∑q,∑m∈range (N+1),P m q*A m q)=_ at He
  change (∑q,∑m∈range (N+1),P m q*T m q)=_ at Hm
  rw [Hf,He,Hm] at HH
  exact HH.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (prefixBirthLaw_mark_total_le w a θ hw ha hc hθ hvec he N) hC₂) _)

end
end R17
