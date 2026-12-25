import R17.PathNeighborhoodTransfer
import R17.PrefixMarkBudget

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def truncatedPath {N:ℕ} (p:Fin (N+1)→LatticeIndex d M) (k:ℕ):
    Fin (min k N+1)→LatticeIndex d M:=
  fun j=>p ⟨j.val,by have H:=j.isLt;have H':min k N≤N:=min_le_right _ _;omega⟩

def terminalMarkDirection {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):X d:=
  prefixMarkDirection θ ε (min k N) (truncatedPath p k)

def terminalMarked {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):Prop:=
  k≤N∧prefixMarked θ ε (min k N) (truncatedPath p k)

def pathMarkCost {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):ℝ:=
  if terminalMarked p θ ε k then 1 else 0

lemma prefixMarkDirection_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarkDirection θ ε k p=prefixMarkDirection θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma prefixMarked_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarked θ ε k p=prefixMarked θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma terminalMark_close {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) {ε:ℝ} (he:0≤ε) {k:ℕ} (hk:k≤N):
    ‖θ k (p ⟨k,by omega⟩)-terminalMarkDirection p θ ε k‖≤ε:=by
  have H:=prefixMarkDirection_close θ he (min k N) (truncatedPath p k)
  unfold terminalMarkDirection
  have h: min k N=k:=min_eq_left hk
  have hv:truncatedPath p k (Fin.last (min k N))=p ⟨k,by omega⟩:=by
    unfold truncatedPath
    apply congrArg p
    apply Fin.ext
    exact h
  have hd:θ (min k N) (truncatedPath p k (Fin.last (min k N)))=θ k (p ⟨k,by omega⟩):=by rw [hv,h]
  rw [hd] at H
  exact H

lemma terminalMark_no_next {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤N)
    (hm:¬terminalMarked p θ ε (k+1)):
    terminalMarkDirection p θ ε (k+1)=terminalMarkDirection p θ ε k:=by
  by_cases he:k=N
  · subst k
    have h:min (N+1) N=N:=min_eq_right (Nat.le_succ _)
    unfold terminalMarkDirection
    have h':min N N=N:=min_eq_left le_rfl
    refine prefixMarkDirection_congr θ ε (h.trans h'.symm) _ _ ?_
    intro j;rfl
  · have hk':k+1≤N:=by omega
    have h0:min k N=k:=min_eq_left hk
    have h1:min (k+1) N=k+1:=min_eq_left hk'
    let t:Fin (k+2)→LatticeIndex d M:=fun j=>p ⟨j.val,by have H:=j.isLt;omega⟩
    let q:Fin (k+1)→LatticeIndex d M:=Fin.init t
    have hT:terminalMarkDirection p θ ε (k+1)=prefixMarkDirection θ ε (k+1) t:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h1 _ _ ?_
      intro j;rfl
    have hQ:terminalMarkDirection p θ ε k=prefixMarkDirection θ ε k q:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h0 _ _ ?_
      intro j;rfl
    have hn:¬prefixMarked θ ε (k+1) t:=by
      intro H
      apply hm
      refine ⟨hk',?_⟩
      have he':prefixMarked θ ε (min (k+1) N) (truncatedPath p (k+1))=prefixMarked θ ε (k+1) t:=by
        refine prefixMarked_congr θ ε h1 _ _ ?_
        intro j;rfl
      rwa [he']
    rw [hT,hQ,prefixMarkDirection]
    rw [if_neg]
    exact hn

lemma pathMarkCost_nonneg {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):0≤pathMarkCost p θ ε k:=by
  unfold pathMarkCost
  split_ifs <;> norm_num

lemma pathMarkCost_after_end {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    pathMarkCost p θ ε (N+1)=0:=by
  unfold pathMarkCost terminalMarked
  rw [if_neg (by omega)]

/-- One-step-shifted mark charges stay controlled by the same suffix
mark sum, because the Mark direction is frozen after the terminal step. -/
lemma pathMark_shift {N m:ℕ} (hm:m≤N) (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    (∑k∈Icc m N,pathMarkCost p θ ε (k+1))≤∑k∈Icc m N,pathMarkCost p θ ε k:=by
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  have H:=sum_Ico_sub (pathMarkCost p θ ε) (show m≤N+1 by omega)
  rw [sum_sub_distrib,←he,pathMarkCost_after_end] at H
  linarith [pathMarkCost_nonneg p θ ε m]

/-- Endpoint path replacement cost for arbitrary actual finite birth
suffix. The good runs use the true clipped transition probabilities,
the angular deficit buys every bad spatial level, and mark changes
are charged only at their genuine reset times. -/
theorem actualTerminalPath_rates {N m:ℕ} (hm:m≤N)
    (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s k*(M:ℝ)):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
    (∑k∈Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+
      2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let φ:=fun k z=>paddedHat (s k) z₀ z y
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let B:=fun k=>decide (k=0∨(τ/16)^2<e k∨terminalMarked p θ (τ/8) (k+1))
  let mark:=terminalMarkDirection p θ (τ/8)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ k y
  have hQm:∀k,∑i,marginals Q u k i=1:=fun k=>(marginals_mass _ _ hQ k).trans hum
  have hEq:Q=mixedDirectionRow τ lab Θ ν φ:=by
    funext k
    unfold Q mixedDirectionRow gridMixedRow gridReplacementRow
    rfl
  have hbad:∀k,B k=false→k≠0∧e k≤(τ/16)^2∧¬terminalMarked p θ (τ/8) (k+1):=by
    intro k hk
    have H:¬(k=0∨(τ/16)^2<e k∨terminalMarked p θ (τ/8) (k+1)):=by simpa [B] using hk
    exact ⟨fun h=>H (Or.inl h),le_of_not_gt (fun h=>H (Or.inr (Or.inl h))),fun h=>H (Or.inr (Or.inr h))⟩
  have hmark:∀k∈Icc m N,B k=false→mark (k+1)=mark k:=fun k hk hb=>
    terminalMark_no_next p θ _ (mem_Icc.mp hk).2 (hbad k hb).2.2
  have hnear:∀k∈Icc m N,B k=false→∀z,φ k z≠0→‖Θ k z-mark k‖≤3*τ/16:=by
    intro k hk hb z hz
    have hkN: k≤N:=(mem_Icc.mp hk).2
    have he':(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hkN
    have hn:z∈gridNeighborhood 80 (p ⟨k,by omega⟩):=by
      have H0:tensorHat (s k) z.1 y≠0:=by
        change paddedHat (s k) z₀ z y≠0 at hz
        rw [paddedHat_eq_interior (hs k) z₀ _ (hyin k hkN)] at hz
        exact hz
      apply path_active_neighborhood s hs hhalf p hp hkN le_rfl y _ z (Or.inr H0)
      intro i
      have H1:|y i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [y,Fin.last]
      rw [H1]
      exact mul_nonneg (by norm_num) (hs N).le
    have H:=spatialDefect_dominates (a k) (θ k) hn
    have H': ‖Θ k z-θ k (p ⟨k,by omega⟩)‖^2≤(τ/16)^2:=by
      have H0:= (hbad k hb).2.1
      unfold e at H0
      rw [he'] at H0
      exact H.trans H0
    have H1:‖Θ k z-θ k (p ⟨k,by omega⟩)‖≤τ/16:=by nlinarith [norm_nonneg (Θ k z-θ k (p ⟨k,by omega⟩))]
    have H2:=terminalMark_close p θ (show 0≤τ/8 by positivity) hkN
    have H3:=norm_add_le (Θ k z-θ k (p ⟨k,by omega⟩)) (θ k (p ⟨k,by omega⟩)-mark k)
    rw [sub_add_sub_cancel] at H3
    linarith
  have H:=mixedAngular_suffix hτ lab Θ ν φ (fun k z=>paddedHat_nonneg _ _ _ _)
    (fun k=>paddedHat_sum _ _ _) u hu hum mark B hm (by simp [B]) hmark hnear hν
  rw [←hEq] at H
  let R:=fun k=>mixedDirectionRate τ lab Θ φ (marginals Q u k) k
  have heq:∀k,(∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))=R k+e k:=by
    intro k
    simp_rw [mul_add,sum_add_distrib,←sum_mul,hQm,one_mul]
    congr 1
    unfold gridMixedRate R mixedDirectionRate
    by_cases he:k=0
    · simp only [if_pos he,mul_one,hQm]
    · simp only [if_neg he]
      rfl
  have hB:∀k,(if B k then (1:ℝ) else 0)≤(if k=0 then 1 else 0)+e k/(τ/16)^2+
      pathMarkCost p θ (τ/8) (k+1):=by
    intro k
    have hn:0≤e k:=spatialDefect_nonneg _ _ _
    have hdiv:0≤e k/(τ/16)^2:=div_nonneg hn (sq_nonneg _)
    have hp0:=pathMarkCost_nonneg p θ (τ/8) (k+1)
    unfold B
    by_cases hb:k=0∨(τ/16)^2<e k∨terminalMarked p θ (τ/8) (k+1)
    · rw [decide_eq_true_eq.mpr hb,if_pos rfl]
      rcases hb with h|h|h
      · rw [if_pos h];linarith
      · have H:1≤e k/(τ/16)^2:=(le_div_iff₀ (by positivity)).mpr (by linarith)
        split_ifs <;> linarith
      · unfold pathMarkCost
        rw [if_pos h]
        split_ifs <;> linarith
    · simp only [decide_eq_false_iff_not.mpr hb,Bool.false_eq_true,if_false]
      split_ifs <;> linarith
  have HB:=sum_le_sum (s:=Icc m N) (fun k _=>hB k)
  simp_rw [sum_add_distrib,←sum_div] at HB
  have Hfirst:(∑k∈Icc m N,if k=0 then (1:ℝ) else 0)≤1:=by
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  have Hshift:=pathMark_shift hm p θ (τ/8)
  change (∑k∈Icc m N,∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))≤_
  simp_rw [heq,sum_add_distrib]
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤_
  change (∑k∈Icc m N,R k)≤_ at H
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k
  rw [show (1+2/(τ/16)^2)*(∑k∈Icc m N,e k)=(∑k∈Icc m N,e k)+2*((∑k∈Icc m N,e k)/(τ/16)^2) by ring]
  linarith only [H,HB,Hfirst,Hshift]

end
end R17
