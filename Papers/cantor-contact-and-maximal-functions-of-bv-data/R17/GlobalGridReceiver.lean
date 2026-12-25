import R17.GridReceiverSup
import R17.GlobalAngularCharge

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma prefixCoeff_congr_before {J:Type*} [Fintype J] [DecidableEq J]
    (w w':ℕ→J→J→ℝ) (N:ℕ) (h:∀k<N,∀p q,w k p q=w' k p q):
    ∀k≤N,∀p:Fin (k+1)→J,prefixCoeff w k p=prefixCoeff w' k p:=by
  intro k
  induction k with
  | zero=>intro _ p;rfl
  | succ k ih=>
    intro hk p
    rw [prefixCoeff,prefixCoeff,ih (by omega),h k (by omega)]

lemma terminal_ancestor_label {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (f:ℕ→LatticeIndex d M→ℝ) {k:ℕ} (hk:k≤N):
    ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p)=
      f k (p ⟨min k N,by omega⟩):=by
  rw [prefixAt_ancestor (prefixLabelObservable f k) (N-k) N (by omega) le_rfl p]
  unfold prefixLabelObservable prefixLabel prefixAt
  congr 1
  apply congrArg p
  apply Fin.ext
  simp only [Fin.val_last]
  omega

lemma terminal_ancestor_mark {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤N):
    ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) (prefixAt le_rfl p)=
      pathMarkCost p θ ε k:=by
  rw [prefixAt_ancestor (prefixMarkedObservable θ ε k) (N-k) N (by omega) le_rfl p]
  unfold prefixMarkedObservable pathMarkCost terminalMarked
  simp only [hk,true_and]
  congr 1
  refine prefixMarked_congr θ ε (show N-(N-k)=min k N by omega) _ _ ?_
  intro j
  rfl

/-- The actual global source weighted history estimate (4.6), at the
true finite padded grid. The only remaining spatial premises are the
vector mass conservation and positivity of the actual padding on
positive terminal paths. -/
theorem gridReceiver_global {N:ℕ}
    (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (w:ℕ→LatticeIndex d M→LatticeIndex d M→ℝ)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hweights:∀k<N,∀p q,w k p q=interpolationCoeff (s k) p.1 q.1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k p,(∑q,(w k p q*a (k+1) q) • θ (k+1) q)=a k p • θ k p)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (hpad:∀p:Fin (N+1)→LatticeIndex d M,
      prefixCoeff w N p≠0→0<a N (p (Fin.last N))→
      (∀k≤N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s k*(M:ℝ))∧
      (∀k (hk:k≤N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤k,∀i,|x i|<s l*(M:ℝ))):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
      (52*K)*(∑q,a N q)+(4*(1+2/(τ/16)^2)*K)*
        (∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)+
      (8*K)*((∑q,a 0 q)+(2/(τ/8)^2)*(∑q,a N q)):=by
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let f:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let e:=fun k q=>spatialDefect (a k) (θ k) q
  have hC:0≤C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hg:∀k p,a k p≤∑q,w k p q*a (k+1) q:=fun k p=>
    refinement_scalar_le (w k p) (a (k+1)) (θ (k+1)) (a k p) (θ k p)
      (hw k p) (ha (k+1)) (hθ (k+1)) (hθ k p) (hvec k p)
  refine prefixGlobal_receiver w a θ hw ha hc hg hθ hvec (show 0<τ/8 by positivity) N f e
    (52*K) (4*(1+2/(τ/16)^2)*K) (8*K) (mul_nonneg (by norm_num) hK) ?_
  intro m hm q hq
  obtain ⟨p,he,hp⟩:=prefixBirthLaw_positive w a hw ha hg N m q hq
  have hsupport:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h;have hN:prefixLevel q≤N:=Nat.le_of_lt_succ q.1.isLt;omega)) m q hq
  rw [he,prefixAt_mass] at hsupport
  have haN:0<a N (p (Fin.last N)):=by
    have H:=hsupport.2
    unfold prefixMass at H
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (prefixCoeff_nonneg w hw N p) h]
  have hpad':=hpad p hp haN
  have hp':prefixCoeff (fun k p q=>interpolationCoeff (s k) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before w _ N hweights N le_rfl p]
    exact hp
  rw [he]
  have Hf:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,f k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p f (mem_Icc.mp hk).2
  have He:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,e k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p e (mem_Icc.mp hk).2
  have Hm:(∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ (τ/8) k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=sum_congr rfl fun k hk=>terminal_ancestor_mark p θ (τ/8) (mem_Icc.mp hk).2
  rw [Hf,He,Hm]
  refine (path_spatialReceiverCharge hm s hs hhalf hτ z₀ lab a θ hθ ν hν u hu hum p hp' hpad'.1 hpad'.2).trans_eq ?_
  change K*(52+4*(1+2/(τ/16)^2)*(∑k∈Icc m N,e k (p ⟨min k N,by omega⟩))+8*∑k∈Icc m N,pathMarkCost p θ (τ/8) k)=_
  ring

end
end R17
