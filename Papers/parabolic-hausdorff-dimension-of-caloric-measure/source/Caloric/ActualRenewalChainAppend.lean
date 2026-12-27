import Caloric.ActualRenewalChainSupport

/-! Literal finite prefix-to-array bridge and actual append bound.
The complete source chain is a List.IsChain for the actual picked
smallest older index at the TRUE contact of the current finite tail.
No independent resampling or assumed Markov chain on indices. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

/-- Earlier actual contact and selected index arrays of a finite path. -/
def renewalChainM {n:ℕ}(L:List (Fin (n+1)))(j:Fin (L.length-1)):ℕ:=
  (L[j.1]'(by have :=j.isLt;omega)).val

def renewalChainI {n:ℕ}(L:List (Fin (n+1)))(j:Fin (L.length-1)):Fin (n+1):=
  L[j.1+1]'(by have :=j.isLt;omega)

theorem renewal_chain_arrays_iff {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n)(L:List (Fin (n+1))):
    renewalActualChain (B:=B) a κ C x₀ v L↔
      ∀j:Fin (L.length-1),renewalChoosesOlder (fun i=>renewalListScale B a i.val)
        v.1 (v.2.1+(renewalExperimentElapsed B a κ C x₀ (renewalChainM L j) v).toReal)
        (renewalChainM L j) (renewalChainI L j):=by
  unfold renewalActualChain
  rw [List.isChain_iff_getElem]
  constructor
  · intro h j
    exact h j.val (by have :=j.isLt;omega)
  · intro h k hk
    exact h ⟨k,by omega⟩

/-- Every earlier launch index ≥penultimate, every earlier chosen
index ≥last, and the last earlier launch equals penultimate.
This is the exact combinatorial hypothesis of the actual hazard. -/
theorem renewal_chain_arrays_last {n:ℕ}(P:List (Fin (n+1)))(m₀ m₁:Fin (n+1))
    (hD:(P++[m₀,m₁]).Pairwise (fun a b=>b<a)):
    (∀j,m₀.val ≤ renewalChainM (P++[m₀,m₁]) j)∧
    (∀j,m₁ ≤ renewalChainI (P++[m₀,m₁]) j)∧
    (∃j,renewalChainM (P++[m₀,m₁]) j=m₀.val)∧m₁<m₀:=by
  let L:=P++[m₀,m₁]
  have hLen:L.length=P.length+2:=by simp [L]
  have h0:L[P.length]'(by omega)=m₀:=by
    unfold L
    rw [List.getElem_append_right le_rfl]
    simp
  have h1:L[P.length+1]'(by omega)=m₁:=by
    unfold L
    rw [List.getElem_append_right (by omega)]
    simp
  have hp:=List.pairwise_iff_getElem.mp hD
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have hj:j.val ≤ P.length:=by have :=j.isLt;change j.val < L.length-1 at this;omega
    by_cases he:j.val=P.length
    · unfold renewalChainM
      change m₀.val≤(L[j.val]'(by omega)).val
      simp only [he,h0,le_refl]
    · have hs:m₀<L[j.val]'(by omega):=by
        have h:=hp j.val P.length (by change j.val<L.length;omega)
          (by change P.length<L.length;omega) (lt_of_le_of_ne hj he)
        change L[P.length]'(by omega)<L[j.val]'(by omega) at h
        rwa [h0] at h
      exact le_of_lt hs
  · intro j
    have hj:j.val+1 ≤ P.length+1:=by have :=j.isLt;change j.val < L.length-1 at this;omega
    by_cases he:j.val+1=P.length+1
    · unfold renewalChainI
      change m₁ ≤ L[j.val+1]'(by omega)
      simp only [he,h1,le_refl]
    · have hs:=hp (j.val+1) (P.length+1)
        (by change j.val+1<L.length;omega) (by change P.length+1<L.length;omega) (lt_of_le_of_ne hj he)
      change m₁ ≤ L[j.val+1]'(by omega)
      change L[P.length+1]'(by omega)<L[j.val+1]'(by omega) at hs
      rw [h1] at hs
      exact le_of_lt hs
  · let j:Fin (L.length-1):=⟨P.length,by omega⟩
    refine ⟨j,?_⟩
    change (L[P.length]'(by omega)).val=m₀.val
    rw [h0]
  · have h:=hp P.length (P.length+1) (by change P.length<L.length;omega)
      (by change P.length+1<L.length;omega) (by omega)
    change L[P.length+1]'(by omega)<L[P.length]'(by omega) at h
    rw [h0,h1] at h
    exact h

theorem renewal_chain_append_iff {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n)
    (P:List (Fin (n+1)))(m₀ m₁ i:Fin (n+1)):
    renewalActualChain (B:=B) a κ C x₀ v ((P++[m₀,m₁])++[i])↔
      renewalActualChain (B:=B) a κ C x₀ v (P++[m₀,m₁])∧
      renewalActualStep (B:=B) a κ C x₀ v m₁ i:=by
  unfold renewalActualChain
  rw [List.isChain_append]
  have he:(P++[m₀,m₁]).getLast?=some m₁:=by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (List.getLast?_concat (l:=P++[m₀]) (a:=m₁))
  simp [he]

def renewalActualChainWeight {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(f:RenewalIncomingParam n→ℝ≥0∞)
    (L:List (Fin (n+1)))(v:RenewalExperiment n):ℝ≥0∞:=
  {v|renewalActualChain (B:=B) a κ C x₀ v L}.indicator
      (fun v=>f (renewalExperimentParam v)) v

def renewalActualChainMass {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(f:RenewalIncomingParam n→ℝ≥0∞)
    (L:List (Fin (n+1))):ℝ≥0∞:=
  ∫⁻v,renewalActualChainWeight (B:=B) a κ C x₀ f L v∂renewalExperimentLaw n

theorem renewalActualChainWeight_array {n B:ℕ}(a:ℝ≥0)(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(f:RenewalIncomingParam n→ℝ≥0∞)
    (L:List (Fin (n+1))):
    renewalActualChainWeight (B:=B) a κ C x₀ f L=
      renewalExperimentPrefixWeight B a κ C x₀ (renewalChainM L) (renewalChainI L) f:=by
  unfold renewalActualChainWeight renewalExperimentPrefixWeight
  funext v
  simp only [indicator_apply,mem_setOf_eq,renewal_chain_arrays_iff a κ C x₀ v L (B:=B)]

/-- The unused finite-time patch indicator is ONE on the actual
experiment a.e. carrier. All tails finite simultaneously on the
same path. -/
theorem renewalActualChainWeight_finite_ae {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (L:List (Fin (n+1)))(m₀ m₁:Fin (n+1)):
    let S:Fin (L.length-1)→ RenewalExperiment n→ℝ≥0∞:=
      fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (renewalChainM L j)
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m₀.val
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ m₁.val
    {v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight (2*K) a κ C x₀ (renewalChainM L) (renewalChainI L) f)
      =ᵐ[renewalExperimentLaw n] renewalActualChainWeight (B:=2*K) a κ C x₀ f L:=by
  intro S T U
  filter_upwards [renewalExperimentAllFinite_ae hK ha κ hC hCn x₀] with v hv
  have hFin:renewalElapsedFinite S T U v:=by
    change ∀m:Fin (n+1),renewalExperimentElapsed (2*K) a κ C x₀ m.val v≠⊤ at hv
    refine ⟨?_,hv m₀,hv m₁⟩
    intro j
    exact hv (L[j.val]'(by have :=j.isLt;omega))
  rw [indicator_of_mem (show v∈{v|renewalElapsedFinite S T U v} from hFin),renewalActualChainWeight_array]

/-- Actual subsequent selected-chain append estimate. Uses the
verified geometry of a fixed true contact sequence and the exact
past-adapted section hazard, all source-specific. -/
theorem renewal_actual_chain_append_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (P:List (Fin (n+1)))(m₀ m₁ i:Fin (n+1))(hi:i<m₁)(w₀:RenewalPhase)
    (hD:(P++[m₀,m₁]).Pairwise (fun a b=>b<a))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOpenZero:∀w t,¬renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n))→ f (w,t)=0):
    renewalActualChainMass (B:=2*K) a κ C x₀ f ((P++[m₀,m₁])++[i])≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a m₁.val)/
        √(renewalListScale (2*K) a i.val))*
      renewalActualChainMass (B:=2*K) a κ C x₀ f (P++[m₀,m₁]):=by
  let L:=P++[m₀,m₁]
  let M:=renewalChainM L
  let I:=renewalChainI L
  have hA:=renewal_chain_arrays_last P m₀ m₁ hD
  have hNext:=renewal_actual_experiment_next_choice hK ha κ hκ hC hCn x₀ i w₀
    (m₀:=m₀.val) (m₁:=m₁.val) hi (le_of_lt hA.2.2.2) (Nat.le_of_lt_succ m₀.isLt)
    M I hA.1 (fun j=>hi.trans_le (hA.2.1 j)) hA.2.2.1
    f hf hfPast hOpenZero
  let S:Fin (L.length-1)→ RenewalExperiment n→ℝ≥0∞:=
      fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
  let T:=renewalExperimentElapsed (2*K) a κ C x₀ m₀.val
  let U:=renewalExperimentElapsed (2*K) a κ C x₀ m₁.val
  let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
        (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
  let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale (2*K) a j.val
  let E:Set (RenewalExperiment n):=
    {v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) m₁.val i}
  have hG:G=ᵐ[renewalExperimentLaw n] renewalActualChainWeight (B:=2*K) a κ C x₀ f L:=
    renewalActualChainWeight_finite_ae hK ha κ hC hCn x₀ f L m₀ m₁
  have hWeight:E.indicator G=ᵐ[renewalExperimentLaw n] renewalActualChainWeight (B:=2*K) a κ C x₀ f (L++[i]):=by
    filter_upwards [hG] with v hv
    have hEvent:v∈E↔renewalActualStep (B:=2*K) a κ C x₀ v m₁ i:=Iff.rfl
    have hChain:=renewal_chain_append_iff a κ C x₀ v P m₀ m₁ i (B:=2*K)
    by_cases he:v∈E
    · rw [indicator_of_mem he,hv]
      unfold renewalActualChainWeight
      have hEq:(v∈{v|renewalActualChain (B:=2*K) a κ C x₀ v (L++[i])})↔
        v∈{v|renewalActualChain (B:=2*K) a κ C x₀ v L}:=by
          exact hChain.trans (and_iff_left (hEvent.mp he))
      simp only [indicator_apply,hEq]
    · rw [indicator_of_notMem he]
      have hNot:v∉{v|renewalActualChain (B:=2*K) a κ C x₀ v (L++[i])}:=
        fun h=>he (hEvent.mpr (hChain.mp h).2)
      rw [renewalActualChainWeight,indicator_of_notMem hNot]
  change (∫⁻v,E.indicator G v∂renewalExperimentLaw n)≤
    ENNReal.ofReal (65536*√(rVec m₁)/√(rVec i))*∫⁻v,G v∂renewalExperimentLaw n at hNext
  rw [lintegral_congr_ae hWeight,lintegral_congr_ae hG] at hNext
  exact hNext

end Caloric.Actual
