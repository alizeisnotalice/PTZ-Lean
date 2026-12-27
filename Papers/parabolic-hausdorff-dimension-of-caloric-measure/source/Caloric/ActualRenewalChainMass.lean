import Caloric.ActualRenewalChainAppend
import Mathlib.Data.List.Induction

/-! Exact full finite prescribed physical chain mass estimate in
source Lemma9. The FIRST edge is averaged with genuine independent
newest clock, and every subsequent edge uses the open-start
restriction without changing actual prefix weights (path starts
zero, older clocks closed initially). Thus the physical ratios
telescope and each intermediate chosen index pays exactly the
single numerical prefactor 65536, not an additional number-of-
levels loss. Source-only until actual kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

theorem renewalChainMass_open_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (P:List (Fin (n+1)))(i:Fin (n+1)):
    renewalActualChainMass (B:=B) a κ C x₀ f (Fin.last n::(P++[i]))=
      renewalActualChainMass (B:=B) a κ C x₀ (renewalNewestOpenInput (B:=B) a f)
        (Fin.last n::(P++[i])):=by
  unfold renewalActualChainMass renewalActualChainWeight
  apply lintegral_congr_ae
  cases P with
  | nil=>exact renewalCorrection_prefix_weight_open hB ha κ hC hx₀ f hOlder i []
  | cons m Q=>exact renewalCorrection_prefix_weight_open hB ha κ hC hx₀ f hOlder m (Q++[i])

theorem renewalListScale_antitone {B:ℕ}(hB:1 ≤ B)(a:ℝ≥0){i j:ℕ}(hij:i ≤ j):
    renewalListScale B a j ≤ renewalListScale B a i:=by
  have hB':(1:ℝ)≤(B:ℝ):=by exact_mod_cast hB
  unfold renewalListScale anchorRad
  apply mul_le_mul_of_nonneg_left _ a.coe_nonneg
  exact pow_le_pow_of_le_one (by positivity) ((inv_le_one₀ (lt_of_lt_of_le (by norm_num:0<(1:ℝ)) hB')).mpr hB') hij

theorem renewalListSqrtRatio_le_one {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a){i j:ℕ}(hij:i ≤ j):
    √(renewalListScale B a j)/√(renewalListScale B a i)≤1:=by
  apply (div_le_one (Real.sqrt_pos.2 (renewalListScale_pos hB ha i))).mpr
  exact Real.sqrt_le_sqrt (renewalListScale_antitone (by omega) a hij)

theorem renewal_actual_chain_single_bound {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (i:Fin (n+1))(hi:i.val<n)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (hFin:∀ᵐv∂renewalExperimentLaw n,renewalExperimentElapsed B a κ C x₀ n v≠⊤):
    renewalActualChainMass (B:=B) a κ C x₀ f [Fin.last n,i]≤
      (ENNReal.ofReal (3*√(renewalListScale B a n)/√(renewalListScale B a i.val))/27)*
        ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  let U:=renewalExperimentElapsed B a κ C x₀ n
  let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale B a j.val
  let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
  let G:RenewalExperiment n→ℝ≥0∞:={v|U v≠⊤}.indicator F
  let E:Set (RenewalExperiment n):={v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) n i}
  have h:=renewal_actual_experiment_first_choice hB ha κ hκ hκInd hC hx₀ i hi w₀
    f hf hfPast hfInd (fun w t=>hOlder w t i hi) (renewalListSqrtRatio_le_one hB ha hi.le)
  have hEq:E.indicator G=ᵐ[renewalExperimentLaw n]
    renewalActualChainWeight (B:=B) a κ C x₀ f [Fin.last n,i]:=by
    filter_upwards [hFin] with v hv
    have hMem:v∈E↔v∈{v|renewalActualChain (B:=B) a κ C x₀ v [Fin.last n,i]}:=by
      simp [E,renewalActualChain,renewalActualStep,rVec,U,List.isChain_cons_cons]
    unfold renewalActualChainWeight
    by_cases he:v∈E
    · rw [indicator_of_mem he,indicator_of_mem (hMem.mp he)]
      exact indicator_of_mem (show v∈{v|U v≠⊤} from hv) _
    · rw [indicator_of_notMem he,indicator_of_notMem (fun h=>he (hMem.mpr h))]
  change (∫⁻v,E.indicator G v∂renewalExperimentLaw n)≤_ at h
  rw [lintegral_congr_ae hEq] at h
  exact h

/-- Exact telescoping of physical scale ratio and next coefficient,
with no change in the original special 3/27 first factor. -/
theorem renewal_chain_scalar_telescope {R s t:ℝ}(hR:0<R)(hs:0<s)(ht:0<t)(q:ℕ):
    ENNReal.ofReal (65536*s/t)*
      (ENNReal.ofReal (3*(65536:ℝ)^q*R/s)/27)=
    ENNReal.ofReal (3*(65536:ℝ)^(q+1)*R/t)/27:=by
  have hA:0≤65536*s/t:=by positivity
  have hEq:(65536*s/t)*(3*(65536:ℝ)^q*R/s)=
      3*(65536:ℝ)^(q+1)*R/t:=by
    rw [pow_succ]
    field_simp [hs.ne',ht.ne'] <;> ring
  calc
    _=(ENNReal.ofReal (65536*s/t)*ENNReal.ofReal (3*(65536:ℝ)^q*R/s))/27:=by
      simp only [div_eq_mul_inv,mul_assoc]
    _=_:=by rw [←ENNReal.ofReal_mul hA,hEq]

/-- Complete individual finite chain mass, indexed by the
intermediate list P and actual older endpoint i. Nothing here
assumes independence of the later release corrections. -/
theorem renewalActualChainMass_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    (hκInd:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hfInd:renewalNewestIndependent f)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0):
    ∀P:List (Fin (n+1)),∀i:Fin (n+1),
    (Fin.last n::(P++[i])).Pairwise (fun a b=>b<a)→
    renewalActualChainMass (B:=2*K) a κ C x₀ f (Fin.last n::(P++[i]))≤
      (ENNReal.ofReal (3*(65536:ℝ)^P.length*√(renewalListScale (2*K) a n)/
        √(renewalListScale (2*K) a i.val))/27)*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  let fOpen:=renewalNewestOpenInput (B:=2*K) a f
  have hfOpen:Measurable fOpen:=renewalNewestOpenInput_measurable a f hf
  have hfOpenPast:=renewalNewestOpenInput_adapted hB ha f hfPast
  have hOpenZero:∀w t,¬renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n))→ fOpen (w,t)=0:=
    renewalNewestOpenInput_zero_if_closed a f
  have hOpenEq:∀P i,renewalActualChainMass (B:=2*K) a κ C x₀ f (Fin.last n::(P++[i]))=
    renewalActualChainMass (B:=2*K) a κ C x₀ fOpen (Fin.last n::(P++[i])):=
    renewalChainMass_open_eq hB ha κ hC.isClosed hx₀ f hOlder
  have hFin:∀ᵐv∂renewalExperimentLaw n,renewalExperimentElapsed (2*K) a κ C x₀ n v≠⊤:=by
    filter_upwards [renewalExperimentAllFinite_ae hK ha κ hC hCn x₀] with v hv
    exact hv (Fin.last n)
  intro P
  induction P using List.reverseRecOn with
  | nil=>
    intro i hD
    have hi:i.val<n:=(List.pairwise_cons.mp hD).1 i (by simp)
    have h:=renewal_actual_chain_single_bound hB ha κ hκ hκInd hC.isClosed hx₀ i hi w₀
      f hf hfPast hfInd hOlder hFin
    simpa using h
  | append_singleton P m ih=>
    intro i hD
    let W:=Fin.last n::P
    have hW:W≠[]:=by simp [W]
    let m₀:=W.getLast hW
    let Q:=W.dropLast
    have hSplit:Q++[m₀]=W:=List.dropLast_append_getLast hW
    have hPrefix:Q++[m₀,m]=Fin.last n::(P++[m]):=by
      change Q++[m₀,m]=W++[m]
      rw [←hSplit,List.append_assoc];rfl
    have hAll:(Q++[m₀,m])++[i]=Fin.last n::((P++[m])++[i]):=by
      rw [hPrefix,List.cons_append]
    have hOld:(Fin.last n::(P++[m])).Pairwise (fun a b=>b<a):=by
      apply (List.pairwise_append.mp (show (W++[m]++[i]).Pairwise (fun a b=>b<a) from by simpa [W,List.cons_append,List.append_assoc] using hD)).1
    have hi:i<m:=by
      have hD':((Q++[m₀,m])++[i]).Pairwise (fun a b=>b<a):=hAll.symm▸hD
      exact (List.pairwise_append.mp hD').2.2 m (by simp) i (by simp)
    have hD':(Q++[m₀,m]).Pairwise (fun a b=>b<a):=hPrefix.symm▸hOld
    have hAppend:=renewal_actual_chain_append_bound hK ha κ hκ hC hCn x₀
      Q m₀ m i hi w₀ hD' fOpen hfOpen hfOpenPast hOpenZero
    rw [hAll,hPrefix,←hOpenEq (P++[m]) i,←hOpenEq P m] at hAppend
    have hOldBound:=ih m hOld
    refine hAppend.trans ?_
    calc
      _ ≤ ENNReal.ofReal (65536*√(renewalListScale (2*K) a m.val)/
          √(renewalListScale (2*K) a i.val))*
        ((ENNReal.ofReal (3*(65536:ℝ)^P.length*√(renewalListScale (2*K) a n)/
          √(renewalListScale (2*K) a m.val))/27)*
          ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n):=
        mul_le_mul_right hOldBound _
      _=_:=by
        rw [←mul_assoc,renewal_chain_scalar_telescope
          (Real.sqrt_pos.2 (renewalListScale_pos hB ha n))
          (Real.sqrt_pos.2 (renewalListScale_pos hB ha m.val))
          (Real.sqrt_pos.2 (renewalListScale_pos hB ha i.val))]
        simp

end Caloric.Actual
