import Caloric.ActualSelectionTrace

/-! Weighted exact finite selection defect. All terms are true original
nested-list timings or their actual stopped-input expectations. The
geometric coefficient is 256/(1-65537 sqrt(rho)), not a presumed
contraction. Source-only pending independent Lean verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1500000

/-- Measurability of actual prefix charge, including genuinely arbitrary
real incoming time and actual Wiener path. -/
theorem selectionActualPrefixCharge_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀ H:ℝ)(s i:Fin (n+1))(J:Finset (Fin (n+1))):
    Measurable (fun v:RenewalExperiment n=>selectionPrefixCharge
      (renewalActualStep (B:=B) a κ C x₀ v)
      (fun m=>(renewalExperimentElapsed B a κ C x₀ m.val v).toReal) H s i J) := by
  let L:=s::(renewalVisitList J++[i])
  let m:=selectionLast s (renewalVisitList J)
  have hL:=renewalActualChain_measurable hB ha κ hC x₀ L
  have hU:=ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha κ hC x₀ i.val)
  have hT:=ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha κ hC x₀ m.val)
  have he:(fun v:RenewalExperiment n=>selectionPrefixCharge
      (renewalActualStep (B:=B) a κ C x₀ v)
      (fun m=>(renewalExperimentElapsed B a κ C x₀ m.val v).toReal) H s i J)=
      ({v|renewalActualChain (B:=B) a κ C x₀ v L}.indicator
      (fun v=>renewalHazardWeight (((renewalExperimentElapsed B a κ C x₀ i.val v).toReal-
        (renewalExperimentElapsed B a κ C x₀ m.val v).toReal)/H^2))) :=by
    funext v
    simp [selectionPrefixCharge,Set.indicator_apply,renewalActualChain,L,m]
  rw [he]
  exact (renewalHazardWeight_measurable.comp ((hU.sub hT).div_const _)).indicator hL

/-- Each exact reached intermediate-subset prefix contributes the
particular correction-run defect with the source 256√(lambda_i/H)
coefficient times its true mass. Active-tail restriction leaves every
nonempty prefix unchanged even on atypical realized initial phases. -/
theorem selectionActualPrefixCharge_bound {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s i:Fin (n+1))(hi:i<s)(J:Finset (Fin (n+1)))(hJ:J∈selectionVisitSubsets s i)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hOlder:∀w t k,k.val<s.val → renewalActualOpenAt (t/renewalListScale (2*K) a k.val) (w k)→f (w,t)=0)
    {H:ℝ}(hH:0<H):
    (∫⁻v,f (renewalExperimentParam v)*selectionPrefixCharge
      (renewalActualStep (B:=2*K) a κ C x₀ v)
      (fun m=>(renewalExperimentElapsed (2*K) a κ C x₀ m.val v).toReal) H s i J
      ∂renewalExperimentLaw n)≤
      ENNReal.ofReal (256*√(√(renewalListScale (2*K) a i.val)/H))*
      renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i])):=by
  have hB:0<2*K:=by omega
  let Q:=renewalVisitList J
  let W:=s::Q
  have hW:W≠[]:=by simp [W]
  let m:=selectionLast s Q
  let P:=W.dropLast
  have hm:m=W.getLast hW:=by simp [m,selectionLast,W,List.getLast?_eq_some_getLast hW]
  have hL:P++[m,i]=s::(Q++[i]):=by
    rw [show P++[m,i]=(P++[m])++[i] by simp [List.append_assoc], hm]
    change (W.dropLast++[W.getLast hW])++[i]=_
    rw [List.dropLast_append_getLast hW]
    rfl
  have hDesc:=selection_visit_descending s i hi J hJ
  have hD:(P++[m,i]).Pairwise (fun a b=>b<a):=hL.symm▸hDesc
  have hmMem:m∈s::Q:=selectionLast_mem _ _
  have hmS:m.val≤s.val:=by
    rcases List.mem_cons.mp hmMem with he|hmQ
    · exact le_of_eq (congrArg Fin.val he)
    · exact le_of_lt ((List.pairwise_cons.mp hDesc).1 m (List.mem_append_left _ hmQ))
  let fOpen:=selectionOpenInput (B:=2*K) a s f
  have hfOpen:=selectionOpenInput_measurable (B:=2*K) a s f hf
  have hOpenZero:∀w t,¬selectionTailOpen (2*K) a m.val w t→fOpen (w,t)=0:=
    fun w t h=>selectionOpenInput_zero a s f w t
      (fun hs=>h (selectionTailOpen_mono a hmS w t hs))
  have hPay:=selection_prefix_run_payment_open hK ha κ hC hCn x₀ P m i hD fOpen hfOpen hOpenZero hH
  let d (v:RenewalExperiment n):ℝ≥0∞:=renewalHazardWeight
    (((renewalExperimentElapsed (2*K) a κ C x₀ i.val v).toReal-
      (renewalExperimentElapsed (2*K) a κ C x₀ m.val v).toReal)/H^2)
  have hWeight:renewalActualChainWeight (B:=2*K) a κ C x₀ f (s::(Q++[i]))
    =ᵐ[renewalExperimentLaw n]
      renewalActualChainWeight (B:=2*K) a κ C x₀ fOpen (P++[m,i]):=by
    rw [hL]
    unfold renewalActualChainWeight
    cases hQ:Q with
    | nil=>simpa [hQ,renewalActualChainWeight,fOpen] using
        selectionCorrection_prefix_weight_open hB ha κ hC.isClosed hx₀ s f hOlder i []
    | cons k Q'=>simpa [hQ,renewalActualChainWeight,fOpen] using
        selectionCorrection_prefix_weight_open hB ha κ hC.isClosed hx₀ s f hOlder k (Q'++[i])
  have hMul:(fun v=>f (renewalExperimentParam v)*selectionPrefixCharge
      (renewalActualStep (B:=2*K) a κ C x₀ v)
      (fun m=>(renewalExperimentElapsed (2*K) a κ C x₀ m.val v).toReal) H s i J)
      =ᵐ[renewalExperimentLaw n]
      (fun v=>renewalActualChainWeight (B:=2*K) a κ C x₀ fOpen (P++[m,i]) v*d v):=by
    filter_upwards [hWeight] with v hv
    rw [←hv]
    by_cases hc:List.IsChain (renewalActualStep (B:=2*K) a κ C x₀ v) (s::(renewalVisitList J++[i]))
    · simp only [selectionPrefixCharge,renewalActualChainWeight,Set.indicator_apply,Set.mem_setOf_eq]
      simp [Q,m,d,renewalActualChain,hc]
    · simp only [selectionPrefixCharge,renewalActualChainWeight,Set.indicator_apply,Set.mem_setOf_eq]
      simp [Q,m,d,renewalActualChain,hc]
  rw [lintegral_congr_ae hMul]
  dsimp only at hPay
  rw [hL] at hPay
  rw [←selectionChainMass_open_eq hB ha κ hC.isClosed hx₀ s f hOlder Q i] at hPay
  rw [hL]
  exact hPay

/-- Exact algebra of physical radius ratio: square root of the spatial
radius makes the chain's rho factor become sqrt(rho) in the series. -/
theorem selection_geometric_term {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (s i:Fin (n+1))(hi:i≤s){H:ℝ}(hH:0<H):
    let ρ:=√((B:ℝ)⁻¹)
    (256*√(√(renewalListScale B a i.val)/H))*(65537*ρ)^(s.val-i.val)=
      (256*√(√(renewalListScale B a s.val)/H))*(65537*√ρ)^(s.val-i.val):=by
  intro ρ
  let Li:=√(renewalListScale B a i.val)
  let Ls:=√(renewalListScale B a s.val)
  let d:=s.val-i.val
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hLi:0<Li:=Real.sqrt_pos.2 (renewalListScale_pos hB ha i.val)
  have hRatio:Ls/Li=ρ^d:=renewalVisit_PhysicalRatio hB ha hi
  have hL:Ls=Li*ρ^d:=by rw [div_eq_iff hLi.ne'] at hRatio;simpa [mul_comm] using hRatio
  have hPow:∀k:ℕ,√(ρ^k)=(√ρ)^k:=by
    intro k
    induction k with
    | zero=>simp
    | succ k hk=>rw [pow_succ, Real.sqrt_mul (pow_nonneg hρ k),hk,pow_succ]
  have hS:√(Ls/H)=√(Li/H)*(√ρ)^d:=by
    rw [hL,show Li*ρ^d/H=(Li/H)*ρ^d by ring,
      Real.sqrt_mul (by positivity),hPow]
  change 256*√(Li/H)*(65537*ρ)^d=256*√(Ls/H)*(65537*√ρ)^d
  rw [hS,mul_pow,mul_pow]
  have hsq:(√ρ)^d*(√ρ)^d=ρ^d:=by rw [←mul_pow,Real.mul_self_sqrt hρ]
  rw [show 256*(√(Li/H)*(√ρ)^d)*(65537^d*(√ρ)^d)=
      256*√(Li/H)*65537^d*((√ρ)^d*(√ρ)^d) by ring,hsq]
  ring

/-- Finite reverse-order sum plus the initial run is bounded by the
complete real geometric series; no dependence on the finite new-tail
length or on the number of old corrections. -/
theorem selection_finite_geometric_sum {n:ℕ}(s:Fin (n+1)){r:ℝ}(hr:0≤r)(hr1:r<1):
    1+(∑i∈Finset.Iio s,r^(s.val-i.val))≤1/(1-r):=by
  let F:=Finset.Iio s
  let d:Fin (n+1)→ℕ:=fun i=>s.val-i.val
  have hInj: ∀ i∈F,∀ j∈F,d i=d j→i=j:=by
    intro i hi j hj he
    have hi':i.val<s.val:=show i<s from Finset.mem_Iio.mp hi
    have hj':j.val<s.val:=show j<s from Finset.mem_Iio.mp hj
    apply Fin.ext
    dsimp [d] at he
    omega
  have hImage:(F.image d)⊆Finset.Icc 1 s.val:=by
    intro k hk
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
    have hi':i.val<s.val:=show i<s from Finset.mem_Iio.mp hi
    exact Finset.mem_Icc.mpr (by dsimp [d];omega)
  have hSum: (∑i∈F,r^(d i)) = ∑ k∈F.image d,r^k:=by
    rw [Finset.sum_image]
    exact hInj
  change 1+(∑i∈F,r^(d i))≤_
  rw [hSum]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _=>pow_nonneg hr _)) 1 |>.trans ?_
  have hSet:insert 0 (Finset.Icc 1 s.val)=Finset.range (s.val+1):=by
    ext k;simp only [Finset.mem_insert,Finset.mem_Icc,Finset.mem_range];omega
  have hn:0∉Finset.Icc 1 s.val:=by simp
  have he:1+(∑k∈Finset.Icc 1 s.val,r^k)=∑k∈Finset.range (s.val+1),r^k:=by
    rw [←hSet,Finset.sum_insert hn,pow_zero]
  rw [he]
  have hs:=summable_geometric_of_lt_one hr hr1
  exact (hs.sum_le_tsum _ (fun k _=>pow_nonneg hr k)).trans_eq
    (by simpa [one_div] using tsum_geometric_of_lt_one hr hr1)

/-- Actual weighted full finite list delay: initial complete tail s,...,n
and subsequent true selected older index corrections. This is the exact
finite-list eq:delay estimate before putting in the source old law. -/
theorem selection_actual_finite_delay {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(w₀:RenewalPhase)(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOlder:∀w t (i:Fin (n+1)),i.val<s.val → renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→f (w,t)=0)
    {H:ℝ}(hH:0<H)(hGeo:65537*√(√(((2*K:ℕ):ℝ)⁻¹))<1):
    let F : RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ 0
    (∫⁻v,F v*renewalHazardWeight ((U v).toReal/H^2)∂renewalExperimentLaw n)≤
      ENNReal.ofReal (256*√(√(renewalListScale (2*K) a s.val)/H)/
        (1-65537*√(√(((2*K:ℕ):ℝ)⁻¹)))) * ∫⁻v,F v∂renewalExperimentLaw n:=by
  intro F U
  have hB:0<2*K:=by omega
  let ρ:=√(((2*K:ℕ):ℝ)⁻¹)
  let r:=65537*√ρ
  let c:=256*√(√(renewalListScale (2*K) a s.val)/H)
  let W:=∫⁻v,F v∂renewalExperimentLaw n
  let A (v:RenewalExperiment n):ℝ≥0∞:=renewalHazardWeight
    ((renewalExperimentElapsed (2*K) a κ C x₀ s.val v).toReal/H^2)
  let Q (i:Fin (n+1))(J:Finset (Fin (n+1)))(v:RenewalExperiment n):ℝ≥0∞:=
    selectionPrefixCharge (renewalActualStep (B:=2*K) a κ C x₀ v)
      (fun m=>(renewalExperimentElapsed (2*K) a κ C x₀ m.val v).toReal) H s i J
  let P:=renewalExperimentLaw n
  have hFm:Measurable F:=hf.comp (renewalExperimentParam_measurable n)
  have hAm:Measurable A:=renewalHazardWeight_measurable.comp
    ((ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ s.val)).div_const _)
  have hQm:∀i J,Measurable (Q i J):=fun i J=>
    selectionActualPrefixCharge_measurable hB ha κ hC.isClosed x₀ H s i J
  have hPoint:∀ᵐv∂P,F v*renewalHazardWeight ((U v).toReal/H^2)≤
      F v*A v+∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,F v*Q i J v:=by
    filter_upwards [renewalExperimentAllFinite_ae hK ha κ hC hCn x₀] with v hv
    have h:=selection_actual_pointwise_charge hB ha κ hC.isClosed x₀ s v hv hH
    have h':=mul_le_mul_right h (F v)
    simpa [A,Q,U,mul_add,Finset.mul_sum] using h'
  have hFirst:=selection_first_run_payment hK ha κ hC hCn hx₀ s f hf hH
  have hRow (i:Fin (n+1))(hi:i∈Finset.Iio s):
      (∑J∈selectionVisitSubsets s i,∫⁻v,F v*Q i J v∂P)≤
        ENNReal.ofReal (c*r^(s.val-i.val))*W:=by
    have hi':i<s:=Finset.mem_Iio.mp hi
    let b:=256*√(√(renewalListScale (2*K) a i.val)/H)
    calc
      _ ≤ ∑J∈selectionVisitSubsets s i,ENNReal.ofReal b *
          renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i])):=by
        apply Finset.sum_le_sum
        intro J hJ
        exact selectionActualPrefixCharge_bound hK ha κ hC hCn hx₀ s i hi' J hJ f hf hOlder hH
      _ = ENNReal.ofReal b * (∑J∈selectionVisitSubsets s i,
          renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(renewalVisitList J++[i]))) := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal b * (ENNReal.ofReal ((65537*ρ)^(s.val-i.val))*W) :=
        mul_le_mul_right (selectionPrefixMassSum_bound hK ha κ hκ hC hCn hx₀ s w₀ f hf hfPast hOlder i hi') _
      _ = _ := by
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
        congr 2
        exact selection_geometric_term hB ha s i hi'.le hH
  have hBound:(∫⁻v,F v*renewalHazardWeight ((U v).toReal/H^2)∂P)≤
      ENNReal.ofReal c*W+∑i∈Finset.Iio s,ENNReal.ofReal (c*r^(s.val-i.val))*W:=by
    refine (lintegral_mono_ae hPoint).trans ?_
    rw [show (∫⁻a,F a*A a+∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,F a*Q i J a∂P)=
      (∫⁻a,F a*A a∂P)+(∫⁻a,∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,F a*Q i J a∂P) by
        exact lintegral_add_left (hFm.mul hAm) _]
    have hInt: (∫⁻v,∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,F v*Q i J v∂P)=
        ∑i∈Finset.Iio s,∑J∈selectionVisitSubsets s i,∫⁻v,F v*Q i J v∂P:=by
      rw [lintegral_finsetSum' (Finset.Iio s)
        (f:=fun i v=>∑J∈selectionVisitSubsets s i,F v*Q i J v)
        (fun i _=>(Finset.measurable_sum _ (fun J _=>hFm.mul (hQm i J))).aemeasurable)]
      apply Finset.sum_congr rfl
      intro i hi
      exact lintegral_finsetSum' (selectionVisitSubsets s i)
        (f:=fun J v=>F v*Q i J v) (fun J _=>(hFm.mul (hQm i J)).aemeasurable)
    rw [hInt]
    exact add_le_add hFirst (Finset.sum_le_sum hRow)
  refine hBound.trans ?_
  rw [←Finset.sum_mul,←add_mul,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),
    ←ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg (fun _ _=>by positivity)),←Finset.mul_sum]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [show c+c*(∑i∈Finset.Iio s,r^(s.val-i.val))=c*(1+∑i∈Finset.Iio s,r^(s.val-i.val)) by ring]
  exact (mul_le_mul_of_nonneg_left (selection_finite_geometric_sum s (by positivity) hGeo) (by positivity)).trans_eq (by ring)

end Caloric.Actual
