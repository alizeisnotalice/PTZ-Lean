import Caloric.ActualSelectionTailChain

/-! Complete finite new-tail first payment, then the actual selected older
chain. The first coefficient is the deterministic entire-list 65536,
not the special independent newest-only 3/27. All physical run times
are on the same Wiener path. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000

/-- The true complete tail's defect from any deterministic point in C. -/
theorem selectionTail_actual_delay {n K : ℕ} (hK : 16 ≤ K) {a : ℝ≥0} (ha : 0 < a)
    (w : RenewalFamily (n+1)) {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty)
    (s : Fin (n+1)) {z : SpaceTime 1} (hz : z.1 ∈ C) {H : ℝ} (hH : 0 < H) :
    actualExpectedDefect .forward (renewalTailDomain (2*K) a w C s.val) H z ≤
      65536 * √(renewalListScale (2*K) a s.val) / H := by
  have hB : 0 < 2*K := by omega
  have h := renewalList_actual_delay (N:=n+1-s.val) hK
    (renewalTailA_pos hB ha s.val) (renewalTailFamily s.val w) hC hCn hz hH
  exact h.trans_eq (by rw [renewalTailA, Real.coe_toNNReal _ (renewalListScale_pos hB ha s.val).le])

/-- Actual product experiment: fixed realized clocks, true sampled old
entrance position, and fresh Wiener future. Uniform Lemma5 is applied
on the WHOLE new tail rather than just its newest boundary. -/
theorem selection_experiment_first_hazard_bound {n K : ℕ} (hK : 16 ≤ K)
    {a : ℝ≥0} (ha : 0 < a) (κ : Kernel (RenewalIncomingParam n) ℝ) [IsMarkovKernel κ]
    {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty)
    {x₀ : ℝ} (hx₀ : renewalScalarPoint x₀ ∈ C) (s : Fin (n+1))
    (f : RenewalIncomingParam n → ℝ≥0∞) (hf : Measurable f) {H : ℝ} (hH : 0 < H) :
    let U := renewalExperimentElapsed (2*K) a κ C x₀ s.val
    let F : RenewalExperiment n → ℝ≥0∞ := fun v => f (renewalExperimentParam v)
    (∫⁻ v, F v * renewalHazardWeight ((U v).toReal / H^2) ∂renewalExperimentLaw n) ≤
      ENNReal.ofReal (65536 * √(renewalListScale (2*K) a s.val) / H) *
      ∫⁻ v, F v ∂renewalExperimentLaw n := by
  intro U F
  have hB : 0 < 2*K := by omega
  let L := ENNReal.ofReal (65536 * √(renewalListScale (2*K) a s.val) / H)
  let D : RenewalExperiment n → ℝ≥0∞ := fun v => ENNReal.ofReal (laplaceDefect H (U v))
  have hF : Measurable F := hf.comp (renewalExperimentParam_measurable n)
  have hU : Measurable U := renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ s.val
  have hD : Measurable D := ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable H).comp hU)
  have hPoint : ∀v, renewalHazardWeight ((U v).toReal/H^2) ≤ D v := by
    intro v
    by_cases ht : U v = ⊤
    · simp [D,ht,renewalHazardWeight,laplaceDefect]
    · exact le_of_eq (renewalHazardWeight_eq_finite_defect hH _ ht)
  refine (lintegral_mono (fun v => mul_le_mul_right (hPoint v) (F v))).trans ?_
  change (∫⁻v, F v * D v ∂renewalExperimentLaw n) ≤ L * ∫⁻v,F v∂renewalExperimentLaw n
  rw [←lintegral_const_mul L hF, renewal_experiment_Fubini (fun v=>F v*D v) (hF.mul hD),
    renewal_experiment_Fubini (fun v=>L*F v) (measurable_const.mul hF)]
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro u
  let z : SpaceTime 1 := (renewalIncomingPoint κ C x₀ (w,t,u,(0:SpatialPath 1)),timeMake t)
  let Ω := renewalTailDomain (2*K) a w C s.val
  let W := f (w,t)
  have hz : z.1 ∈ C := renewalIncomingPoint_mem κ hx₀ _
  have hΩ : IsOpen Ω := renewalTailDomain_open (2*K) a w hC.isClosed s.val
  have hDr : ∀p : SpatialPath 1, D (w,t,u,p) =
      ENNReal.ofReal (laplaceDefect H (exitTime .forward Ω z p)) := by
    intro p
    rfl
  have hDrM : Measurable (fun p : SpatialPath 1 => D (w,t,u,p)) :=
    hD.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hRun : (∫⁻p, D (w,t,u,p) ∂wienerMeasure 1) ≤ L := by
    simp_rw [hDr]
    rw [←ofReal_integral_eq_lintegral_ofReal (actualDefect_integrable (c:=.forward) hΩ H z)
      (ae_of_all _ (fun p=>laplaceDefect_nonneg H (exitTime .forward Ω z p)))]
    exact ENNReal.ofReal_le_ofReal (selectionTail_actual_delay hK ha w hC hCn s hz hH)
  change (∫⁻p, W * D (w,t,u,p) ∂wienerMeasure 1) ≤ ∫⁻p : SpatialPath 1,L * W∂wienerMeasure 1
  rw [lintegral_const_mul W hDrM,lintegral_const,measure_univ,mul_one]
  exact (mul_le_mul_right hRun W).trans_eq (mul_comm _ _)


theorem selection_actual_experiment_first_choice {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s i:Fin (n+1))(hi:i.val<s.val)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hClosed:∀w t,renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
:
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ s.val
    let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale (2*K) a j.val
    let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
    let G:RenewalExperiment n→ℝ≥0∞:={v|U v≠⊤}.indicator F
    (∫⁻v,{v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) s.val i}.indicator G v
      ∂renewalExperimentLaw n)≤
      ENNReal.ofReal (65536*√(rVec s)/√(rVec i))*∫⁻v,F v∂renewalExperimentLaw n:=by
  intro U rVec F G
  let r:=rVec i
  let H:=√r
  have hr:0<r:=renewalListScale_pos (by omega) ha i.val
  have hH:0<H:=Real.sqrt_pos.2 hr
  have hHSq:H^2=r:=Real.sq_sqrt hr.le
  let A:Set (RenewalExperiment n):=
    {v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) s.val i}
  let E:Set (RenewalExperiment n):=
    {v|¬renewalActualOpenAt (v.2.1/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}
  have hPoint:∀v,A.indicator G v ≤ E.indicator G v:=by
    intro v
    by_cases hA:v∈A
    · by_cases hO:renewalActualOpenAt (v.2.1/r) (v.1 i)
      · have hF:F v=0:=hClosed v.1 v.2.1 hO
        have hG:G v=0:=by
          unfold G
          by_cases h:U v≠⊤
          · rw [indicator_of_mem h,hF]
          · exact indicator_of_notMem h _
        rw [indicator_of_mem hA,hG]
        exact bot_le
      · have hE:v∈E:=⟨hO,hA.2.1⟩
        rw [indicator_of_mem hA,indicator_of_mem hE]
    · rw [indicator_of_notMem hA]
      exact bot_le
  have hHaz:=selection_experiment_first_newly_open (by omega : 0 < 2*K) ha κ hκ hC.isClosed x₀ s i hi w₀ f hf hfPast
  have hRun:=selection_experiment_first_hazard_bound hK ha κ hC hCn hx₀ s f hf hH
  rw [hHSq] at hRun
  have hGle:∀v,G v ≤ F v:=fun v=>indicator_le_self _ _ _
  exact (lintegral_mono hPoint).trans (hHaz.trans
    ((lintegral_mono (fun v=>mul_le_mul_left (hGle v) _)).trans hRun))

theorem selection_actual_chain_single_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s i:Fin (n+1))(hi:i.val<s.val)(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0)
    (hFin:∀ᵐv∂renewalExperimentLaw n,renewalExperimentElapsed (2*K) a κ C x₀ s.val v≠⊤):
    renewalActualChainMass (B:=2*K) a κ C x₀ f [s,i]≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a s.val)/√(renewalListScale (2*K) a i.val))*
        ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  let U:=renewalExperimentElapsed (2*K) a κ C x₀ s.val
  let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale (2*K) a j.val
  let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
  let G:RenewalExperiment n→ℝ≥0∞:={v|U v≠⊤}.indicator F
  let E:Set (RenewalExperiment n):={v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) s.val i}
  have h:=selection_actual_experiment_first_choice hK ha κ hκ hC hCn hx₀ s i hi w₀
    f hf hfPast (fun w t=>hOlder w t i hi)
  have hEq:E.indicator G=ᵐ[renewalExperimentLaw n]
    renewalActualChainWeight (B:=2*K) a κ C x₀ f [s,i]:=by
    filter_upwards [hFin] with v hv
    have hMem:v∈E↔v∈{v|renewalActualChain (B:=2*K) a κ C x₀ v [s,i]}:=by
      simp [E,renewalActualChain,renewalActualStep,rVec,U,List.isChain_cons_cons]
    unfold renewalActualChainWeight
    by_cases he:v∈E
    · rw [indicator_of_mem he,indicator_of_mem (hMem.mp he)]
      exact indicator_of_mem (show v∈{v|U v≠⊤} from hv) _
    · rw [indicator_of_notMem he,indicator_of_notMem (fun h=>he (hMem.mpr h))]
  change (∫⁻v,E.indicator G v∂renewalExperimentLaw n)≤_ at h
  rw [lintegral_congr_ae hEq] at h
  exact h

theorem selectionActualChainMass_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (s:Fin (n+1))(w₀:RenewalPhase)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOlder:∀w t i,i.val<s.val→ renewalActualOpenAt (t/renewalListScale (2*K) a i.val) (w i)→ f (w,t)=0):
    ∀P:List (Fin (n+1)),∀i:Fin (n+1),
    (s::(P++[i])).Pairwise (fun a b=>b<a)→
    renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(P++[i]))≤
      ENNReal.ofReal ((65536:ℝ)^(P.length+1)*√(renewalListScale (2*K) a s.val)/
        √(renewalListScale (2*K) a i.val))*
      ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n:=by
  have hB:0<2*K:=by omega
  let fOpen:=selectionOpenInput (B:=2*K) a s f
  have hfOpen:Measurable fOpen:=selectionOpenInput_measurable a s f hf
  have hfOpenPast:=selectionOpenInput_adapted hB ha s f hfPast
  have hOpenZero:∀w t,¬selectionTailOpen (2*K) a s.val w t→ fOpen (w,t)=0:=
    selectionOpenInput_zero a s f
  have hOpenEq:∀P i,renewalActualChainMass (B:=2*K) a κ C x₀ f (s::(P++[i]))=
    renewalActualChainMass (B:=2*K) a κ C x₀ fOpen (s::(P++[i])):=
    selectionChainMass_open_eq hB ha κ hC.isClosed hx₀ s f hOlder
  have hFin:∀ᵐv∂renewalExperimentLaw n,renewalExperimentElapsed (2*K) a κ C x₀ s.val v≠⊤:=by
    filter_upwards [renewalExperimentAllFinite_ae hK ha κ hC hCn x₀] with v hv
    exact hv (s)
  intro P
  induction P using List.reverseRecOn with
  | nil=>
    intro i hD
    have hi:i.val<s.val:=(List.pairwise_cons.mp hD).1 i (by simp)
    have h:=selection_actual_chain_single_bound hK ha κ hκ hC hCn hx₀ s i hi w₀
      f hf hfPast hOlder hFin
    simpa using h
  | append_singleton P m ih=>
    intro i hD
    let W:=s::P
    have hW:W≠[]:=by simp [W]
    let m₀:=W.getLast hW
    let Q:=W.dropLast
    have hSplit:Q++[m₀]=W:=List.dropLast_append_getLast hW
    have hPrefix:Q++[m₀,m]=s::(P++[m]):=by
      change Q++[m₀,m]=W++[m]
      rw [←hSplit,List.append_assoc];rfl
    have hAll:(Q++[m₀,m])++[i]=s::((P++[m])++[i]):=by
      rw [hPrefix,List.cons_append]
    have hOld:(s::(P++[m])).Pairwise (fun a b=>b<a):=by
      apply (List.pairwise_append.mp (show (W++[m]++[i]).Pairwise (fun a b=>b<a) from by simpa [W,List.cons_append,List.append_assoc] using hD)).1
    have hi:i<m:=by
      have hD':((Q++[m₀,m])++[i]).Pairwise (fun a b=>b<a):=hAll.symm▸hD
      exact (List.pairwise_append.mp hD').2.2 m (by simp) i (by simp)
    have hD':(Q++[m₀,m]).Pairwise (fun a b=>b<a):=hPrefix.symm▸hOld
    have hm₀s : m₀.val ≤ s.val := by
      have hMem : m₀ ∈ W := List.getLast_mem hW
      rcases List.mem_cons.mp hMem with hEq | hMem
      · simpa [hEq]
      · exact le_of_lt ((List.pairwise_cons.mp hOld).1 m₀ (List.mem_append_left _ hMem))
    have hOpenM : ∀w t, ¬selectionTailOpen (2*K) a m₀.val w t → fOpen (w,t)=0 :=
      fun w t h => hOpenZero w t (fun ho => h (selectionTailOpen_mono a hm₀s w t ho))
    have hAppend:=selection_actual_chain_append_bound hK ha κ hκ hC hCn x₀
      Q m₀ m i hi w₀ hD' fOpen hfOpen hfOpenPast hOpenM
    rw [hAll,hPrefix,←hOpenEq (P++[m]) i,←hOpenEq P m] at hAppend
    have hOldBound:=ih m hOld
    refine hAppend.trans ?_
    calc
      _ ≤ ENNReal.ofReal (65536*√(renewalListScale (2*K) a m.val)/
          √(renewalListScale (2*K) a i.val))*
        (ENNReal.ofReal ((65536:ℝ)^(P.length+1)*√(renewalListScale (2*K) a s.val)/
          √(renewalListScale (2*K) a m.val))*
          ∫⁻v,f (renewalExperimentParam v)∂renewalExperimentLaw n) :=
        mul_le_mul_right hOldBound _
      _ = _ := by
        rw [←mul_assoc, ←ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp only [List.length_append,List.length_singleton]
        rw [pow_succ]
        field_simp [ne_of_gt (Real.sqrt_pos.2 (renewalListScale_pos hB ha m.val)),
          ne_of_gt (Real.sqrt_pos.2 (renewalListScale_pos hB ha i.val))] <;> ring

end Caloric.Actual
