import Caloric.ActualRenewalVisitBound

/-! Source-only selection generalization: complete new tail from arbitrary
launch s, with every older clock tested from genuine common-past law.
No numerical or kernel acceptance claimed for this new file. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

/-- At least one clock of the COMPLETE tail m,...,n is open at t. -/
def selectionTailOpen {n : ℕ} (B : ℕ) (a : ℝ≥0) (m : ℕ)
    (w : RenewalFamily (n+1)) (t : ℝ) : Prop :=
  ∃ k : Fin (n+1), m ≤ k.val ∧
    renewalActualOpenAt (t / renewalListScale B a k.val) (w k)

theorem selectionTailOpen_mono {n B : ℕ} (a : ℝ≥0) {m k : ℕ} (hm : m ≤ k)
    (w : RenewalFamily (n+1)) (t : ℝ) :
    selectionTailOpen B a k w t → selectionTailOpen B a m w t := by
  rintro ⟨i,hi,hO⟩
  exact ⟨i,hm.trans hi,hO⟩

theorem selectionTailOpen_domain {n B : ℕ} (hB : 0 < B) {a : ℝ≥0} (ha : 0 < a)
    (m : ℕ) (w : RenewalFamily (n+1)) (C : Set (Spatial 1)) (z : SpaceTime 1)
    (ho : selectionTailOpen B a m w (timeValue z.2)) :
    z ∈ renewalTailDomain B a w C m := by
  by_contra h
  obtain ⟨i,hi,hO⟩:=ho
  exact ((renewalTailDomain_notMem_iff hB ha w C m z).mp h).2 i hi hO

theorem selection_selected_tail_real_hazard {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {l m:ℕ}(hlm:l≤m)(hm:m≤n)
    (z:SpaceTime 1)(ho:selectionTailOpen (2*K) a m w (timeValue z.2))
    {A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|renewalTailRunTime (2*K) a C m (w,z,p)≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {H:ℝ}(hH:0<H):
    let P:=wienerMeasure 1
    let R:=P.restrict (A∩{p|renewalTailRunTime (2*K) a C m (w,z,p)≠⊤})
    (∫⁻p,renewalHazardWeight
      (((renewalTailRunTime (2*K) a C l (w,z,p)).toReal-
        (renewalTailRunTime (2*K) a C m (w,z,p)).toReal)/H^2)∂R)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*R univ:=by
  have hB:0<2*K:=by omega
  have hPos:=renewalTailA_pos hB ha l
  let D:=renewalTailDomain (2*K) a w C m
  let a':=renewalTailA (2*K) a l
  let w':=renewalTailFamily l w
  let N:=n+1-l
  have hSub:D⊆renewalListDomain (2*K) a' w' C N:=renewalTailDomain_nested hB ha w C hlm
  have hIn:∀y∉D,y.1∈C:=renewalTailDomain_outside_C hB ha w C m
  have hz:z∈D:=selectionTailOpen_domain hB ha m w C z ho
  have h:=renewal_selected_list_real_hazard hK (N:=N) (a:=a') hPos w' hC hCn
    (renewalTailDomain_open (2*K) a w hC.isClosed m)
    (renewalTail_complement_nonempty hK ha w hC hCn m z)
    hSub hIn hz hA hPast hH
  have he:(a':ℝ)=renewalListScale (2*K) a l:=
    Real.coe_toNNReal _ (renewalListScale_pos hB ha l).le
  rw [he] at h
  exact h

theorem selection_experiment_delay_fixed_section {n J K:ℕ}(hK:16 ≤ K)
    {a:ℝ≥0}(ha:0<a)(κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    {l m:ℕ}(hlm:l ≤ m)(hm:m ≤ n)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m ≤ M j)(f:RenewalIncomingParam n→ℝ≥0∞)
    (w:RenewalFamily (n+1))(t u:ℝ)
    (ho:selectionTailOpen (2*K) a m w t)
    {H:ℝ}(hH:0<H):
    let S:Fin J→ RenewalExperiment n→ℝ≥0∞:=fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ l
    let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
    (∫⁻p,G (w,t,u,p)*renewalHazardWeight (((U (w,t,u,p)).toReal-(T (w,t,u,p)).toReal)/H^2)
      ∂wienerMeasure 1)≤ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*
        ∫⁻p,G (w,t,u,p)∂wienerMeasure 1:=by
  intro S T U G
  have hB:0<2*K:=by omega
  let P:=wienerMeasure 1
  let x:=renewalScalarPoint (renewalKernelGroupQuantile κ (renewalScalarCarrier C) x₀ ((w,t),u))
  let z:SpaceTime 1:=(x,timeMake t)
  let Ω (j:Fin J):=renewalTailDomain (2*K) a w C (M j)
  let D:=renewalTailDomain (2*K) a w C m
  let Q:Set (Fin J→ℝ≥0∞):={q|∀j,renewalChoosesOlder (fun i=>renewalListScale (2*K) a i.val) w
      (t+(q j).toReal) (M j) (I j)}
  let A:=renewalWienerPrefix Ω z Q
  have hQ:MeasurableSet Q:=by
    have he:Q=⋂j:Fin J,{q|renewalChoosesOlder (fun i=>renewalListScale (2*K) a i.val) w
      (t+(q j).toReal) (M j) (I j)}:=by ext q;simp [Q]
    rw [he]
    apply MeasurableSet.iInter
    intro j
    let F:(Fin J→ℝ≥0∞)→ RenewalFamily (n+1)×ℝ:=fun q=>(w,t+(q j).toReal)
    have hF:Measurable F:=measurable_const.prodMk
      (measurable_const.add (ENNReal.measurable_toReal.comp (measurable_pi_apply j)))
    exact hF (renewalChoosesOlder_measurable (fun i=>renewalListScale (2*K) a i.val) (M j) (I j))
  have hΩ:∀j,IsOpen (Ω j):=fun j=>renewalTailDomain_open (2*K) a w hC.isClosed (M j)
  have hD:IsOpen D:=renewalTailDomain_open (2*K) a w hC.isClosed m
  have hDc:Dᶜ.Nonempty:=renewalTail_complement_nonempty hK ha w hC hCn m z
  have hΩc:∀j,(Ω j)ᶜ.Nonempty:=fun j=>renewalTail_complement_nonempty hK ha w hC hCn (M j) z
  have hA:MeasurableSet A:=renewalWienerPrefix_measurable Ω hΩ z hQ
  have hSub:∀j,Ω j⊆D:=fun j=>renewalTailDomain_nested hB ha w C (hM j)
  have hPast:=renewalWienerPrefix_stopped hD hDc Ω hΩ hΩc hSub z hQ
  have hRun:=selection_selected_tail_real_hazard hK ha w hC hCn hlm hm z
    (by simpa [z,timeValue_make] using ho) hA hPast hH
  have hFin:∀ᵐp∂P,renewalElapsedFinite S T U (w,t,u,p):=by
    have hS:∀j,∀ᵐp∂P,S j (w,t,u,p)≠⊤:=fun j=>renewalTail_finite hK ha w hC hCn (M j) z
    have hT:∀ᵐp∂P,T (w,t,u,p)≠⊤:=renewalTail_finite hK ha w hC hCn m z
    have hU:∀ᵐp∂P,U (w,t,u,p)≠⊤:=renewalTail_finite hK ha w hC hCn l z
    filter_upwards [ae_all_iff.mpr hS,hT,hU] with p hs ht hu
    exact ⟨hs,ht,hu⟩
  let d:SpatialPath 1→ℝ≥0∞:=fun p=>renewalHazardWeight
    (((U (w,t,u,p)).toReal-(T (w,t,u,p)).toReal)/H^2)
  let V:SpatialPath 1→RenewalExperiment n:=fun p=>(w,t,u,p)
  have hV:Measurable V:=measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hUM:Measurable (U∘V):=
    (renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ l).comp hV
  have hTM:Measurable (T∘V):=
    (renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ m).comp hV
  have hd:Measurable d:=by
    change Measurable (renewalHazardWeight ∘
      (fun p=>(((U∘V) p).toReal-((T∘V) p).toReal)/H^2))
    exact renewalHazardWeight_measurable.comp
      (((ENNReal.measurable_toReal.comp hUM).sub
        (ENNReal.measurable_toReal.comp hTM)).div_const _)
  let W:=f (w,t)
  let A':Set (SpatialPath 1):=A∩{p|renewalTailRunTime (2*K) a C m (w,z,p)≠⊤}
  have hA':MeasurableSet A':=hA.inter (finiteExitSet_measurable hD z)
  have hAA:A'=ᵐ[P] A:=by
    filter_upwards [hFin] with p hp
    exact ⟨fun h=>h.1,fun h=>⟨h,hp.2.1⟩⟩
  have hRestr:P.restrict A'=P.restrict A:=Measure.restrict_congr_set hAA
  have hRun':(∫⁻p,d p∂P.restrict A)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*P A:=by
    change (∫⁻p,d p∂P.restrict A')≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*(P.restrict A') univ at hRun
    rw [hRestr,Measure.restrict_apply_univ] at hRun
    exact hRun
  have hG:(fun p=>G (w,t,u,p))=ᵐ[P] A.indicator (fun _=>W):=by
    filter_upwards [hFin] with p hp
    change G (w,t,u,p)=A.indicator (fun _=>W) p
    unfold G
    rw [indicator_of_mem hp]
    rfl
  have hMul:(fun p=>G (w,t,u,p)*d p)=ᵐ[P] A.indicator (fun p=>W*d p):=by
    filter_upwards [hG] with p hp
    rw [hp]
    by_cases h:p∈A
    · rw [indicator_of_mem h,indicator_of_mem h]
    · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul]
  change (∫⁻p,G (w,t,u,p)*d p∂P)≤_
  rw [lintegral_congr_ae hMul,lintegral_congr_ae hG,
    lintegral_indicator hA,lintegral_indicator_const hA,lintegral_const_mul W hd]
  exact (mul_le_mul_right hRun' W).trans_eq (by ac_rfl)

theorem selection_experiment_delay_bound {n J K:ℕ}(hK:16 ≤ K)
    {a:ℝ≥0}(ha:0<a)(κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    {l m:ℕ}(hlm:l ≤ m)(hm:m ≤ n)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m ≤ M j)(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hOpenZero:∀w t,¬selectionTailOpen (2*K) a m w t→ f (w,t)=0)
    {H:ℝ}(hH:0<H):
    let S:Fin J→ RenewalExperiment n→ℝ≥0∞:=fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ l
    let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
    (∫⁻v,G v*renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)∂renewalExperimentLaw n)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*∫⁻v,G v∂renewalExperimentLaw n:=by
  intro S T U G
  have hB:0<2*K:=by omega
  have hSM:∀j,Measurable (S j):=fun j=>renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ (M j)
  have hTM:Measurable T:=renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ m
  have hUM:Measurable U:=renewalExperimentElapsed_measurable hB ha κ hC.isClosed x₀ l
  have hGM:Measurable G:=(renewalExperimentPrefixWeight_measurable hB ha κ hC.isClosed x₀ M I f hf).indicator
    (renewalElapsedFinite_measurable S hSM T U hTM hUM)
  let d:RenewalExperiment n→ℝ≥0∞:=fun v=>renewalHazardWeight (((U v).toReal-(T v).toReal)/H^2)
  have hd:Measurable d:=renewalHazardWeight_measurable.comp
    (((ENNReal.measurable_toReal.comp hUM).sub (ENNReal.measurable_toReal.comp hTM)).div_const _)
  let L:=ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)
  change (∫⁻v,G v*d v∂renewalExperimentLaw n)≤L*∫⁻v,G v∂renewalExperimentLaw n
  rw [←lintegral_const_mul L hGM,renewal_experiment_Fubini (fun v=>G v*d v) (hGM.mul hd),
    renewal_experiment_Fubini (fun v=>L*G v) (measurable_const.mul hGM)]
  apply lintegral_mono
  intro w
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro u
  have hF:Measurable (fun p:SpatialPath 1=>G (w,t,u,p)):=
    hGM.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  change (∫⁻p,G (w,t,u,p)*d (w,t,u,p)∂wienerMeasure 1)≤
    ∫⁻p,L*G (w,t,u,p)∂wienerMeasure 1
  rw [lintegral_const_mul L hF]
  by_cases ho:selectionTailOpen (2*K) a m w t
  · exact selection_experiment_delay_fixed_section hK ha κ hC hCn x₀ hlm hm M I hM f w t u ho hH
  · have hZero:∀p:SpatialPath 1,G (w,t,u,p)=0:=by
      intro p
      simp [G,renewalExperimentPrefixWeight,renewalExperimentParam,hOpenZero w t ho]
    simp_rw [hZero,zero_mul,lintegral_zero,mul_zero]
    exact le_rfl

theorem selection_actual_experiment_next_choice {n J K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (i:Fin (n+1))(w₀:RenewalPhase){m₀ m₁:ℕ}
    (hi:i.val<m₁)(hm:m₁ ≤ m₀)(hmn:m₀ ≤ n)
    (M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m₀ ≤ M j)(hI:∀j,i.val<(I j).val)
    (hLaunch:∃j,M j=m₀)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOpenZero:∀w t,¬selectionTailOpen (2*K) a m₀ w t→ f (w,t)=0):
    let S:Fin J→ RenewalExperiment n→ℝ≥0∞:=fun j=>renewalExperimentElapsed (2*K) a κ C x₀ (M j)
    let T:=renewalExperimentElapsed (2*K) a κ C x₀ m₀
    let U:=renewalExperimentElapsed (2*K) a κ C x₀ m₁
    let G:RenewalExperiment n→ℝ≥0∞:={v|renewalElapsedFinite S T U v}.indicator
      (renewalExperimentPrefixWeight (2*K) a κ C x₀ M I f)
    let rVec:Fin (n+1)→ℝ:=fun j=>renewalListScale (2*K) a j.val
    (∫⁻v,{v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) m₁ i}.indicator G v
      ∂renewalExperimentLaw n)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a m₁)/√(rVec i))*
        ∫⁻v,G v∂renewalExperimentLaw n:=by
  classical
  intro S T U G rVec
  have hB:0<2*K:=by omega
  let r:=rVec i
  let H:=√r
  have hr:0<r:=renewalListScale_pos hB ha i.val
  have hH:0<H:=Real.sqrt_pos.2 hr
  have hrSq:H^2=r:=Real.sq_sqrt hr.le
  let A:Set (RenewalExperiment n):=
    {v|renewalChoosesOlder rVec v.1 (v.2.1+(U v).toReal) m₁ i}
  let E:Set (RenewalExperiment n):=
    {v|¬renewalActualOpenAt ((v.2.1+(T v).toReal)/r) (v.1 i)∧
      renewalActualOpenAt ((v.2.1+(U v).toReal)/r) (v.1 i)}
  have hPoint:∀v,A.indicator G v ≤ E.indicator G v:=by
    intro v
    by_cases hA:v∈A
    · by_cases hE:v∈E
      · rw [indicator_of_mem hA,indicator_of_mem hE]
      · have hG:G v=0:=by
          by_cases hFin:renewalElapsedFinite S T U v
          · unfold G
            rw [indicator_of_mem hFin]
            unfold renewalExperimentPrefixWeight
            let P:Prop:=∀j,renewalChoosesOlder rVec v.1 (v.2.1+(S j v).toReal) (M j) (I j)
            have hNot:¬P:=by
              intro hp
              obtain ⟨j,hj⟩:=hLaunch
              have hc:(P→ False):=by
                intro hv
                have hClosed:¬renewalActualOpenAt ((v.2.1+(S j v).toReal)/r) (v.1 i):=
                  (hv j).2.2 i (hI j)
                have hJ:S j v=T v:=by simp [S,T,hj]
                rw [hJ] at hClosed
                exact hE ⟨hClosed,hA.2.1⟩
              exact hc hp
            exact indicator_of_notMem hNot _
          · unfold G
            exact indicator_of_notMem hFin _
        rw [indicator_of_mem hA,hG]
        exact bot_le
    · rw [indicator_of_notMem hA]
      exact bot_le
  have hHaz:=renewal_actual_experiment_edge_hazard hB ha κ hκ hC.isClosed x₀
    i w₀ hi hm M I hM hI f hf hfPast
  have hDelay:=selection_experiment_delay_bound hK ha κ hC hCn x₀ hm hmn M I hM f hf hOpenZero hH
  rw [hrSq] at hDelay
  exact (lintegral_mono hPoint).trans (hHaz.trans hDelay)

theorem selection_actual_chain_append_bound {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) κ)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    (P:List (Fin (n+1)))(m₀ m₁ i:Fin (n+1))(hi:i<m₁)(w₀:RenewalPhase)
    (hD:(P++[m₀,m₁]).Pairwise (fun a b=>b<a))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hfPast:renewalInputDensityAdapted (fun j=>renewalListScale (2*K) a j.val)
      (fun j=>renewalListScale_pos (by omega) ha j.val) f)
    (hOpenZero:∀w t,¬selectionTailOpen (2*K) a m₀.val w t→ f (w,t)=0):
    renewalActualChainMass (B:=2*K) a κ C x₀ f ((P++[m₀,m₁])++[i])≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a m₁.val)/
        √(renewalListScale (2*K) a i.val))*
      renewalActualChainMass (B:=2*K) a κ C x₀ f (P++[m₀,m₁]):=by
  let L:=P++[m₀,m₁]
  let M:=renewalChainM L
  let I:=renewalChainI L
  have hA:=renewal_chain_arrays_last P m₀ m₁ hD
  have hNext:=selection_actual_experiment_next_choice hK ha κ hκ hC hCn x₀ i w₀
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
