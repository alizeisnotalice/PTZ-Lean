import Caloric.ActualRenewalExperimentEdge
import Caloric.ActualRenewalTailFinite

/-! Actual source conditional delay payment along a reached strictly
decreasing history. All clock realizations, initial time and
conditional-location uniform are fixed first, so the selected path
prefix is exactly a Borel condition of nested actual Wiener first
exit times. Apply the proved selected-past full-frame receiver,
then literal fixed-clock Lemma5 and Tonelli, multiplying by the
actual incoming adapted density. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

theorem renewalChoosesOlder_measurable {n:ℕ}
    (r:Fin n→ℝ)(m:ℕ)(ℓ:Fin n):
    MeasurableSet {v:RenewalFamily n×ℝ|renewalChoosesOlder r v.1 v.2 m ℓ}:=by
  have he:{v:RenewalFamily n×ℝ|renewalChoosesOlder r v.1 v.2 m ℓ}=
    {v|renewalChoosesExternal r v.1 v.2 m ℓ ℓ}:=by
    ext v
    unfold renewalChoosesOlder renewalChoosesExternal
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h2,fun j hj _=>h3 j hj⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h2,fun j hj=>h3 j hj (ne_of_lt (show j<ℓ from hj))⟩
  rw [he]
  exact renewalChoosesExternal_measurable r m ℓ ℓ

theorem renewalExperimentPrefixWeight_measurable {n J B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f):
    Measurable (renewalExperimentPrefixWeight B a κ C x₀ M I f):=by
  unfold renewalExperimentPrefixWeight
  apply (hf.comp (renewalExperimentParam_measurable n)).indicator
  have hEq:{v:RenewalExperiment n|∀j,renewalChoosesOlder (fun i=>renewalListScale B a i.val) v.1
      (v.2.1+(renewalExperimentElapsed B a κ C x₀ (M j) v).toReal) (M j) (I j)}=
    ⋂j:Fin J,{v|renewalChoosesOlder (fun i=>renewalListScale B a i.val) v.1
      (v.2.1+(renewalExperimentElapsed B a κ C x₀ (M j) v).toReal) (M j) (I j)}:=by ext v;simp
  rw [hEq]
  apply MeasurableSet.iInter
  intro j
  let F:RenewalExperiment n→ RenewalFamily (n+1)×ℝ:=fun v=>
    (v.1,v.2.1+(renewalExperimentElapsed B a κ C x₀ (M j) v).toReal)
  have hF:Measurable F:=measurable_fst.prodMk (measurable_snd.fst.add
      (ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha κ hC x₀ (M j))))
  exact hF (renewalChoosesOlder_measurable (fun i=>renewalListScale B a i.val) (M j) (I j))

/-- Exact Fubini in the experiment order: all phases, initial
time, genuine independent position uniform, then entire path. -/
theorem renewal_experiment_Fubini {n:ℕ}(F:RenewalExperiment n→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂renewalExperimentLaw n)=
      ∫⁻w,∫⁻t,∫⁻u,∫⁻p,F (w,t,u,p)∂wienerMeasure 1
        ∂renewalUnitUniform ∂(volume:Measure ℝ) ∂renewalEnvironment (n+1):=by
  rw [renewalExperimentLaw,lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro w
  have hw:Measurable (fun e:RenewalInputExternal=>F (w,e)):=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [renewalInputExternalLaw,lintegral_prod _ hw.aemeasurable]
  apply lintegral_congr
  intro t
  have ht:Measurable (fun e:ℝ×SpatialPath 1=>F (w,t,e)):=
    hw.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ ht.aemeasurable]

/-- Exact conditional earlier-prefix delay estimate for each fixed
actual phase realization/start/time/group sample, on the true
newest-open initial carrier. The source's earlier choice history
is not replaced by a Markov assumption: it is a Borel predicate
of the finite vector of truly earlier first exits. -/
theorem renewal_experiment_delay_fixed_section {n J K:ℕ}(hK:16 ≤ K)
    {a:ℝ≥0}(ha:0<a)(κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    {l m:ℕ}(hlm:l ≤ m)(hm:m ≤ n)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m ≤ M j)(f:RenewalIncomingParam n→ℝ≥0∞)
    (w:RenewalFamily (n+1))(t u:ℝ)
    (ho:renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n)))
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
  have hRun:=renewal_selected_tail_real_hazard hK ha w hC hCn hlm hm z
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

/-- Every reached-prefix input supported on actual newest-open
starts obeys the global weighted duration coefficient, with the
same true path selection and actual fixed-clock bound. -/
theorem renewal_experiment_delay_bound {n J K:ℕ}(hK:16 ≤ K)
    {a:ℝ≥0}(ha:0<a)(κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ)
    {l m:ℕ}(hlm:l ≤ m)(hm:m ≤ n)(M:Fin J→ℕ)(I:Fin J→ Fin (n+1))
    (hM:∀j,m ≤ M j)(f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)
    (hOpenZero:∀w t,¬renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n))→ f (w,t)=0)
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
  by_cases ho:renewalActualOpenAt (t/renewalListScale (2*K) a n) (w (Fin.last n))
  · exact renewal_experiment_delay_fixed_section hK ha κ hC hCn x₀ hlm hm M I hM f w t u ho hH
  · have hZero:∀p:SpatialPath 1,G (w,t,u,p)=0:=by
      intro p
      simp [G,renewalExperimentPrefixWeight,renewalExperimentParam,hOpenZero w t ho]
    simp_rw [hZero,zero_mul,lintegral_zero,mul_zero]
    exact le_rfl

end Caloric.Actual
