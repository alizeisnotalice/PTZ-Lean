import Caloric.ActualSelectionInfiniteClock
import Caloric.ActualSelectionOriginalDelay
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Source selection delay: finite tail law on the SAME original path
and exact clock-prefix distribution, then the physical first-exit
monotone limit. The actual anchor ensures finiteness; bounded
convergence transports the finite defect estimate to the true
infinite physical contact. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1500000

theorem renewalTailPrefix_domain_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:IndependentRenewalClocks)(C:Set (Spatial 1)):
    renewalTailDomain B a (renewalFinitePrefix (n+1) w) C 0=
      renewalListDomain B a w C (n+1):=by
  ext z
  have he:z∉renewalTailDomain B a (renewalFinitePrefix (n+1) w) C 0↔
      z∉renewalListDomain B a w C (n+1):=by
    rw [renewalTailDomain_notMem_iff hB ha,renewalListDomain_notMem_iff hB ha]
    constructor
    · rintro ⟨hC,hW⟩
      exact ⟨hC,fun i hi=>hW ⟨i,hi⟩ (Nat.zero_le i)⟩
    · rintro ⟨hC,hW⟩
      exact ⟨hC,fun i _=>hW i i.isLt⟩
  simpa only [not_not] using not_congr he

lemma renewalForgetPrefix_eq {n:ℕ}(s:Fin (n+1))(w:IndependentRenewalClocks):
    selectionForgetTail s (renewalFinitePrefix (n+1) w)=renewalFinitePrefix s.val w:=rfl

def renewalInfiniteRunTime (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(v:RenewalListSample):ℝ≥0∞:=
  exitTime .forward (renewalInfiniteDomain B a v.1 C) v.2.1 v.2.2

theorem renewalInfiniteRunTime_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C):Measurable (renewalInfiniteRunTime B a C):=by
  have he:renewalInfiniteRunTime B a C=fun v=>⨆n,renewalListRunTime B a C n v:=by
    funext v;exact renewalInfiniteExit_eq hC .forward v.2.1 v.2.2
  rw [he]
  exact Measurable.iSup (fun n=>renewalListRunTime_joint_measurable hB ha hC n)

def selectionFullLaw (η:Measure (SpaceTime 1)):Measure RenewalListSample:=
  independentRenewalClockMeasure.prod (η.prod (wienerMeasure 1))

instance selectionFullLaw_probability (η:Measure (SpaceTime 1))[IsProbabilityMeasure η]:
    IsProbabilityMeasure (selectionFullLaw η):=by unfold selectionFullLaw;infer_instance

lemma renewalInfiniteRunTime_finite_joint {K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]:
    ∀ᵐv∂selectionFullLaw η,renewalInfiniteRunTime (2*K) a C v≠⊤:=by
  have hM:MeasurableSet {v:RenewalListSample|renewalInfiniteRunTime (2*K) a C v≠⊤}:=
    (measurableSet_eq_fun (renewalInfiniteRunTime_measurable (by omega) ha hC.isClosed) measurable_const).compl
  unfold selectionFullLaw
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  apply ae_of_all
  intro w
  have hW:MeasurableSet {v:SpaceTime 1×SpatialPath 1|renewalInfiniteRunTime (2*K) a C (w,v)≠⊤}:=
    (measurable_const.prodMk measurable_id) hM
  apply (Measure.ae_prod_iff_ae_ae hW).mpr
  exact ae_of_all _ (fun z=>renewalInfiniteExit_finite_ae hK ha hC hCn w .forward z)

def selectionFiniteDefect (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j N:ℕ)(H:ℝ)(v:RenewalListSample):ℝ≥0∞:=
  renewalHazardWeight (((renewalListRunTime B a C N v).toReal-(renewalListRunTime B a C j v).toReal)/H^2)

def selectionInfiniteDefect (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j:ℕ)(H:ℝ)(v:RenewalListSample):ℝ≥0∞:=
  renewalHazardWeight (((renewalInfiniteRunTime B a C v).toReal-(renewalListRunTime B a C j v).toReal)/H^2)

lemma selectionFiniteDefect_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(j N:ℕ)(H:ℝ):
    Measurable (selectionFiniteDefect B a C j N H):=by
  unfold selectionFiniteDefect
  exact renewalHazardWeight_measurable.comp
    (((ENNReal.measurable_toReal.comp (renewalListRunTime_joint_measurable hB ha hC N)).sub
      (ENNReal.measurable_toReal.comp (renewalListRunTime_joint_measurable hB ha hC j))).div_const _)

lemma selectionInfiniteDefect_measurable {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(j:ℕ)(H:ℝ):
    Measurable (selectionInfiniteDefect B a C j H):=by
  unfold selectionInfiniteDefect
  exact renewalHazardWeight_measurable.comp
    (((ENNReal.measurable_toReal.comp (renewalInfiniteRunTime_measurable hB ha hC)).sub
      (ENNReal.measurable_toReal.comp (renewalListRunTime_joint_measurable hB ha hC j))).div_const _)

lemma selectionFiniteDefect_le_one (B:ℕ)(a:ℝ≥0)(C:Set (Spatial 1))(j N:ℕ)(H:ℝ)(v:RenewalListSample):
    selectionFiniteDefect B a C j N H v≤1:=by
  unfold selectionFiniteDefect renewalHazardWeight
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(((renewalListRunTime B a C N v).toReal-
    (renewalListRunTime B a C j v).toReal)/H^2))])

lemma selectionFiniteDefect_tendsto {B:ℕ}{a:ℝ≥0}{C:Set (Spatial 1)}
    (hC:IsClosed C)(j:ℕ)(H:ℝ)(v:RenewalListSample)
    (hFin:renewalInfiniteRunTime B a C v≠⊤):
    Tendsto (fun n:ℕ=>selectionFiniteDefect B a C j (n+j+1) H v) atTop
      (𝓝 (selectionInfiniteDefect B a C j H v)):=by
  let τ(n:ℕ):ℝ≥0∞:=renewalListRunTime B a C n v
  have ht:Monotone τ:=fun n k hnk=>actual_exitTime_domain_mono
    (renewalListDomain_open _ _ _ hC n) (renewalListDomain_open _ _ _ hC k)
    (renewalListDomain_mono hnk) _ _
  have hEq:renewalInfiniteRunTime B a C v=⨆n,τ n:=renewalInfiniteExit_eq hC .forward _ _
  have hT:Tendsto τ atTop (𝓝 (renewalInfiniteRunTime B a C v)):=by rw [hEq];exact tendsto_atTop_iSup ht
  have hT':Tendsto (fun n:ℕ=>τ (n+j+1)) atTop (𝓝 (renewalInfiniteRunTime B a C v)):=by
    simpa only [Function.comp_def,Nat.add_assoc] using hT.comp (tendsto_add_atTop_nat (j+1))
  have hR:Continuous renewalHazardWeight:=by
    unfold renewalHazardWeight
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  unfold selectionFiniteDefect selectionInfiniteDefect
  exact hR.continuousAt.tendsto.comp (((ENNReal.tendsto_toReal hFin).comp hT').sub_const _ |>.div_const _)

theorem actual_selection_finite_defect_full {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)
    (j n:ℕ)(hn:j<n+1)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (literalSourceStageKernel M (by omega:19≤M) η (j+1) g).fst≪(volume:Measure ℝ))
    {H:ℝ}(hH:0<H):
    (∫⁻v,selectionFiniteDefect (2*sourceListK M) 1 (renewalPhysicalCantor (contractRho M))
      (j+1) (n+1) H v∂selectionFullLaw η)≤
      ENNReal.ofReal (512*√((contractRho M)^(j+1)/H)):=by
  by_cases he:n=j
  · subst n
    simp [selectionFiniteDefect,renewalHazardWeight_zero]
  have hs:j+1<n+1:=by omega
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  have hB:0<B:=by have:=sourceListK_ge16 (show 19≤M by omega);omega
  have hρ:0<contractRho M:=(sourceListRho_bounds (show 19≤M by omega)).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds (show 19≤M by omega)).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  let s:Fin (n+1):=⟨j+1,hs⟩
  let F(v:RenewalFamily (n+1)×(SpaceTime 1×SpatialPath 1)):ℝ≥0∞:=
    renewalHazardWeight (((renewalTailRunTime B 1 C 0 v).toReal-
      (renewalTailRunTime B 1 C 0 (selectionForgetTail s v.1,v.2)).toReal)/H^2)
  have hF:Measurable F:=by
    unfold F
    exact renewalHazardWeight_measurable.comp
      (((ENNReal.measurable_toReal.comp (renewalTailRunTime_measurable hB (by norm_num) hC 0)).sub
        (ENNReal.measurable_toReal.comp ((renewalTailRunTime_measurable hB (by norm_num) hC 0).comp
          (((selectionForgetTail_measurable s).comp measurable_fst).prodMk measurable_snd)))).div_const _)
  let Q(v:RenewalListSample):RenewalFamily (n+1)×(SpaceTime 1×SpatialPath 1):=(renewalFinitePrefix (n+1) v.1,v.2)
  have hQ:Measurable Q:=((renewalFinitePrefix_measurable (n+1)).comp measurable_fst).prodMk measurable_snd
  have hLaw:Measure.map Q (selectionFullLaw η)=
      (renewalEnvironment (n+1)).prod (η.prod (wienerMeasure 1)):=by
    change Measure.map (Prod.map (renewalFinitePrefix (n+1)) (id:SpaceTime 1×SpatialPath 1→_))
      (independentRenewalClockMeasure.prod (η.prod (wienerMeasure 1)))=_
    rw [←Measure.map_prod_map_of_aemeasurable _ _ (renewalFinitePrefix_measurable (n+1)).aemeasurable measurable_id.aemeasurable,
      renewalFinitePrefix_law,Measure.map_id]
  have hEq:∀v:RenewalListSample,selectionFiniteDefect B 1 C (j+1) (n+1) H v=F (Q v):=by
    intro v
    unfold selectionFiniteDefect F Q renewalTailRunTime renewalListRunTime
    rw [renewalTailPrefix_domain_eq hB (by norm_num),renewalForgetPrefix_eq,renewalTailPrefix_domain_eq hB (by norm_num)]
  change (∫⁻v,selectionFiniteDefect B 1 C (j+1) (n+1) H v∂selectionFullLaw η)≤_
  rw [lintegral_congr hEq,←lintegral_map hF hQ,hLaw,lintegral_prod _ hF.aemeasurable]
  have hInner:∀w:RenewalFamily (n+1),(∫⁻v,F (w,v)∂η.prod (wienerMeasure 1))=
      ∫⁻z,∫⁻p,F (w,z,p)∂wienerMeasure 1∂η:=by
    intro w
    have hFw:Measurable (fun v:SpaceTime 1×SpatialPath 1=>F (w,v)):=hF.comp (measurable_const.prodMk measurable_id)
    exact lintegral_prod _ hFw.aemeasurable
  simp_rw [hInner]
  exact selection_original_rows_finite_delay hs hRow η w₀ hAC hH

theorem actual_selection_infinite_defect {M:ℕ}(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)(j:ℕ)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (literalSourceStageKernel M (by omega:19≤M) η (j+1) g).fst≪(volume:Measure ℝ))
    {H:ℝ}(hH:0<H):
    (∫⁻v,selectionInfiniteDefect (2*sourceListK M) 1 (renewalPhysicalCantor (contractRho M))
      (j+1) H v∂selectionFullLaw η)≤
      ENNReal.ofReal (512*√((contractRho M)^(j+1)/H)):=by
  let B:=2*sourceListK M
  let C:=renewalPhysicalCantor (contractRho M)
  have hM:19≤M:=by omega
  have hK:=sourceListK_ge16 hM
  have hB:0<B:=by omega
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hCn:C.Nonempty:=renewalPhysicalCantor_nonempty _
  let F(n:ℕ):RenewalListSample→ℝ≥0∞:=selectionFiniteDefect B 1 C (j+1) (n+(j+1)+1) H
  let G:=selectionInfiniteDefect B 1 C (j+1) H
  have hF:∀n,Measurable (F n):=fun n=>selectionFiniteDefect_measurable hB (by norm_num) hC.isClosed _ _ _
  have hLim:∀ᵐv∂selectionFullLaw η,Tendsto (fun n=>F n v) atTop (𝓝 (G v)):=by
    filter_upwards [renewalInfiniteRunTime_finite_joint hK (a:=(1:ℝ≥0)) (by norm_num) hC hCn η] with v hv
    exact selectionFiniteDefect_tendsto hC.isClosed (j+1) H v hv
  have hT:=tendsto_lintegral_of_dominated_convergence (μ:=selectionFullLaw η) (fun _=>1) hF
    (fun n=>ae_of_all _ (fun v=>selectionFiniteDefect_le_one B 1 C _ _ H v))
    (by simp) hLim
  apply le_of_tendsto hT
  exact Eventually.of_forall (fun n=>actual_selection_finite_defect_full hRow η w₀ j (n+j+1) (by omega) hAC hH)

end Caloric.Actual
