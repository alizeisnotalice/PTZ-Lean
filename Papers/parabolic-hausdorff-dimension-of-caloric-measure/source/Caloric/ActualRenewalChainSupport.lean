import Caloric.ActualRenewalFiniteChains
import Caloric.ActualRenewalStaticFrame

/-! Actual source input support and genuine finite-contact carrier
for the complete finite-chain estimate. The original first contact
cannot start a correction on newest-closed input: on actual Wiener
p(0)=0, newest-only hit is immediate, while every older clock was
closed. The input can therefore be restricted to newest-open for
subsequent edge estimates without changing ANY actual reached
nonempty chain weight. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

def renewalExperimentAllFinite {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ):Set (RenewalExperiment n):=
  {v|∀m:Fin (n+1),renewalExperimentElapsed B a κ C x₀ m.val v≠⊤}

theorem renewalExperimentAllFinite_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ):
    MeasurableSet (renewalExperimentAllFinite (B:=B) a κ C x₀):=by
  have he:renewalExperimentAllFinite (B:=B) a κ C x₀=
    ⋂m:Fin (n+1),{v|renewalExperimentElapsed B a κ C x₀ m.val v≠⊤}:=by
      ext v;simp [renewalExperimentAllFinite]
  rw [he]
  exact MeasurableSet.iInter (fun m=>(measurableSet_eq_fun
    (renewalExperimentElapsed_measurable hB ha κ hC x₀ m.val) measurable_const).compl)

/-- Every real finite-list first hit in the same experiment is
finite almost surely, not a separate path for each contact. -/
theorem renewalExperimentAllFinite_ae {n K:ℕ}(hK:16 ≤ K){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)(x₀:ℝ):
    ∀ᵐv∂renewalExperimentLaw n,v∈renewalExperimentAllFinite (B:=2*K) a κ C x₀:=by
  have hB:0<2*K:=by omega
  let A:=renewalExperimentAllFinite (B:=2*K) a κ C x₀
  let F:RenewalExperiment n→ℝ≥0∞:=Aᶜ.indicator (fun _=>1)
  have hA:=renewalExperimentAllFinite_measurable hB ha κ hC.isClosed x₀
  have hF:Measurable F:=measurable_const.indicator hA.compl
  have h0:(∫⁻v,F v∂renewalExperimentLaw n)=0:=by
    rw [renewal_experiment_Fubini _ hF]
    have he:∀w t u,(∫⁻p,F (w,t,u,p)∂wienerMeasure 1)=0:=by
      intro w t u
      let x:=renewalScalarPoint (renewalKernelGroupQuantile κ (renewalScalarCarrier C) x₀ ((w,t),u))
      let z:SpaceTime 1:=(x,timeMake t)
      have hFin:∀m:Fin (n+1),∀ᵐp∂wienerMeasure 1,
          renewalExperimentElapsed (2*K) a κ C x₀ m.val (w,t,u,p)≠⊤:=fun m=>
        renewalTail_finite hK ha w hC hCn m.val z
      have hAE:(fun p=>F (w,t,u,p))=ᵐ[wienerMeasure 1] (fun _=>0):=by
        filter_upwards [ae_all_iff.mpr hFin] with p hp
        exact indicator_of_notMem (show (w,t,u,p)∉Aᶜ from fun h=>h hp) _
      rw [lintegral_congr_ae hAE,lintegral_zero]
    simp_rw [he,lintegral_zero]
  rw [show (∫⁻v,F v∂renewalExperimentLaw n)=(renewalExperimentLaw n) Aᶜ from by
    unfold F;rw [lintegral_indicator_const hA.compl,one_mul]] at h0
  exact ae_iff.mpr h0

/-- Initial time newest-open restriction of an adapted density. -/
def renewalNewestOpenInput {n B:ℕ}(a:ℝ≥0)(f:RenewalIncomingParam n→ℝ≥0∞):
    RenewalIncomingParam n→ℝ≥0∞:=
  {v|renewalActualOpenAt (v.2/renewalListScale B a n) (v.1 (Fin.last n))}.indicator f

theorem renewalNewestOpenInput_measurable {n B:ℕ}(a:ℝ≥0)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f):
    Measurable (renewalNewestOpenInput (B:=B) a f):=by
  let G:RenewalIncomingParam n→ℝ×RenewalPhase:=fun v=>
    (v.2/renewalListScale B a n,v.1 (Fin.last n))
  have hG:Measurable G:=(measurable_snd.div_const (renewalListScale B a n)).prodMk
    ((measurable_pi_apply (Fin.last n)).comp measurable_fst)
  exact hf.indicator (hG renewalActualOpenAt_joint_measurable)

theorem renewalNewestOpenInput_adapted {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hf:renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) f):
    renewalInputDensityAdapted (fun j=>renewalListScale B a j.val)
      (fun j=>renewalListScale_pos hB ha j.val) (renewalNewestOpenInput (B:=B) a f):=by
  intro t
  let r:Fin (n+1)→ℝ:=fun j=>renewalListScale B a j.val
  let hr:∀j,0<r j:=fun j=>renewalListScale_pos hB ha j.val
  let m:=renewalFamilyFiltration r hr t
  let A:Set (RenewalFamily (n+1)):={w|renewalActualOpenAt (t/r (Fin.last n)) (w (Fin.last n))}
  have hH:Measurable[m] (renewalFamilyHistory r t):=measurable_iff_comap_le.mpr le_rfl
  have hAge:Measurable[m] (fun w=>(renewalFamilyHistory r t w (Fin.last n)).2):=
    measurable_snd.comp ((measurable_pi_apply _).comp hH)
  have hA:MeasurableSet[m] A:=by
    have he:A={w|0<(renewalFamilyHistory r t w (Fin.last n)).2∧
        (renewalFamilyHistory r t w (Fin.last n)).2<1}:=by
      ext w
      exact renewalActualOpenAt_age (t/r (Fin.last n)) (w (Fin.last n))
    rw [he]
    change MeasurableSet[m] ({w|0<(renewalFamilyHistory r t w (Fin.last n)).2}∩
      {w|(renewalFamilyHistory r t w (Fin.last n)).2<1})
    exact (measurableSet_lt (measurable_const : Measurable[m] (fun _:RenewalFamily (n+1)=>(0:ℝ))) hAge).inter
      (measurableSet_lt hAge (measurable_const : Measurable[m] (fun _:RenewalFamily (n+1)=>(1:ℝ))))
  change Measurable[m] (A.indicator (fun w=>f (w,t)))
  exact (hf t).indicator hA

theorem renewalNewestOpenInput_zero_if_closed {n B:ℕ}(a:ℝ≥0)
    (f:RenewalIncomingParam n→ℝ≥0∞)(w:RenewalFamily (n+1))(t:ℝ)
    (h:¬renewalActualOpenAt (t/renewalListScale B a n) (w (Fin.last n))):
    renewalNewestOpenInput (B:=B) a f (w,t)=0:=
  indicator_of_notMem (show (w,t)∉{v:RenewalIncomingParam n|renewalActualOpenAt
    (v.2/renewalListScale B a n) (v.1 (Fin.last n))} from h) _

/-- Literally newest-only contact at elapsed zero when newest
closed and initial spatial point belongs to C, on true p(0)=0.
All older statuses then remain their original initial statuses. -/
theorem renewalExperimentNewest_zero_if_closed {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)(v:RenewalExperiment n)
    (hClosed:¬renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n)))
    (hp:v.2.2.2 0=0):
    renewalExperimentElapsed B a κ C x₀ n v=0:=by
  let z:SpaceTime 1:=(renewalIncomingPoint κ C x₀ v,timeMake v.2.1)
  let Ω:=renewalTailDomain B a v.1 C n
  have hz:z∉Ω:=by
    apply (renewalTailDomain_notMem_iff hB ha v.1 C n z).mpr
    refine ⟨renewalIncomingPoint_mem κ hx₀ v,?_⟩
    intro i hi
    have he:i=Fin.last n:=Fin.ext (by simp;have :=i.isLt;omega)
    subst i
    simpa [z,timeValue_make] using hClosed
  exact renewal_exitTime_zero_of_outside (renewalTailDomain_open B a _ hC n) hz _ hp

/-- Every actual nonempty correction chain has the same weighted
mass after restricting input to newest-open. Only the first true
choice under the original x∈C/older-closed support is used. -/
theorem renewalCorrection_prefix_weight_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(L:List (Fin (n+1))):
    let A:Set (RenewalExperiment n):={v|renewalActualChain (B:=B) a κ C x₀ v (Fin.last n::i::L)}
    A.indicator (fun v=>f (renewalExperimentParam v))=ᵐ[renewalExperimentLaw n]
      A.indicator (fun v=>renewalNewestOpenInput (B:=B) a f (renewalExperimentParam v)):=by
  intro A
  have hZero:∀ᵐv∂renewalExperimentLaw n,v.2.2.2 0=0:=by
    have hPath:∀ᵐp∂wienerMeasure 1,p 0=0:=wiener_zero_ae (wienerLaw_actual 1)
    have hm:MeasurableSet {v:RenewalExperiment n|v.2.2.2 0=0}:=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd.snd.snd) measurable_const
    change ∀ᵐv∂(renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod
      (renewalUnitUniform.prod (wienerMeasure 1))),v.2.2.2 0=0
    have hU:∀ᵐv∂renewalUnitUniform.prod (wienerMeasure 1),v.2 0=0:=by
      have hMeas:MeasurableSet {v:ℝ×SpatialPath 1|v.2 0=0}:=
        measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd) measurable_const
      exact (Measure.ae_prod_iff_ae_ae hMeas).mpr (ae_of_all _ (fun u=>hPath))
    have hT:∀ᵐv∂(volume:Measure ℝ).prod (renewalUnitUniform.prod (wienerMeasure 1)),v.2.2 0=0:=by
      have hMeas:MeasurableSet {v:RenewalInputExternal|v.2.2 0=0}:=
        measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd.snd) measurable_const
      exact (Measure.ae_prod_iff_ae_ae hMeas).mpr (ae_of_all _ (fun t=>hU))
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ (fun w=>hT))
  filter_upwards [hZero] with v hv
  by_cases hA:v∈A
  · rw [indicator_of_mem hA,indicator_of_mem hA]
    by_cases ho:renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n))
    · exact (indicator_of_mem (show renewalExperimentParam v∈
        {q:RenewalIncomingParam n|renewalActualOpenAt (q.2/renewalListScale B a n)
          (q.1 (Fin.last n))} from ho) f).symm
    · have hT:=renewalExperimentNewest_zero_if_closed hB ha κ hC hx₀ v ho hv
      have hs:renewalActualStep (B:=B) a κ C x₀ v (Fin.last n) i:=
        (List.isChain_cons_cons.mp hA).1
      have hi:i.val<n:=hs.1
      have hO:renewalActualOpenAt (v.2.1/renewalListScale B a i.val) (v.1 i):=by
        have h:=hs.2.1
        change renewalActualOpenAt ((v.2.1+(renewalExperimentElapsed B a κ C x₀ n v).toReal)/
          renewalListScale B a i.val) (v.1 i) at h
        simpa [hT] using h
      change f (v.1,v.2.1)=renewalNewestOpenInput (B:=B) a f (v.1,v.2.1)
      rw [renewalNewestOpenInput_zero_if_closed a f _ _ ho]
      exact hOlder v.1 v.2.1 i hi hO
  · rw [indicator_of_notMem hA,indicator_of_notMem hA]

end Caloric.Actual
