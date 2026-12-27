import Caloric.ActualRenewalNewestDomain
import Caloric.ActualRenewalSelectedDelay

/-! The actual independent newest clock first-run budget, with the
true original adapted incoming time density and possibly singular
conditional spatial law. In the actual product experiment, take
all older clocks/time/uniform first; the input state is then fixed,
and the genuine newest+Wiener first-run is averaged. This is not
independence of later retries: those used actual subkernel Markov
propagation. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

/-- Actual Fubini with newest clock and Wiener path last, after
all older phase variables, incoming time and independent uniform.
This is exactly the same original product experiment. -/
theorem renewal_newest_last_Fubini {n:ℕ}(F:RenewalExperiment n→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂renewalExperimentLaw n)=
      ∫⁻g,∫⁻t,∫⁻u,∫⁻w,∫⁻p,
        F (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p)) ∂wienerMeasure 1
        ∂renewalClockMeasure∂renewalUnitUniform∂(volume:Measure ℝ)∂renewalEnvironment n:=by
  let R:=renewalRestoreExperiment (Fin.last n)
  let G:RenewalPhase×RenewalOutside n→ℝ≥0∞:=F∘R
  have hG:Measurable G:=hF.comp (renewalRestoreExperiment_measurable (Fin.last n))
  let L:RenewalOutside n→ℝ≥0∞:=fun e=>∫⁻w,G (w,e)∂renewalClockMeasure
  have hL:Measurable L:=hG.lintegral_prod_left'
  rw [renewalExperiment_section_integral (Fin.last n)]
  change (∫⁻v,G v∂renewalClockMeasure.prod (renewalOutsideLaw n))=_
  rw [lintegral_prod_symm' _ hG]
  change (∫⁻e,L e∂renewalOutsideLaw n)=_
  rw [renewalOutsideLaw,lintegral_prod _ hL.aemeasurable]
  apply lintegral_congr
  intro g
  have hg:Measurable (fun t:RenewalInputExternal=>L (g,t)):=
    hL.comp (measurable_const.prodMk measurable_id)
  rw [renewalInputExternalLaw,lintegral_prod _ hg.aemeasurable]
  apply lintegral_congr
  intro t
  have ht:Measurable (fun u:ℝ×SpatialPath 1=>L (g,t,u)):=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro u
  let Q:SpatialPath 1×RenewalPhase→ RenewalPhase×RenewalOutside n:=fun v=>
    (v.2,g,t,u,v.1)
  have hQ:Measurable Q:=measurable_snd.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
  have hh:Measurable (fun v:SpatialPath 1×RenewalPhase=>G (v.2,g,t,u,v.1)):=hG.comp hQ
  exact lintegral_lintegral_swap hh.aemeasurable

/-- The actual conditioning on the past stage is independent of the
newest phase, meaning the incoming data are literally unchanged
if only the newest phase coordinate is replaced. This is the
source input condition, not an assertion about later release paths. -/
def renewalNewestIndependent {n:ℕ}{V:Type*}(f:RenewalIncomingParam n→ V):Prop:=
  ∀w w' t,(∀j,j≠Fin.last n→ w j=w' j)→ f (w,t)=f (w',t)

theorem renewalNewestIndependent_insert {n:ℕ}{V:Type*}
    (f:RenewalIncomingParam n→ V)(hf:renewalNewestIndependent f)
    (g:RenewalFamily n)(w w':RenewalPhase)(t:ℝ):
    f (renewalInsertClock (Fin.last n) g w,t)=f (renewalInsertClock (Fin.last n) g w',t):=by
  apply hf
  intro j hj
  obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
  rw [renewalInsertClock_other,renewalInsertClock_other]

/-- Actual sampled position is independent of newest phase
pointwise once older phases, time and uniform are fixed. -/
theorem renewalIncomingPoint_newest_independent {n:ℕ}
    (κ:Kernel (RenewalIncomingParam n) ℝ)
    (hκ:renewalNewestIndependent (fun v=>κ v))
    (C:Set (Spatial 1))(x₀:ℝ)(g:RenewalFamily n)(w w':RenewalPhase)(t u:ℝ)
    (p p':SpatialPath 1):
    renewalIncomingPoint κ C x₀ (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p))=
      renewalIncomingPoint κ C x₀ (renewalRestoreExperiment (Fin.last n) (w',g,t,u,p')):=by
  unfold renewalIncomingPoint renewalKernelGroupQuantile renewalKernelQuantile
  change renewalScalarPoint (renewalGroupRetract (renewalScalarCarrier C) x₀
      (renewalMeasureQuantile (κ (renewalInsertClock (Fin.last n) g w,t)) u))=
    renewalScalarPoint (renewalGroupRetract (renewalScalarCarrier C) x₀
      (renewalMeasureQuantile (κ (renewalInsertClock (Fin.last n) g w',t)) u))
  rw [renewalNewestIndependent_insert (fun v=>κ v) hκ g w w' t]

/-- True global FIRST edge hazard budget for the actual experiment.
Current tail is newest alone; actual incoming data depend on older
clocks, not newest. Every conditional sampled point lies in C by
the genuine group-retracted uniform realization. At infinite
elapsed time the real hazard expression is simply zero and
is bounded by the true defect one (no equality claimed there).
Source exact coefficient 3 sqrt(r_k)/H /27. -/
theorem renewal_fixed_input_weighted_factor
    (D:RenewalPhase×SpatialPath 1→ℝ≥0∞)(hD:Measurable D)(c Bnd:ℝ≥0∞)
    (hBound:(∫⁻w,∫⁻p,D (w,p)∂wienerMeasure 1∂renewalClockMeasure)≤Bnd):
    (∫⁻w,∫⁻p,c*D (w,p)∂wienerMeasure 1∂renewalClockMeasure)≤
      ∫⁻w:RenewalPhase,∫⁻p:SpatialPath 1,Bnd*c∂wienerMeasure 1∂renewalClockMeasure:=by
  let J:RenewalPhase→ℝ≥0∞:=fun w=>∫⁻p,D (w,p)∂wienerMeasure 1
  have hJ:Measurable J:=hD.lintegral_prod_right'
  have he:∀w,(∫⁻p,c*D (w,p)∂wienerMeasure 1)=c*J w:=fun w=>
    lintegral_const_mul c (hD.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  rw [lintegral_const_mul c hJ,lintegral_const,measure_univ,mul_one,lintegral_const,measure_univ,mul_one]
  exact (mul_le_mul_right hBound c).trans_eq (mul_comm _ _)

theorem renewal_experiment_first_hazard_bound {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalNewestIndependent (fun v=>κ v))
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:Measurable f)(hfInd:renewalNewestIndependent f)
    {H:ℝ}(hH:0<H)(hRatio:√(renewalListScale B a n)/H≤1)(w₀:RenewalPhase):
    let U:=renewalExperimentElapsed B a κ C x₀ n
    let G:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
    (∫⁻v,G v*renewalHazardWeight ((U v).toReal/H^2) ∂renewalExperimentLaw n)≤
      (ENNReal.ofReal (3*√(renewalListScale B a n)/H)/27)*∫⁻v,G v∂renewalExperimentLaw n:=by
  intro U G
  let Bnd:=ENNReal.ofReal (3*√(renewalListScale B a n)/H)/27
  let D:RenewalExperiment n→ℝ≥0∞:=fun v=>ENNReal.ofReal (laplaceDefect H (U v))
  have hG:Measurable G:=hf.comp (renewalExperimentParam_measurable n)
  have hU:Measurable U:=renewalExperimentElapsed_measurable hB ha κ hC x₀ n
  have hD:Measurable D:=ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable H).comp hU)
  have hPoint:∀v,renewalHazardWeight ((U v).toReal/H^2)≤D v:=by
    intro v
    by_cases ht:U v=⊤
    · simp [D,ht,renewalHazardWeight,laplaceDefect]
    · exact le_of_eq (renewalHazardWeight_eq_finite_defect hH _ ht)
  refine (lintegral_mono (fun v=>mul_le_mul_right (hPoint v) (G v))).trans ?_
  rw [←lintegral_const_mul Bnd hG]
  change (∫⁻v,(G*D) v∂renewalExperimentLaw n)≤
    ∫⁻v,((fun _:RenewalExperiment n=>Bnd)*G) v∂renewalExperimentLaw n
  rw [renewal_newest_last_Fubini (G*D) (hG.mul hD),
    renewal_newest_last_Fubini ((fun _:RenewalExperiment n=>Bnd)*G) (measurable_const.mul hG)]
  simp only [Pi.mul_apply]
  apply lintegral_mono
  intro g
  apply lintegral_mono
  intro t
  apply lintegral_mono
  intro u
  let s:RenewalReleaseState:=(t,renewalIncomingPoint κ C x₀
    (renewalRestoreExperiment (Fin.last n) (w₀,g,t,u,(0:SpatialPath 1))))
  let c:=f (renewalInsertClock (Fin.last n) g w₀,t)
  have hs:s.2∈C:=renewalIncomingPoint_mem κ hx₀ _
  have hGconst:∀w p,G (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p))=c:=fun w p=>
    renewalNewestIndependent_insert f hfInd g w w₀ t
  have hUeq:∀w p,U (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p))=
      renewalTailRunTime B a C n (renewalInsertClock (Fin.last n) g w,renewalStateST s,p):=by
    intro w p
    unfold U renewalExperimentElapsed
    have h:=renewalIncomingPoint_newest_independent κ hκ C x₀ g w w₀ t u p (0:SpatialPath 1)
    change renewalTailRunTime B a C n (renewalInsertClock (Fin.last n) g w,
      (renewalIncomingPoint κ C x₀ (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p)),timeMake t),p)=_
    rw [h]
    rfl
  let R:RenewalPhase×SpatialPath 1→ RenewalExperiment n:=
    fun v=>renewalRestoreExperiment (Fin.last n) (v.1,g,t,u,v.2)
  have hR:Measurable R:=(renewalRestoreExperiment_measurable (Fin.last n)).comp
      (measurable_fst.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_snd))))
  let Dr:=D∘R
  have hDr:Measurable Dr:=hD.comp hR
  have hRun:=renewalNewest_fixed_input_discount hB ha hC s hs g hH hRatio
  have hDrEq:∀w p,Dr (w,p)=ENNReal.ofReal (laplaceDefect H
      (renewalTailRunTime B a C n (renewalInsertClock (Fin.last n) g w,renewalStateST s,p))):=by
    intro w p
    change ENNReal.ofReal (laplaceDefect H
      (U (renewalRestoreExperiment (Fin.last n) (w,g,t,u,p))))=_
    rw [hUeq]
  have hBd:(∫⁻w,∫⁻p,Dr (w,p)∂wienerMeasure 1∂renewalClockMeasure)≤Bnd:=by
    simp_rw [hDrEq]
    exact hRun
  change (∫⁻w,∫⁻p,G (R (w,p))*Dr (w,p)∂wienerMeasure 1∂renewalClockMeasure)≤
    ∫⁻w,∫⁻p,Bnd*G (R (w,p))∂wienerMeasure 1∂renewalClockMeasure
  have he:∀w p,G (R (w,p))=c:=hGconst
  simp_rw [he]
  exact renewal_fixed_input_weighted_factor Dr hDr c Bnd hBd

end Caloric.Actual
