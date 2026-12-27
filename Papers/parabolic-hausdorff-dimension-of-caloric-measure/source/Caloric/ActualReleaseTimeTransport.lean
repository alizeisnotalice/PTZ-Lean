import Caloric.ActualReleasePhaseIterates
import Caloric.ActualRenewalTransport

/-! True two-time transport of all release visits. The first coordinate
records the incoming time from steady unit input at a fixed point; the
second records the actual nth release time under the SAME environment.
The covariance and testing formula retain the actual state iterate,
not an assumed renewal density. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

def renewalOpenTimeKernel:Kernel RenewalPhase (RenewalPhase×ℝ):=
  (Kernel.id ×ₖ Kernel.const RenewalPhase (volume:Measure ℝ)).restrict
    (show MeasurableSet {v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1} from
      measurable_swap renewalActualOpenAt_joint_measurable)

instance renewalOpenTimeKernel_sfinite:IsSFiniteKernel renewalOpenTimeKernel:=by
  unfold renewalOpenTimeKernel
  infer_instance

def renewalTravelStep (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)(n:ℕ):
    Kernel (RenewalPhase×ℝ) (ℝ×ℝ):=
  Kernel.deterministic Prod.snd measurable_snd ×ₖ
    ((renewalPhaseReleaseIterate C hC n).comap (fun v=>(v.1,(v.2,x)))
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).map Prod.fst

instance renewalTravelStep_finite (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)(n:ℕ):
    IsFiniteKernel (renewalTravelStep C hC x n):=by unfold renewalTravelStep;infer_instance

def renewalTravelKernel (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)(n:ℕ):
    Kernel RenewalPhase (ℝ×ℝ):=renewalTravelStep C hC x n ∘ₖ renewalOpenTimeKernel

instance renewalTravelKernel_sfinite (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)(n:ℕ):
    IsSFiniteKernel (renewalTravelKernel C hC x n):=by unfold renewalTravelKernel;infer_instance

lemma renewalOpenTimeKernel_apply (w:RenewalPhase):renewalOpenTimeKernel w=
    Measure.map (Prod.mk w) (volume.restrict {t|renewalActualOpenAt t w}):=by
  have hM:Measurable (Prod.mk w:ℝ → RenewalPhase×ℝ):=measurable_const.prodMk measurable_id
  ext A hA
  unfold renewalOpenTimeKernel
  have hO:MeasurableSet {v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1}:=
    measurable_swap renewalActualOpenAt_joint_measurable
  rw [Kernel.restrict_apply' _ _ _ hA,Kernel.id_prod_apply' _ _ (hA.inter hO),
    Kernel.const_apply,Measure.map_apply hM hA,Measure.restrict_apply (hM hA)] 
  rfl

theorem renewalTravelKernel_test {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)(n:ℕ)(w:RenewalPhase)
    {F:ℝ×ℝ → ℝ≥0∞}(hF:Measurable F):
    (∫⁻z,F z∂renewalTravelKernel C hC x n w)=
      ∫⁻t in {t|renewalActualOpenAt t w},∫⁻s,F (t,s.1)∂renewalPhaseReleaseIterate C hC n (w,(t,x)):=by
  let A:=renewalTravelStep C hC x n
  unfold renewalTravelKernel
  rw [Kernel.comp_apply,Measure.lintegral_bind (Kernel.measurable A).aemeasurable hF.aemeasurable,
    renewalOpenTimeKernel_apply w]
  let G(v:RenewalPhase×ℝ):ℝ≥0∞:=∫⁻z,F z∂A v
  have hG:Measurable G:=hF.lintegral_kernel (κ:=A)
  change (∫⁻v,G v∂Measure.map (Prod.mk w) (volume.restrict {t|renewalActualOpenAt t w}))=_
  rw [lintegral_map hG (show Measurable (Prod.mk w:ℝ → RenewalPhase×ℝ) from measurable_const.prodMk measurable_id)]
  apply lintegral_congr
  intro t
  unfold G A renewalTravelStep
  rw [Kernel.prod_apply,Kernel.deterministic_apply,Measure.dirac_prod,Kernel.map_apply _ measurable_fst,
    Kernel.comap_apply,lintegral_map hF (show Measurable (Prod.mk t:ℝ → ℝ×ℝ) from measurable_const.prodMk measurable_id)]
  let H:ℝ → ℝ≥0∞:=fun u=>F (t,u)
  have hH:Measurable H:=hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_map hH measurable_fst

/-- Costs and any other measurable output-time weights can be
applied to the same two-time transport, before summing n. -/
def renewalWeightedTravelKernel (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞):ℕ → Kernel RenewalPhase (ℝ×ℝ):=
  fun n=>(renewalTravelKernel C hC x n).withDensity (fun w z=>cost w z.2)

lemma renewalWeightedTravelKernel_test {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)(n:ℕ)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hCost:Measurable (Function.uncurry cost))(w:RenewalPhase)
    {F:ℝ×ℝ → ℝ≥0∞}(hF:Measurable F):
    (∫⁻z,F z∂renewalWeightedTravelKernel C hC x cost n w)=
      ∫⁻t in {t|renewalActualOpenAt t w},∫⁻s,cost w s.1*F (t,s.1)∂renewalPhaseReleaseIterate C hC n (w,(t,x)):=by
  have hc:Measurable (fun v:RenewalPhase×(ℝ×ℝ)=>cost v.1 v.2.2):=
    hCost.comp (measurable_fst.prodMk measurable_snd.snd)
  have hw:Measurable (fun z:ℝ×ℝ=>cost w z.2):=hc.comp (measurable_const.prodMk measurable_id)
  unfold renewalWeightedTravelKernel
  rw [Kernel.withDensity_apply _ hc,lintegral_withDensity_eq_lintegral_mul _ hw hF,
    renewalTravelKernel_test hC x n w (hw.mul hF)]
  rfl

/-- Actual weighted transport summed over all actual release numbers. -/
def renewalFullTravelKernel (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞):Kernel RenewalPhase (ℝ×ℝ):=
  Kernel.sum (renewalWeightedTravelKernel C hC x cost)

lemma renewalFullTravelKernel_eval_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞){B:Set (ℝ×ℝ)}(hB:MeasurableSet B):
    Measurable (fun w=>renewalFullTravelKernel C hC x cost w B):=Kernel.measurable_coe _ hB

end Caloric.Actual
