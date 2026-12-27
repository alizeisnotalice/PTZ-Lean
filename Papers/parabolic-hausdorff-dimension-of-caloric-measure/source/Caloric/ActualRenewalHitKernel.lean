import Caloric.ActualRenewalGroupLocation
import Caloric.ActualRenewalContactPast
import Mathlib.Probability.Kernel.Composition.Prod

/-! Genuine conditional hit measure obtained by integrating the
independent Brownian path law, with actual measurable hit/time and
location maps. Finite success carrier discards infinite hits rather
than giving them time zero. Exact past measurability is deduced by
reconstructing all windows through the time cut. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

variable {W E:Type*}[mW:MeasurableSpace W][mE:MeasurableSpace E]

def actualRenewalHitKernel (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)(Z:W×E→ℝ×ℝ):Kernel W (ℝ×ℝ):=
  ((Kernel.id ×ₖ Kernel.const W ν).restrict hA).map Z

instance (ν:Measure E)[IsFiniteMeasure ν](A:Set (W×E))(hA:MeasurableSet A)
    (Z:W×E→ℝ×ℝ):IsFiniteKernel (actualRenewalHitKernel ν A hA Z):=by
  unfold actualRenewalHitKernel
  infer_instance

/-- The actual hit law is exactly the pushforward of the independent
external randomness restricted to the genuine success event. -/
theorem actualRenewalHitKernel_apply (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)(Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    (w:W){S:Set (ℝ×ℝ)}(hS:MeasurableSet S):
    actualRenewalHitKernel ν A hA Z w S=ν {e|(w,e)∈A∧Z (w,e)∈S}:=by
  rw [actualRenewalHitKernel,Kernel.map_apply' _ hZ _ hS,
    Kernel.restrict_apply' _ _ _ (hZ hS),
    Kernel.id_prod_apply' _ _ ((hZ hS).inter hA),Kernel.const_apply]
  congr 1
  ext e
  exact and_comm

theorem actualRenewalHitKernel_fst_Iic (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)(Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    (w:W)(t:ℝ):
    (actualRenewalHitKernel ν A hA Z).fst w (Iic t)=
      ν {e|(w,e)∈A∧(Z (w,e)).1 ≤ t}:=by
  rw [Kernel.fst_apply' _ _ measurableSet_Iic]
  change actualRenewalHitKernel ν A hA Z w (Prod.fst ⁻¹' Iic t)=_
  rw [actualRenewalHitKernel_apply _ _ _ _ hZ _ (measurable_fst measurableSet_Iic)]
  rfl

theorem actualRenewalHitKernel_restricted_Iic (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)(Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    (w:W)(t:ℝ)(q:ℚ):
    renewalLocationRestricted (actualRenewalHitKernel ν A hA Z) q w (Iic t)=
      ν {e|(w,e)∈A∧(Z (w,e)).1 ≤ t∧(Z (w,e)).2≤(q:ℝ)}:=by
  rw [renewalLocationRestricted_apply,Measure.IicSnd_apply _ _ measurableSet_Iic,
    actualRenewalHitKernel_apply _ _ _ _ hZ _ (measurableSet_Iic.prod measurableSet_Iic)]
  rfl

/-- General finite hit-event history factorization. A measurable
reconstruction R(h(w)) is guaranteed to preserve the entire
success/time/location event through t. Thus integrating the
independent path produces precisely a past-measurable CDF. -/
theorem integratedHitEvent_past {H:Type*}[MeasurableSpace H]
    (m:MeasurableSpace W)(ν:Measure E)[IsFiniteMeasure ν]
    (h:W→ H)(hh:Measurable[m] h)(R:H→ W)(hR:Measurable[_,mW] R)
    (B:Set (W×E))(hB:@MeasurableSet (W×E) (@Prod.instMeasurableSpace W E mW mE) B)
    (hInv:∀w e,(w,e)∈B↔(R (h w),e)∈B):
    Measurable[m] (fun w=>ν {e|(w,e)∈B}):=by
  have hM:Measurable (fun v:H=>ν {e|(R v,e)∈B}):=by
    let B':Set (H×E):={v|(R v.1,v.2)∈B}
    have hF:Measurable[_,@Prod.instMeasurableSpace W E mW mE] (fun v:H×E=>(R v.1,v.2)):=
      (hR.comp measurable_fst).prodMk measurable_snd
    have hB':MeasurableSet B':=hF hB
    exact measurable_measure_prodMk_left hB'
  have he:(fun w=>ν {e|(w,e)∈B})=(fun w=>ν {e|(R (h w),e)∈B}):=by
    funext w
    congr 1
    ext e
    exact hInv w e
  rw [he]
  exact hM.comp hh

/-- Literal CDF causality when the actual (finite-hit) selected
clock is reconstructed from its own genuine observed past at t.
A success with time ≤t is unchanged in time AND location under this
reconstruction; events after t are not queried. -/
theorem actualHitKernel_CDF_past {H:Type*}[MeasurableSpace H]
    (ℱ:Filtration ℝ (inferInstance:MeasurableSpace W))
    (history:ℝ→ W→ H)(hHist:∀t,Measurable[ℱ t] (history t))
    (reconstruct:ℝ→ H→ W)(hR:∀t,Measurable (reconstruct t))
    (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (W×E))(hA:MeasurableSet A)
    (Z:W×E→ℝ×ℝ)(hZ:Measurable Z)
    (hInv:∀t (w:W) e,
      let w':=reconstruct t (history t w)
      ((w,e)∈A∧(Z (w,e)).1 ≤ t)↔((w',e)∈A∧(Z (w',e)).1 ≤ t))
    (hVal:∀t (w:W) e,(w,e)∈A→(Z (w,e)).1 ≤ t→
      (Z (reconstruct t (history t w),e)).2=(Z (w,e)).2):
    (∀t,Measurable[ℱ t]
      (fun w=>(actualRenewalHitKernel ν A hA Z).fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[ℱ t]
      (fun w=>renewalLocationRestricted (actualRenewalHitKernel ν A hA Z) q w (Iic t))):=by
  constructor
  · intro t
    simp_rw [actualRenewalHitKernel_fst_Iic ν A hA Z hZ]
    let B:Set (W×E):={v|v∈A∧(Z v).1 ≤ t}
    have hB:MeasurableSet B:=hA.inter (measurableSet_le hZ.fst measurable_const)
    exact integratedHitEvent_past _ ν _ (hHist t) _ (hR t)
      B hB (hInv t)
  · intro q t
    simp_rw [actualRenewalHitKernel_restricted_Iic ν A hA Z hZ]
    let B:Set (W×E):={v|v∈A∧(Z v).1 ≤ t∧(Z v).2≤(q:ℝ)}
    have hB:MeasurableSet B:=hA.inter
      ((measurableSet_le hZ.fst measurable_const).inter (measurableSet_le hZ.snd measurable_const))
    refine integratedHitEvent_past _ ν _ (hHist t) _ (hR t)
      B hB (fun w e=>?_)
    let w':=reconstruct t (history t w)
    change ((w,e)∈A∧(Z (w,e)).1 ≤ t∧(Z (w,e)).2≤(q:ℝ))↔
      ((w',e)∈A∧(Z (w',e)).1 ≤ t∧(Z (w',e)).2≤(q:ℝ))
    have hI:((w,e)∈A∧(Z (w,e)).1 ≤ t)↔((w',e)∈A∧(Z (w',e)).1 ≤ t):=hInv t w e
    constructor
    · rintro ⟨h1,h2,h3⟩
      have h4:=hI.mp ⟨h1,h2⟩
      exact ⟨h4.1,h4.2,by rw [hVal t w e h1 h2];exact h3⟩
    · rintro ⟨h1,h2,h3⟩
      have h4:=hI.mpr ⟨h1,h2⟩
      exact ⟨h4.1,h4.2,by rw [←hVal t w e h4.1 h4.2];exact h3⟩


/-- Selected-clock specialization of the exact product history receiver. -/
theorem actualRenewalHitKernel_CDF_past
    (ν:Measure E)[IsFiniteMeasure ν]
    (A:Set (RenewalPhase×E))(hA:MeasurableSet A)
    (Z:RenewalPhase×E→ℝ×ℝ)(hZ:Measurable Z)
    (hInv:∀t (w:RenewalPhase) e,
      let w':=renewalPastReconstruct t (renewalHistory t w)
      ((w,e)∈A∧(Z (w,e)).1 ≤ t)↔((w',e)∈A∧(Z (w',e)).1 ≤ t))
    (hVal:∀t (w:RenewalPhase) e,(w,e)∈A→(Z (w,e)).1 ≤ t→
      (Z (renewalPastReconstruct t (renewalHistory t w),e)).2=(Z (w,e)).2):
    (∀t,Measurable[renewalPastFiltration t]
      (fun w=>(actualRenewalHitKernel ν A hA Z).fst w (Iic t)))∧
    (∀q:ℚ,∀t,Measurable[renewalPastFiltration t]
      (fun w=>renewalLocationRestricted (actualRenewalHitKernel ν A hA Z) q w (Iic t))):=by
  have hHist:∀t,Measurable[renewalPastFiltration t] (renewalHistory t):=by
    intro t
    exact measurable_iff_comap_le.mpr le_rfl
  exact actualHitKernel_CDF_past renewalPastFiltration renewalHistory hHist
    renewalPastReconstruct renewalPastReconstruct_measurable ν A hA Z hZ hInv hVal

end Caloric.Actual
