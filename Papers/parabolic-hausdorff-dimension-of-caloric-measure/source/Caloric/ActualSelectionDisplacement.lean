import Caloric.ActualPointHitReflection
import Caloric.ActualRenewalOpenStart
import Caloric.ActualFullFiniteFrame
import Caloric.ActualRenewalStaticFrame
import Caloric.ActualPointReturn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual Brownian maximum after the finite-stage stopping time.
Reflection and the true Gaussian second moment, not an assumed
maximal inequality, give the exact summable displacement budget.
The future increment is taken from the SAME path by the actual
strong Markov full-frame law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1000000

def selectionDisplacementBad (T:ℝ≥0)(r:ℝ):Set (SpatialPath 1):=
  {p|∃ u : ℝ≥0, u ≤ T ∧ r < abs ((physicalPos (0:Spatial 1) u p) 0)}

theorem selectionDisplacementBad_measurable (T:ℝ≥0)(r:ℝ):MeasurableSet (selectionDisplacementBad T r):=by
  let A(s:ℕ):Set (SpatialPath 1×Icc (0:ℝ≥0) T):=
    {v|r+1/(s+1:ℝ)≤abs ((physicalPos (0:Spatial 1) v.2.val v.1) 0)}
  letI:CompactSpace (Icc (0:ℝ≥0) T):=isCompact_iff_compactSpace.mp isCompact_Icc
  have hA(s:ℕ):IsClosed (A s):=by
    apply isClosed_le continuous_const
    apply Continuous.abs
    exact (PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).comp ((actualState_joint_continuous (0:Spatial 1)).snd.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hEq:selectionDisplacementBad T r=⋃s:ℕ,Prod.fst '' A s:=by
    ext p
    constructor
    · rintro ⟨u,hu,hU⟩
      obtain ⟨s,hs⟩:=exists_nat_one_div_lt (sub_pos.mpr hU)
      refine mem_iUnion.mpr ⟨s,⟨(p,⟨u,zero_le,hu⟩),?_,rfl⟩⟩
      change r+1/(s+1:ℝ)≤_ at *
      linarith
    · intro hp
      obtain ⟨s,⟨v,hv,rfl⟩⟩:=mem_iUnion.mp hp
      exact ⟨v.2.val,v.2.property.2,lt_of_lt_of_le (lt_add_of_pos_right r (by positivity : 0<1/(s+1:ℝ))) hv⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun s=>((isClosedMap_fst_of_compactSpace _ (hA s))).measurableSet)

theorem actual_gaussian_upper_tail_second {T:ℝ≥0}{r:ℝ}(hr:0<r):
    gaussianReal 0 (2*T) (Ioi r)≤ENNReal.ofReal (2*(T:ℝ)/r^2):=by
  let μ:=gaussianReal 0 (2*T)
  let f(x:ℝ):ℝ≥0∞:=ENNReal.ofReal (x^2)
  have hf:Measurable f:=ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have hA:Ioi r⊆{x|ENNReal.ofReal (r^2)≤f x}:=by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (le_of_lt hx) 2)
  apply (measure_mono hA).trans
  apply (meas_ge_le_lintegral_div hf.aemeasurable (by positivity) ENNReal.ofReal_ne_top).trans_eq
  have hI:Integrable (fun x:ℝ=>x^2) μ:=(memLp_id_gaussianReal (μ:=0) (v:=2*T) 2).integrable_sq
  unfold f
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _)),
      renewal_centered_gaussian_second,ENNReal.ofReal_div_of_pos (sq_pos_of_pos hr)]

theorem actual_selection_displacement_bound {T:ℝ≥0}(hT:0<T){r:ℝ}(hr:0<r):
    wienerMeasure 1 (selectionDisplacementBad T r)≤ENNReal.ofReal (8*(T:ℝ)/r^2):=by
  let P:=wienerMeasure 1
  let A:=exitBefore .forward (rayDomain (0:Fin 1) r) (rayPole 1) T
  let B:=(fun p:SpatialPath 1=>-p)⁻¹'A
  have hA:MeasurableSet A:=exitBefore_measurable (rayDomain_open _ _) _ _
  have hB:MeasurableSet B:=spatialPath_neg_measurable hA
  have hIn:selectionDisplacementBad T r≤ᵐ[P] A∪B:=by
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    rintro ⟨u,hu,h⟩
    rcases lt_abs.mp h with hR|hL
    · left
      have hHit:=ray_above_before_exit (0:Fin 1) hr hp hR
      change exitTime .forward (rayDomain (0:Fin 1) r) (rayPole 1) p<(u:ℝ≥0∞) at hHit
      change exitTime .forward (rayDomain (0:Fin 1) r) (rayPole 1) p<(T:ℝ≥0∞)
      exact hHit.trans_le (by exact_mod_cast hu)
    · right
      have hn:(-p) 0=0:=by simp [hp]
      have hNeg:r<(physicalPos (0:Spatial 1) u (-p)) 0:=by
        have he:(physicalPos (0:Spatial 1) u (-p)) 0= -(physicalPos (0:Spatial 1) u p) 0:=by
          simp [physicalPos,PiLp.smul_apply,PiLp.neg_apply,ContinuousMap.neg_apply]
        rwa [he]
      have hHit:=ray_above_before_exit (0:Fin 1) hr hn hNeg
      change exitTime .forward (rayDomain (0:Fin 1) r) (rayPole 1) (-p)<(u:ℝ≥0∞) at hHit
      change exitTime .forward (rayDomain (0:Fin 1) r) (rayPole 1) (-p)<(T:ℝ≥0∞)
      exact hHit.trans_le (by exact_mod_cast hu)
  apply (measure_mono_ae hIn).trans
  apply (measure_union_le A B).trans
  have hRef:P B=P A:=by
    unfold B
    rw [←Measure.map_apply spatialPath_neg_measurable hA,actual_wiener_neg (wienerLaw_actual 1)]
  rw [hRef]
  have hRay:P A=2*gaussianReal 0 (2*T) (Ioi r):=actual_ray_CDF (wienerLaw_actual 1) _ hr hT
  rw [hRay]
  apply (add_le_add (mul_le_mul_right (actual_gaussian_upper_tail_second (T:=T) hr) 2)
    (mul_le_mul_right (actual_gaussian_upper_tail_second (T:=T) hr) 2)).trans_eq
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- True future path at arbitrary finite first exit, retaining the
original independent Brownian increments. No assertion that the
continuation after an arbitrary nonstopping time is independent. -/
theorem actual_selection_stopped_displacement_bound {Ω:Set (SpaceTime 1)}
    (hΩ:IsOpen Ω)(hNon:Ωᶜ.Nonempty)(z:SpaceTime 1)
    {T:ℝ≥0}(hT:0<T){r:ℝ}(hr:0<r):
    (wienerMeasure 1) ({p|exitTime .forward Ω z p≠⊤}∩
      {p|spatialPathShift (exitTime .forward Ω z p).toNNReal p∈selectionDisplacementBad T r})≤
        ENNReal.ofReal (8*(T:ℝ)/r^2):=by
  let P:=wienerMeasure 1
  let R:=P.restrict (finiteExitSet .forward Ω z)
  let τ(p:SpatialPath 1):ℝ≥0:=(exitTime .forward Ω z p).toNNReal
  let F(p:SpatialPath 1):StopFrame 1:=actualFrame z.1 p (τ p)
  let S:=Measure.map (fun p=>actualState z.1 p (τ p)) R
  let B:=selectionDisplacementBad T r
  have hB:MeasurableSet B:=selectionDisplacementBad_measurable T r
  have hτ:Measurable τ:=exitNNReal_measurable hΩ z
  have hF:Measurable F:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk hτ)
  have hLaw:Measure.map F R=S.prod P:=renewal_static_frame_all_start hΩ hNon z
  have hE:MeasurableSet (univ×ˢ B:Set (StopFrame 1)):=MeasurableSet.univ.prod hB
  have he:(Measure.map F R) (univ×ˢB)=P ({p|exitTime .forward Ω z p≠⊤}∩
      {p|spatialPathShift (exitTime .forward Ω z p).toNNReal p∈B}):=by
    rw [Measure.map_apply hF hE]
    unfold R
    rw [Measure.restrict_apply (hF hE),inter_comm]
    congr 1
    ext p
    simp [F,actualFrame,finiteExitSet,τ]
  rw [←he,hLaw,Measure.prod_prod]
  have hMass:S univ≤1:=by
    unfold S
    have hState:Measurable (fun p:SpatialPath 1=>actualState z.1 p (τ p)):=
      (actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk hτ)
    rw [Measure.map_apply hState MeasurableSet.univ,
      preimage_univ]
    exact (Measure.restrict_le_self _).trans_eq (measure_univ)
  exact (mul_le_mul_left hMass _).trans (by simpa using actual_selection_displacement_bound hT hr)

end Caloric.Actual
