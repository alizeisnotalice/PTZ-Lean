import Caloric.ActualRenewalOpenStart
import Caloric.ActualLaplaceDefect
import Caloric.ActualGaussianHalf

/-! Actual per-release Laplace defect in manuscript Lemma9. In
newest-level units h≤1, the genuine Gaussian placement has
displacement E|Y−x|≤17/12 (a rational bound slightly larger than
the exact 2 sqrt(h/π)). An independent actual free return from Y
has the VERIFIED signed point-return Laplace defect. This gives
h/H²+17/(12H). No postulated return-time density. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalReleasePole (x:Spatial 1)(h:ℝ≥0)(p:SpatialPath 1):SpaceTime 1:=
  (x+√(2:ℝ)•p h,timeMake 0)

theorem renewalReleasePole_measurable (x:Spatial 1)(h:ℝ≥0):
    Measurable (renewalReleasePole x h):=by
  unfold renewalReleasePole
  have hE:Measurable (fun p:SpatialPath 1=>p h):=ContinuousMap.measurable_eval h
  exact (measurable_const.add (hE.const_smul (√(2:ℝ)))).prodMk measurable_const

theorem renewalReleasePole_displacement (x:Spatial 1)(h:ℝ≥0)(p:SpatialPath 1):
    (renewalReleasePole x h p).1 0-x 0=√(2:ℝ)*p h 0:=by
  simp [renewalReleasePole] <;> ring

/-- Actual unconditioned Brownian closure placement moment, with no
numerical integration and no assumption of a discrete release law. -/
theorem renewalReleasePlacement_abs_bound (x:Spatial 1)(h:ℝ≥0)(hh:h≤1):
    (∫p:SpatialPath 1,|(renewalReleasePole x h p).1 0-x 0| ∂wienerMeasure 1)≤17/12:=by
  have hM:Measurable (fun p:SpatialPath 1=>√(2:ℝ)*p h 0):=
    measurable_const.mul ((PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).measurable.comp
      (ContinuousMap.measurable_eval h))
  have hLaw:=actual_wiener_coordinate_law (wienerLaw_actual 1) (0:Fin 1) 0 h
  simp only [zero_add] at hLaw
  simp_rw [renewalReleasePole_displacement]
  rw [←integral_map hM.aemeasurable (continuous_abs.measurable).aestronglyMeasurable,hLaw]
  exact renewal_gaussian_placement_abs_budget h hh

theorem renewalReleasePlacement_abs_integrable (x:Spatial 1)(h:ℝ≥0):
    Integrable (fun p:SpatialPath 1=>|(renewalReleasePole x h p).1 0-x 0|) (wienerMeasure 1):=by
  have hM:Measurable (fun p:SpatialPath 1=>√(2:ℝ)*p h 0):=
    measurable_const.mul ((PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).measurable.comp
      (ContinuousMap.measurable_eval h))
  have hLaw:=actual_wiener_coordinate_law (wienerLaw_actual 1) (0:Fin 1) 0 h
  simp only [zero_add] at hLaw
  simp_rw [renewalReleasePole_displacement]
  change Integrable ((abs:ℝ→ℝ)∘(fun p:SpatialPath 1=>√(2:ℝ)*p h 0)) (wienerMeasure 1)
  rw [←integrable_map_measure (continuous_abs.measurable).aestronglyMeasurable hM.aemeasurable,hLaw]
  exact ((memLp_id_gaussianReal (μ:=0) (v:=2*h) 1).integrable (by norm_num)).abs

def renewalReleaseLegTime (x:Spatial 1)(h:ℝ≥0)(v:SpatialPath 1×SpatialPath 1):ℝ≥0∞:=
  (h:ℝ≥0∞)+pointReturnTime x (renewalReleasePole x h v.1) v.2

theorem renewalReleaseLegTime_measurable (x:Spatial 1)(h:ℝ≥0):
    Measurable (renewalReleaseLegTime x h):=by
  unfold renewalReleaseLegTime
  exact measurable_const.add ((pointReturnTime_measurable x).comp
    (((renewalReleasePole_measurable x h).comp measurable_fst).prodMk measurable_snd))

/-- Independent actual future return path after genuine h-placement.
By true stopped/deterministic full-frame law this is the actual
upper bound for one static return leg of the source list process.
A first contact of larger C can only occur earlier than returning
to the release point x. -/
theorem renewalReleaseLeg_defect_bound (x:Spatial 1)(h:ℝ≥0)(hh:h≤1){H:ℝ}(hH:0<H):
    (∫v,laplaceDefect H (renewalReleaseLegTime x h v) ∂(wienerMeasure 1).prod (wienerMeasure 1))≤
      (h:ℝ)/H^2+(17/12:ℝ)/H:=by
  let P:=wienerMeasure 1
  let f:SpatialPath 1×SpatialPath 1→ℝ:=fun v=>laplaceDefect H (renewalReleaseLegTime x h v)
  have hFM:Measurable f:=(laplaceDefect_measurable H).comp (renewalReleaseLegTime_measurable x h)
  have hF:Integrable f (P.prod P):=Integrable.of_bound hFM.aestronglyMeasurable 1
    (ae_of_all _ fun v=>by rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)
  change (∫v,f v ∂P.prod P)≤_
  rw [integral_prod f hF]
  have hPoint:∀p:SpatialPath 1,(∫q,f (p,q) ∂P)≤
      (h:ℝ)/H^2+|(renewalReleasePole x h p).1 0-x 0|/H:=by
    intro p
    let z:=renewalReleasePole x h p
    let g:SpatialPath 1→ℝ:=fun q=>laplaceDefect H (pointReturnTime x z q)
    have hg:Integrable g P:=actualDefect_integrable (c:=.forward) (pointReturnDomain_open x) H z
    have hf:Integrable (fun q=>f (p,q)) P:=Integrable.of_bound
      (hFM.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun q=>by rw [Real.norm_of_nonneg (laplaceDefect_nonneg _ _)];exact laplaceDefect_le_one _ _)
    have hLe:∀q:SpatialPath 1,f (p,q)≤(h:ℝ)/H^2+g q:=fun q=>
      (laplaceDefect_subadd H (h:ℝ≥0∞) (pointReturnTime x z q)).trans
        (add_le_add (laplaceDefect_le_elapsed H h) (le_refl _))
    calc
      _≤∫q,(h:ℝ)/H^2+g q ∂P:=integral_mono hf ((integrable_const _).add hg) hLe
      _=(h:ℝ)/H^2+∫q,g q ∂P:=by rw [integral_add (integrable_const _) hg];simp [P]
      _≤_:=(add_le_add (le_refl _) (actual_point_return_defect_le x z hH))
  have hOuter:Integrable (fun p:SpatialPath 1=>∫q,f (p,q) ∂P) P:=hF.integral_prod_left
  have hAbs:=renewalReleasePlacement_abs_integrable x h
  have hR:Integrable (fun p:SpatialPath 1=>(h:ℝ)/H^2+|(renewalReleasePole x h p).1 0-x 0|/H) P:=
    (integrable_const _).add (hAbs.div_const _)
  calc
    _≤∫p:SpatialPath 1,(h:ℝ)/H^2+|(renewalReleasePole x h p).1 0-x 0|/H ∂P:=
      integral_mono hOuter hR hPoint
    _=(h:ℝ)/H^2+(∫p,|(renewalReleasePole x h p).1 0-x 0| ∂P)/H:=by
      rw [integral_add (integrable_const _) (hAbs.div_const _),
        MeasureTheory.integral_div H (fun p:SpatialPath 1=>|(renewalReleasePole x h p).1 0-x 0|)]
      simp [P]
    _≤_:=(add_le_add (le_refl _) (div_le_div_of_nonneg_right (renewalReleasePlacement_abs_bound x h hh) hH.le))

/-- The manuscript's v=1/H in units of the newest level, h≤1. -/
theorem renewalReleaseLeg_defect_v (x:Spatial 1)(h:ℝ≥0)(hh:h≤1)
    {v:ℝ}(hv:0<v):
    (∫p,laplaceDefect (1/v) (renewalReleaseLegTime x h p) ∂(wienerMeasure 1).prod (wienerMeasure 1))≤
      v^2+(17/12:ℝ)*v:=by
  have hB:=renewalReleaseLeg_defect_bound x h hh (one_div_pos.mpr hv)
  have he:(h:ℝ)/(1/v)^2+(17/12:ℝ)/(1/v)=(h:ℝ)*v^2+(17/12:ℝ)*v:=by
    field_simp [hv.ne'] <;> ring
  rw [he] at hB
  have hh':(h:ℝ)≤1:=by exact_mod_cast hh
  exact hB.trans (add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh' (sq_nonneg v)) (le_refl _))

/-- The product independent return law above is EXACTLY the genuine
single Brownian trajectory's deterministic-h future law. This
ensures the per-release estimate does not replace the true path by
an unproved independent-copy model. -/
theorem renewalReleaseLeg_actual_path_bound (x:Spatial 1)(h:ℝ≥0)(hh:h≤1){H:ℝ}(hH:0<H):
    (∫p:SpatialPath 1,laplaceDefect H ((h:ℝ≥0∞)+
      pointReturnTime x (renewalReleasePole x h p) (spatialPathShift h p)) ∂wienerMeasure 1)≤
      (h:ℝ)/H^2+(17/12:ℝ)/H:=by
  let P:=wienerMeasure 1
  let V:SpatialPath 1→StopState 1:=fun p=>actualState x p h
  let U:SpatialPath 1→StopFrame 1:=fun p=>actualFrame x p h
  let B:SpatialPath 1×SpatialPath 1→StopFrame 1:=fun v=>(V v.1,v.2)
  let φ:StopFrame 1→ℝ:=fun z=>laplaceDefect H ((h:ℝ≥0∞)+
      pointReturnTime x (z.1.2,timeMake 0) z.2)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hU:Measurable U:=(actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hB:Measurable B:=(hV.comp measurable_fst).prodMk measurable_snd
  have hφ:Measurable φ:=(laplaceDefect_measurable H).comp
    (measurable_const.add ((pointReturnTime_measurable x).comp
      ((measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd)))
  have hLaw:Measure.map U P=(Measure.map V P).prod P:=by
    have h:=deterministic_full_frame_law (wienerLaw_actual 1) x h
      (A:=univ) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ] using h
  have hProd:Measure.map B (P.prod P)=(Measure.map V P).prod P:=by
    have h:=Measure.map_prod_map P P hV (measurable_id:Measurable (id:SpatialPath 1→SpatialPath 1))
    change Measure.map (Prod.map V id) (P.prod P)=(Measure.map V P).prod P
    simpa only [Measure.map_id] using h.symm
  have hEq:(∫p,φ (U p) ∂P)=∫v,φ (B v) ∂P.prod P:=by
    rw [←integral_map hU.aemeasurable hφ.aestronglyMeasurable,
      hLaw,←hProd,integral_map hB.aemeasurable hφ.aestronglyMeasurable]
  change (∫p,φ (U p) ∂P)≤_
  rw [hEq]
  exact renewalReleaseLeg_defect_bound x h hh hH


end Caloric.Actual
