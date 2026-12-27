import Caloric.ActualJointExit
import Caloric.ActualGaussianHalf
import Mathlib.MeasureTheory.Function.L2Space

/-! Draft physical Gaussian first and second moments, and exact
stopped finite-horizon conditional moment receiver. The genuine
complete future Markov law is used to integrate the random remaining
time. No optional-stopping theorem nor interval-hitting law postulated. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def intervalDomain (a b : ℝ) : Set (SpaceTime 1) := {z|z.1 0∈Ioo a b}

theorem intervalDomain_open (a b : ℝ) : IsOpen (intervalDomain a b) :=
  isOpen_Ioo.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp continuous_fst)

theorem intervalDomain_compl_nonempty (a b : ℝ) : (intervalDomain a b)ᶜ.Nonempty := by
  refine ⟨(WithLp.toLp 2 (fun _=>a),timeMake 0),?_⟩
  simp [intervalDomain]

theorem interval_frontier_endpoints (a b : ℝ) {z : SpaceTime 1}
    (hz : z∈frontier (intervalDomain a b)) : z.1 0=a∨z.1 0=b := by
  rw [frontier,(intervalDomain_open a b).interior_eq] at hz
  have hs : closure (intervalDomain a b)⊆{z : SpaceTime 1|z.1 0∈Icc a b} :=
    closure_minimal (fun _ hw=>⟨hw.1.le,hw.2.le⟩)
      (isClosed_Icc.preimage ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp continuous_fst))
  have hh := hs hz.1
  by_contra! h
  exact hz.2 ⟨lt_of_le_of_ne hh.1 h.1.symm,lt_of_le_of_ne hh.2 h.2⟩

theorem physical_coordinate_measurable (x : Spatial 1) (t : ℝ≥0) :
    Measurable (fun p : SpatialPath 1=>(physicalPos x t p) 0) := by
  have hm : Measurable (fun p : SpatialPath 1=>p t 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp (ContinuousMap.measurable_eval t)
  have he : Measurable (fun p : SpatialPath 1=>x 0+√(2:ℝ)*p t 0) :=
    measurable_const.add (measurable_const.mul hm)
  simpa [physicalPos] using he

theorem physical_coordinate_map (x : Spatial 1) (t : ℝ≥0) :
    Measure.map (fun p : SpatialPath 1=>(physicalPos x t p) 0) (wienerMeasure 1)=
      gaussianReal (x 0) (2*t) := by
  simpa [physicalPos] using actual_wiener_coordinate_law (wienerLaw_actual 1) (0:Fin 1) (x 0) t

theorem actual_coordinate_moment_one (x : Spatial 1) (t : ℝ≥0) :
    (∫ p,(physicalPos x t p) 0 ∂wienerMeasure 1)=x 0 := by
  rw [←integral_map (physical_coordinate_measurable x t).aemeasurable measurable_id'.aestronglyMeasurable,
    physical_coordinate_map]
  exact integral_id_gaussianReal

theorem actual_coordinate_moment_two (x : Spatial 1) (t : ℝ≥0) :
    (∫ p,((physicalPos x t p) 0)^2 ∂wienerMeasure 1)=(x 0)^2+2*(t:ℝ) := by
  rw [←integral_map (physical_coordinate_measurable x t).aemeasurable
    (measurable_id'.pow_const 2).aestronglyMeasurable,physical_coordinate_map]
  have h := variance_fun_id_gaussianReal (μ:=x 0) (v:=2*t)
  have hMem : MemLp (fun u : ℝ=>u) 2 (gaussianReal (x 0) (2*t)) := memLp_id_gaussianReal 2
  rw [variance_eq_sub hMem] at h
  simp only [Pi.pow_apply,NNReal.coe_mul,NNReal.coe_ofNat] at h
  have hMean : (∫u : ℝ,u ∂gaussianReal (x 0) (2*t))=x 0 := integral_id_gaussianReal
  rw [hMean] at h
  linarith

theorem actual_coordinate_integrable (x : Spatial 1) (t : ℝ≥0) :
    Integrable (fun p=>(physicalPos x t p) 0) (wienerMeasure 1) := by
  apply (integrable_map_measure measurable_id'.aestronglyMeasurable
    (physical_coordinate_measurable x t).aemeasurable).1
  rw [physical_coordinate_map]
  exact (memLp_id_gaussianReal 1).integrable le_rfl

theorem actual_coordinate_sq_integrable (x : Spatial 1) (t : ℝ≥0) :
    Integrable (fun p=>((physicalPos x t p) 0)^2) (wienerMeasure 1) := by
  apply (integrable_map_measure (measurable_id'.pow_const 2).aestronglyMeasurable
    (physical_coordinate_measurable x t).aemeasurable).1
  rw [physical_coordinate_map]
  exact (memLp_id_gaussianReal 2).integrable_sq

def futureAtTime (t : ℝ≥0) (w : StopFrame 1) : ℝ :=
  (physicalPos w.1.2 (t-w.1.1) w.2) 0

theorem futureAtTime_measurable (t : ℝ≥0) : Measurable (futureAtTime t) := by
  have h : Continuous (fun w : StopFrame 1=>physicalPos w.1.2 (t-w.1.1) w.2) := by
    unfold physicalPos
    have he : Continuous (fun w : StopFrame 1=>w.2 (t-w.1.1)) :=
      continuous_eval.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst.fst))
    exact continuous_fst.snd.add (he.const_smul (√(2:ℝ)))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp h).measurable

theorem futureAtTime_frame (x : Spatial 1) (t s : ℝ≥0) (hs : s≤t) (p : SpatialPath 1) :
    futureAtTime t (actualFrame x p s)=(physicalPos x t p) 0 := by
  have hst : s+(t-s)=t := add_tsub_cancel_of_le hs
  unfold futureAtTime actualFrame actualState physicalPos spatialPathShift
  simp only [ContinuousMap.coe_mk,hst,smul_sub]
  have he : x+√(2:ℝ) • p s + (√(2:ℝ) • p t-√(2:ℝ) • p s)=x+√(2:ℝ) • p t := by abel
  exact congrArg (fun x : Spatial 1=>x 0) he

/-- Conditional future tests via product law on the actual strict exit
event. The test can be any measurable real function integrable at the
actual deterministic horizon; no integrability assumption on a
separate model kernel is required. -/
theorem actual_strict_exit_future_test {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime 1} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) {f : ℝ→ℝ} (hf : Measurable f)
    (hInt : Integrable (fun p=>f ((physicalPos z.1 t p) 0)) (wienerMeasure 1)) :
    (∫ p in exitBefore c Ω z t,f ((physicalPos z.1 t p) 0) ∂wienerMeasure 1)=
      ∫ p in exitBefore c Ω z t,
        (∫ q,f ((physicalPos (physicalPos z.1 (exitTime c Ω z p).toNNReal p)
          (t-(exitTime c Ω z p).toNNReal) q) 0) ∂wienerMeasure 1) ∂wienerMeasure 1 := by
  let P := wienerMeasure 1
  let A := exitBefore c Ω z t
  let R := P.restrict A
  let s (p : SpatialPath 1) := (exitTime c Ω z p).toNNReal
  let V (p : SpatialPath 1) := actualState z.1 p (s p)
  let F (p : SpatialPath 1) := actualFrame z.1 p (s p)
  let ν := Measure.map V R
  let g (w : StopFrame 1) := f (futureAtTime t w)
  have hA := exitBefore_measurable (c:=c) hΩ z t
  have hs := exitNNReal_measurable (c:=c) hΩ z
  have hV : Measurable V := (actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  have hF : Measurable F := (actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  have hg : Measurable g := hf.comp (futureAtTime_measurable t)
  have hLaw := actual_stopped_full_frame_law (c:=c) (wienerLaw_actual 1) hΩ hC hz z.1 ht
  change Measure.map F R=ν.prod P at hLaw
  have he : (fun p=>g (F p))=ᵐ[R](fun p=>f ((physicalPos z.1 t p) 0)) := by
    filter_upwards [ae_restrict_mem hA] with p hp
    have hlt : exitTime c Ω z p<(t:ℝ≥0∞) := hp
    have hfin := ne_top_of_lt hlt
    have hle : s p≤t := by
      have hh : ((s p:ℝ≥0):ℝ≥0∞)≤t := by rw [ENNReal.coe_toNNReal hfin];exact hlt.le
      exact_mod_cast hh
    change f (futureAtTime t (actualFrame z.1 p (s p)))=_
    rw [futureAtTime_frame z.1 t (s p) hle]
  have hComp : Integrable (fun p=>g (F p)) R := hInt.integrableOn.congr he.symm
  have hProd : Integrable g (ν.prod P) := by
    rw [←hLaw]
    exact (integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).2 hComp
  have hInner : Measurable (fun w : StopState 1=>∫ q,g (w,q) ∂P) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  change (∫ p,f ((physicalPos z.1 t p) 0) ∂R)=_
  rw [←integral_congr_ae he,←integral_map hF.aemeasurable hg.aestronglyMeasurable,
    hLaw,integral_prod _ hProd,integral_map hV.aemeasurable hInner.aestronglyMeasurable]
  rfl

theorem actual_strict_exit_first_moment {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime 1} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    (∫ p in exitBefore c Ω z t,(physicalPos z.1 t p) 0 ∂wienerMeasure 1)=
      ∫ p in exitBefore c Ω z t,(physicalPos z.1 (exitTime c Ω z p).toNNReal p) 0 ∂wienerMeasure 1 := by
  rw [actual_strict_exit_future_test hΩ hC hz ht measurable_id' (actual_coordinate_integrable z.1 t)]
  simp_rw [actual_coordinate_moment_one]

theorem actual_strict_exit_second_moment {c : Clock} {Ω : Set (SpaceTime 1)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime 1} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    (∫ p in exitBefore c Ω z t,((physicalPos z.1 t p) 0)^2 ∂wienerMeasure 1)=
      ∫ p in exitBefore c Ω z t,
        ((physicalPos z.1 (exitTime c Ω z p).toNNReal p) 0)^2+
          2*((t-(exitTime c Ω z p).toNNReal:ℝ≥0):ℝ) ∂wienerMeasure 1 := by
  rw [actual_strict_exit_future_test hΩ hC hz ht (measurable_id'.pow_const 2)
    (actual_coordinate_sq_integrable z.1 t)]
  simp_rw [actual_coordinate_moment_two]

end Caloric.Actual
