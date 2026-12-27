import Caloric.ActualEllipticExhaustion
import Caloric.ActualIntervalMoments
import Mathlib.Analysis.Convex.Integral

/-! Actual first moment of every coordinate stopped at the genuine
bounded-domain first exit; generalization of the already checked
one-dimensional interval-stop argument. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 2200000

theorem ellipticPhysical_coordinate_measurable {n:ℕ}(i:Fin n)(x : Spatial n) (t : ℝ≥0) :
    Measurable (fun p : SpatialPath n=>(physicalPos x t p) i) := by
  have hm : Measurable (fun p : SpatialPath n=>p t i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  have he : Measurable (fun p : SpatialPath n=>x i+√(2:ℝ)*p t i) :=
    measurable_const.add (measurable_const.mul hm)
  simpa [physicalPos] using he

theorem ellipticPhysical_coordinate_map {n:ℕ}(i:Fin n)(x : Spatial n) (t : ℝ≥0) :
    Measure.map (fun p : SpatialPath n=>(physicalPos x t p) i) (wienerMeasure n)=
      gaussianReal (x i) (2*t) := by
  simpa [physicalPos] using actual_wiener_coordinate_law (wienerLaw_actual n) i (x i) t

theorem ellipticPhysical_coordinate_mean {n:ℕ}(i:Fin n)(x : Spatial n) (t : ℝ≥0) :
    (∫ p,(physicalPos x t p) i ∂wienerMeasure n)=x i := by
  rw [←integral_map (ellipticPhysical_coordinate_measurable i x t).aemeasurable measurable_id'.aestronglyMeasurable,
    ellipticPhysical_coordinate_map i]
  exact integral_id_gaussianReal

theorem ellipticPhysical_coordinate_integrable {n:ℕ}(i:Fin n)(x : Spatial n) (t : ℝ≥0) :
    Integrable (fun p=>(physicalPos x t p) i) (wienerMeasure n) := by
  apply (integrable_map_measure measurable_id'.aestronglyMeasurable
    (ellipticPhysical_coordinate_measurable i x t).aemeasurable).1
  rw [ellipticPhysical_coordinate_map i]
  exact (memLp_id_gaussianReal 1).integrable le_rfl

def ellipticFutureAtTime {n:ℕ}(i:Fin n)(t : ℝ≥0) (w : StopFrame n) : ℝ :=
  (physicalPos w.1.2 (t-w.1.1) w.2) i

theorem ellipticFutureAtTime_measurable {n:ℕ}(i:Fin n)(t : ℝ≥0) : Measurable (ellipticFutureAtTime i t) := by
  have h : Continuous (fun w : StopFrame n=>physicalPos w.1.2 (t-w.1.1) w.2) := by
    unfold physicalPos
    have he : Continuous (fun w : StopFrame n=>w.2 (t-w.1.1)) :=
      continuous_eval.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst.fst))
    exact continuous_fst.snd.add (he.const_smul (√(2:ℝ)))
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).comp h).measurable

theorem ellipticFutureAtTime_frame {n:ℕ}(i:Fin n)(x : Spatial n) (t s : ℝ≥0) (hs : s≤t) (p : SpatialPath n) :
    ellipticFutureAtTime i t (actualFrame x p s)=(physicalPos x t p) i := by
  have hst : s+(t-s)=t := add_tsub_cancel_of_le hs
  unfold ellipticFutureAtTime actualFrame actualState physicalPos spatialPathShift
  simp only [ContinuousMap.coe_mk,hst,smul_sub]
  have he : x+√(2:ℝ) • p s + (√(2:ℝ) • p t-√(2:ℝ) • p s)=x+√(2:ℝ) • p t := by abel
  exact congrArg (fun x : Spatial n=>x i) he

theorem elliptic_strict_exit_future_test {n:ℕ}(i:Fin n){c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) {f : ℝ→ℝ} (hf : Measurable f)
    (hInt : Integrable (fun p=>f ((physicalPos z.1 t p) i)) (wienerMeasure n)) :
    (∫ p in exitBefore c Ω z t,f ((physicalPos z.1 t p) i) ∂wienerMeasure n)=
      ∫ p in exitBefore c Ω z t,
        (∫ q,f ((physicalPos (physicalPos z.1 (exitTime c Ω z p).toNNReal p)
          (t-(exitTime c Ω z p).toNNReal) q) i) ∂wienerMeasure n) ∂wienerMeasure n := by
  let P := wienerMeasure n
  let A := exitBefore c Ω z t
  let R := P.restrict A
  let s (p : SpatialPath n) := (exitTime c Ω z p).toNNReal
  let V (p : SpatialPath n) := actualState z.1 p (s p)
  let F (p : SpatialPath n) := actualFrame z.1 p (s p)
  let ν := Measure.map V R
  let g (w : StopFrame n) := f (ellipticFutureAtTime i t w)
  have hA := exitBefore_measurable (c:=c) hΩ z t
  have hs := exitNNReal_measurable (c:=c) hΩ z
  have hV : Measurable V := (actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  have hF : Measurable F := (actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk hs)
  have hg : Measurable g := hf.comp (ellipticFutureAtTime_measurable i t)
  have hLaw := actual_stopped_full_frame_law (c:=c) (wienerLaw_actual n) hΩ hC hz z.1 ht
  change Measure.map F R=ν.prod P at hLaw
  have he : (fun p=>g (F p))=ᵐ[R](fun p=>f ((physicalPos z.1 t p) i)) := by
    filter_upwards [ae_restrict_mem hA] with p hp
    have hlt : exitTime c Ω z p<(t:ℝ≥0∞) := hp
    have hfin := ne_top_of_lt hlt
    have hle : s p≤t := by
      have hh : ((s p:ℝ≥0):ℝ≥0∞)≤t := by rw [ENNReal.coe_toNNReal hfin];exact hlt.le
      exact_mod_cast hh
    change f (ellipticFutureAtTime i t (actualFrame z.1 p (s p)))=_
    rw [ellipticFutureAtTime_frame i z.1 t (s p) hle]
  have hComp : Integrable (fun p=>g (F p)) R := hInt.integrableOn.congr he.symm
  have hProd : Integrable g (ν.prod P) := by
    rw [←hLaw]
    exact (integrable_map_measure hg.aestronglyMeasurable hF.aemeasurable).2 hComp
  have hInner : Measurable (fun w : StopState n=>∫ q,g (w,q) ∂P) :=
    hg.stronglyMeasurable.integral_prod_right'.measurable
  change (∫ p,f ((physicalPos z.1 t p) i) ∂R)=_
  rw [←integral_congr_ae he,←integral_map hF.aemeasurable hg.aestronglyMeasurable,
    hLaw,integral_prod _ hProd,integral_map hV.aemeasurable hInner.aestronglyMeasurable]
  rfl

theorem elliptic_strict_exit_coordinate_mean {n:ℕ}(i:Fin n){c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hC : Ωᶜ.Nonempty) {z : SpaceTime n} (hz : z∈Ω)
    {t : ℝ≥0} (ht : 0<t) :
    (∫ p in exitBefore c Ω z t,(physicalPos z.1 t p) i ∂wienerMeasure n)=
      ∫ p in exitBefore c Ω z t,(physicalPos z.1 (exitTime c Ω z p).toNNReal p) i ∂wienerMeasure n := by
  rw [elliptic_strict_exit_future_test i hΩ hC hz ht measurable_id' (ellipticPhysical_coordinate_integrable i z.1 t)]
  simp_rw [ellipticPhysical_coordinate_mean i]

def ellipticCappedPosition {n:ℕ}(D:Set (Spatial n))(x:Spatial n)(t:ℝ≥0)(p:SpatialPath n):
    Spatial n:=physicalPos x (cappedExitTime .forward (harmonicCylinder D) (harmonicPole x) p t) p

theorem ellipticCappedPosition_measurable {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (x:Spatial n)(t:ℝ≥0):Measurable (ellipticCappedPosition D x t):=by
  have h:Measurable (fun p:SpatialPath n=>actualState x p
    (cappedExitTime .forward (harmonicCylinder D) (harmonicPole x) p t)):=
    (actualState_joint_continuous x).measurable.comp (measurable_id.prodMk
      (cappedExitTime_measurable (harmonicCylinder_open hD) (harmonicPole x) t))
  exact measurable_snd.comp h

theorem ellipticCappedPosition_mem_closure {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    {x:Spatial n}(hx:x∈D)(t:ℝ≥0){p:SpatialPath n}(hp:p 0=0):
    ellipticCappedPosition D x t p∈closure D:=by
  let τ:=harmonicExitTime D x p
  by_cases h:τ≤(t:ℝ≥0∞)
  · have hfin:=ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hE:ellipticCappedPosition D x t p=harmonicExitPoint D x p:=by
      unfold ellipticCappedPosition cappedExitTime
      change physicalPos x (min τ (t:ℝ≥0∞)).toNNReal p=harmonicExitPoint D x p
      rw [min_eq_left h,harmonicExitPoint_formula]
      rfl
    rw [hE]
    exact frontier_subset_closure (ellipticExitPoint_frontier hD hx hp hfin)
  · have hE:ellipticCappedPosition D x t p=physicalPos x t p:=by
      unfold ellipticCappedPosition cappedExitTime
      change physicalPos x (min τ (t:ℝ≥0∞)).toNNReal p=physicalPos x t p
      rw [min_eq_right (le_of_not_ge h),ENNReal.toNNReal_coe]
    rw [hE]
    exact subset_closure (harmonic_before_exit hD (lt_of_not_ge h))

theorem ellipticCappedPosition_coordinate_integrable {n:ℕ}(i:Fin n)
    {D:Set (Spatial n)}(hD:IsOpen D)(hB:Bornology.IsBounded D)
    {x:Spatial n}(hx:x∈D)(t:ℝ≥0):
    Integrable (fun p=>(ellipticCappedPosition D x t p) i) (wienerMeasure n):=by
  obtain ⟨R,hR,hRB⟩:=hB.closure.exists_pos_norm_lt
  apply Integrable.of_bound ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
    (ellipticCappedPosition_measurable hD x t)).aestronglyMeasurable R
  filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
  exact (PiLp.norm_apply_le (p:=2) (ellipticCappedPosition D x t p) i).trans
    (hRB _ (ellipticCappedPosition_mem_closure hD hx t hp)).le

theorem ellipticCappedPosition_coordinate_mean {n:ℕ}(i:Fin n)
    {D:Set (Spatial n)}(hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)
    {x:Spatial n}(hx:x∈D){t:ℝ≥0}(ht:0<t):
    (∫p,(ellipticCappedPosition D x t p) i∂wienerMeasure n)=x i:=by
  let Ω:=harmonicCylinder D
  let z:=harmonicPole x
  let P:=wienerMeasure n
  let A:=exitBefore .forward Ω z t
  let X(p:SpatialPath n):ℝ:=(physicalPos x t p) i
  let Y(p:SpatialPath n):ℝ:=(ellipticCappedPosition D x t p) i
  have hA:=exitBefore_measurable (c:=.forward) (harmonicCylinder_open hD) z t
  have hX:=ellipticPhysical_coordinate_integrable i x t
  have hY:=ellipticCappedPosition_coordinate_integrable i hD hB hx t
  have hSame:(∫p in Aᶜ,X p∂P)=∫p in Aᶜ,Y p∂P:=by
    apply setIntegral_congr_fun hA.compl
    intro p hp
    have hp':¬exitTime .forward Ω z p<(t:ℝ≥0∞):=hp
    have he:cappedExitTime .forward Ω z p t=t:=by
      rw [cappedExitTime,min_eq_right (le_of_not_gt hp'),ENNReal.toNNReal_coe]
    simp [X,Y,ellipticCappedPosition,Ω,z,he]
  have hExit:(∫p in A,X p∂P)=∫p in A,Y p∂P:=by
    change (∫p in exitBefore .forward (harmonicCylinder D) z t,
      (physicalPos z.1 t p) i∂wienerMeasure n)=_
    rw [elliptic_strict_exit_coordinate_mean i (c:=.forward) (harmonicCylinder_open hD)
      (ellipticCylinder_compl_nonempty hC) (z:=z) hx ht]
    apply setIntegral_congr_fun hA
    intro p hp
    have hp':exitTime .forward Ω z p<(t:ℝ≥0∞):=hp
    have he:cappedExitTime .forward Ω z p t=(exitTime .forward Ω z p).toNNReal:=by
      rw [cappedExitTime,min_eq_left hp'.le]
    change (physicalPos x (exitTime .forward Ω z p).toNNReal p) i=
      (physicalPos x (cappedExitTime .forward Ω z p t) p) i
    rw [he]
  change (∫p,Y p∂P)=_
  rw [←integral_add_compl hA hY,←hExit,←hSame,integral_add_compl hA hX]
  exact ellipticPhysical_coordinate_mean i x t

theorem ellipticExit_coordinate_mean {n:ℕ}(hn:0<n)(i:Fin n)
    {D:Set (Spatial n)}(hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)
    {x:Spatial n}(hx:x∈D):
    (∫y:Spatial n,y i∂harmonicMeasure D x)=x i:=by
  let P:=wienerMeasure n
  let F(j:ℕ)(p:SpatialPath n):ℝ:=(ellipticCappedPosition D x (j+1:ℝ≥0) p) i
  let G(p:SpatialPath n):ℝ:=harmonicExitPoint D x p i
  obtain ⟨R,hR,hRB⟩:=hB.closure.exists_pos_norm_lt
  have hLim:Tendsto (fun j=>∫p,F j p∂P) atTop (𝓝 (∫p,G p∂P)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>R)
    · intro j
      exact ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
        (ellipticCappedPosition_measurable hD x _)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      exact (PiLp.norm_apply_le (p:=2) _ i).trans
        (hRB _ (ellipticCappedPosition_mem_closure hD hx _ hp)).le
    · filter_upwards [ellipticExitTime_finite_all hn hD hB x] with p hp
      let τ:ℝ≥0:=(harmonicExitTime D x p).toNNReal
      obtain ⟨N,hN⟩:=exists_nat_gt τ
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop N] with j hj
      have hJ:τ≤(j+1:ℝ≥0):=hN.le.trans (by exact_mod_cast Nat.le_succ_of_le hj)
      have hT:harmonicExitTime D x p≤(j+1:ℝ≥0∞):=by
        rw [←ENNReal.coe_toNNReal hp]
        exact_mod_cast hJ
      unfold harmonicExitTime at hT
      simp [F,G,ellipticCappedPosition,cappedExitTime,harmonicExitTime,harmonicExitPoint_formula,
        min_eq_left hT,physicalPos]
  have hConst:(fun j=>∫p,F j p∂P)=(fun _=>x i):=by
    funext j
    exact ellipticCappedPosition_coordinate_mean i hD hC hB hx (by positivity)
  rw [hConst] at hLim
  have he:=tendsto_nhds_unique hLim tendsto_const_nhds
  rw [harmonicMeasure,Measure.restrict_eq_self_of_ae_mem (ellipticExitTime_finite_all hn hD hB x),
    integral_map (harmonicExitPoint_measurable hD x).aemeasurable
      (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.aestronglyMeasurable]
  exact he

theorem ellipticExit_barycenter {n:ℕ}(hn:0<n)
    {D:Set (Spatial n)}(hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)
    {x:Spatial n}(hx:x∈D):(∫y:Spatial n,y∂harmonicMeasure D x)=x:=by
  letI:=ellipticMeasure_probability_all hn hD hB x
  obtain ⟨R,hR,hRB⟩:=hB.closure.exists_pos_norm_lt
  have hAe:∀ᵐy∂harmonicMeasure D x,y∈frontier D:=ae_iff.mpr
    (ellipticMeasure_frontier_full hD hx)
  have hI:Integrable (fun y:Spatial n=>y) (harmonicMeasure D x):=by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable R
    filter_upwards [hAe] with y hy
    exact (hRB y (frontier_subset_closure hy)).le
  ext i
  let L:Spatial n→L[ℝ]ℝ:=PiLp.proj 2 (fun _ : Fin n=>ℝ) i
  change L (∫y:Spatial n,y∂harmonicMeasure D x)=x i
  rw [←L.integral_comp_comm hI]
  exact ellipticExit_coordinate_mean hn i hD hC hB hx

theorem ellipticExit_convex_Jensen {n:ℕ}(hn:0<n)
    {D K:Set (Spatial n)}(hD:IsOpen D)(hC:Dᶜ.Nonempty)(hB:Bornology.IsBounded D)
    (hK:IsClosed K)(hSub:closure D⊆K)(f:Spatial n→ᵇℝ)(hf:ConvexOn ℝ K f)
    {x:Spatial n}(hx:x∈D):f x≤∫y,f y∂harmonicMeasure D x:=by
  letI:=ellipticMeasure_probability_all hn hD hB x
  obtain ⟨R,hR,hRB⟩:=hB.closure.exists_pos_norm_lt
  have hAe:∀ᵐy∂harmonicMeasure D x,y∈frontier D:=ae_iff.mpr (ellipticMeasure_frontier_full hD hx)
  have hI:Integrable (fun y:Spatial n=>y) (harmonicMeasure D x):=by
    apply Integrable.of_bound measurable_id.aestronglyMeasurable R
    filter_upwards [hAe] with y hy
    exact (hRB y (frontier_subset_closure hy)).le
  have hF:Integrable (fun y=>f y) (harmonicMeasure D x):=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun _=>f.norm_coe_le_norm _)
  have H:=hf.map_integral_le f.continuous.continuousOn hK
    (hAe.mono fun y hy=>hSub (frontier_subset_closure hy)) hI hF
  simpa [ellipticExit_barycenter hn hD hC hB hx] using H

#print axioms elliptic_strict_exit_coordinate_mean
#print axioms ellipticExit_coordinate_mean
#print axioms ellipticExit_barycenter
#print axioms ellipticExit_convex_Jensen
end Caloric.Actual
