import Caloric.ActualOrdinaryDifferential
import Caloric.ActualHeatTraceLimit

/-! True homogeneous heat equation for positive lags, localized by
a smooth switch away from the pole. Derived directly from the
verified spatial/time Gaussian derivative formulas. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory

def physicalKernel {n : ℕ} (z : OrdinaryST n) := heatKernel z.1 z.2

def truncatedPhysicalHeat {n : ℕ} (ε : ℝ) (z : OrdinaryST n) :=
  positiveTimeCut (ε/3) z.2 * physicalKernel z

theorem physicalKernel_contDiffAt {n : ℕ} {z : OrdinaryST n} (ht : 0<z.2) :
    ContDiffAt ℝ 2 physicalKernel z := by
  let f (w : OrdinaryST n) :=
    (4*π*w.2)^(-(n:ℝ)/2)*exp (-‖w.1‖^2/(4*w.2))
  have hbase : ContDiffAt ℝ 2 (fun w : OrdinaryST n=>4*π*w.2) z := by fun_prop
  have hpow := hbase.rpow_const_of_ne (p:=(-(n:ℝ)/2)) (by positivity : 4*π*z.2≠0)
  have hn : ContDiffAt ℝ 2 (fun w : OrdinaryST n=>-‖w.1‖^2) z :=
    (((contDiff_norm_sq ℝ).comp contDiff_fst).neg : ContDiff ℝ 2 (fun w : OrdinaryST n=>-‖w.1‖^2)).contDiffAt
  have hden : ContDiffAt ℝ 2 (fun w : OrdinaryST n=>4*w.2) z := by fun_prop
  have hex := (hn.div hden (by positivity : 4*z.2≠0)).exp
  have hf : ContDiffAt ℝ 2 f z := hpow.mul hex
  apply hf.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually_const_lt ht] with w hw
  simp [physicalKernel,heatKernel,f,hw]

theorem truncatedPhysicalHeat_contDiff {n : ℕ} {ε : ℝ} (hε : 0<ε) :
    ContDiff ℝ 2 (@truncatedPhysicalHeat n ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hχ : ContDiff ℝ 2 (fun w : OrdinaryST n=>positiveTimeCut (ε/3) w.2) :=
    (positiveTimeCut_contDiff.of_le (by norm_num)).comp contDiff_snd
  by_cases ht:0<z.2
  · exact hχ.contDiffAt.mul (physicalKernel_contDiffAt ht)
  · have he : truncatedPhysicalHeat ε=ᶠ[𝓝 z](fun _ : OrdinaryST n=>0) := by
      have h : z.2<ε/3 := by linarith [le_of_not_gt ht]
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const h] with w hw
      simp [truncatedPhysicalHeat,positiveTimeCut_zero (by positivity : 0<ε/3) hw.le]
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq he

theorem truncatedPhysicalHeat_eventually_eq {n : ℕ} {ε : ℝ} (hε : 0<ε)
    {z : OrdinaryST n} (ht : 2*(ε/3)<z.2) :
    truncatedPhysicalHeat ε=ᶠ[𝓝 z] physicalKernel := by
  filter_upwards [continuous_snd.continuousAt.eventually_const_lt ht] with w hw
  simp [truncatedPhysicalHeat,positiveTimeCut_one (by positivity : 0<ε/3) hw.le]

theorem ordinaryPartial_line_eq {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) (e : OrdinaryST n) :
    ordinaryPartial e v z=deriv (fun u : ℝ=>v (z+u • e)) 0 := by
  have hline := ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
  have hline' : HasDerivAt (fun u : ℝ=>z+u • e) e 0 := by simpa using hline
  have hV : HasFDerivAt v (fderiv ℝ v z) ((fun u : ℝ=>z+u • e) 0) := by simpa using hv.hasFDerivAt
  have h := hV.comp_hasDerivAt 0 hline'
  exact h.deriv.symm

theorem physicalKernel_spatial_partial {n : ℕ} (x e : Spatial n) {t : ℝ} (ht : 0<t) :
    ordinaryPartial (e,0) physicalKernel (x,t)=
      -heatKernel x t/(2*t)*⟪x,e⟫_ℝ := by
  rw [ordinaryPartial_line_eq ((physicalKernel_contDiffAt ht).differentiableAt (by norm_num))]
  simpa [physicalKernel] using heatKernel_line_deriv x e ht 0

theorem physicalKernel_temporal_partial {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    ordinaryPartial (physTimeDir n) physicalKernel (x,t)=
      heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2)) := by
  rw [ordinaryPartial_line_eq ((physicalKernel_contDiffAt ht).differentiableAt (by norm_num))]
  have h₁ : HasDerivAt (fun u=>heatKernel x u)
      (heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2))) ((fun u : ℝ=>t+u) 0) := by
    simpa using heatKernel_time_hasDerivAt x ht
  have h := h₁.comp 0 ((hasDerivAt_id (0:ℝ)).const_add t)
  simpa [physicalKernel,physTimeDir,Function.comp_def] using h.deriv

theorem truncatedPhysicalHeat_spatialSecond {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (x e : Spatial n) {t : ℝ} (ht : 2*(ε/3)<t) :
    ordinarySecond (e,0) (truncatedPhysicalHeat ε) (x,t)=
      heatKernel x t*(⟪x,e⟫_ℝ^2/(4*t^2)-‖e‖^2/(2*t)) := by
  let w := @truncatedPhysicalHeat n ε
  have hw := truncatedPhysicalHeat_contDiff (n:=n) hε
  have ht0 : 0<t := by linarith
  unfold ordinarySecond
  rw [ordinaryPartial_line_eq ((ordinaryPartial_contDiff (e,0) hw).differentiable (by norm_num) (x,t))]
  have he (u : ℝ) : ordinaryPartial (e,0) w ((x,t)+u • (e,0))=
      -heatKernel (x+u • e) t/(2*t)*⟪x+u • e,e⟫_ℝ := by
    have h := ordinaryPartial_local_eq (truncatedPhysicalHeat_eventually_eq hε
      (z:=(x+u • e,t)) ht) (e,0)
    simpa [w] using h.trans (physicalKernel_spatial_partial (x+u • e) e ht0)
  rw [funext he]
  simpa using (heatKernel_lineFirst_hasDerivAt x e ht0 0).deriv

theorem truncatedPhysicalHeat_classical {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (z : OrdinaryST n) (ht : 2*(ε/3)<z.2) :
    physDefect (truncatedPhysicalHeat ε) z=0 := by
  rcases z with ⟨x,t⟩
  have ht0 : 0<t := by linarith
  unfold physDefect physLap physSpaceDir
  simp_rw [truncatedPhysicalHeat_spatialSecond hε x _ ht]
  rw [ordinaryPartial_local_eq (truncatedPhysicalHeat_eventually_eq hε (z:=(x,t)) ht),
    physicalKernel_temporal_partial x ht0]
  simp_rw [EuclideanSpace.inner_basisFun_real,(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one,one_pow,
    ←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hsum : (∑ i : Fin n,(x i)^2)=‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  rw [hsum,Fintype.card_fin]
  ring

end Caloric.Actual
