import Caloric.ActualRenewalStaticBaseRay
import Caloric.ActualHeatKernel
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Source §8 actual normalized entrance w(y)=Z⁻¹ g₁(y)
min(1,dist(y,C)²), on the true one-dimensional spatial Haar
reference. The normalizer >1/12 uses the actual length-one
right-hand interval, not a lower bound on a Gaussian tail
outside the carrier. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

def allPoleEntranceRaw (C:Set (Spatial 1))(x:Spatial 1):ℝ≥0∞:=
  ENNReal.ofReal (heatKernel x 1*min 1 ((infDist x C)^2))

theorem allPoleEntranceRaw_measurable (C:Set (Spatial 1)):Measurable (allPoleEntranceRaw C):=by
  have hG:Measurable (fun x:Spatial 1=>heatKernel x 1):=heatKernel_measurable.comp (measurable_id.prodMk measurable_const)
  have hD:Measurable (fun x:Spatial 1=>infDist x C):=(continuous_infDist_pt (s:=C)).measurable
  exact ENNReal.measurable_ofReal.comp (hG.mul (measurable_const.min (hD.pow_const 2)))

theorem allPoleEntranceRaw_le_heat (C:Set (Spatial 1))(x:Spatial 1):
    allPoleEntranceRaw C x≤ENNReal.ofReal (heatKernel x 1):=
  ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (heatKernel_nonneg _ _) (min_le_left _ _))

def allPoleEntranceZ (C:Set (Spatial 1)):ℝ≥0∞:=
  ∫⁻x,allPoleEntranceRaw C x∂volume

theorem allPoleEntranceZ_le_one (C:Set (Spatial 1)):allPoleEntranceZ C≤1:=by
  exact (lintegral_mono (allPoleEntranceRaw_le_heat C)).trans_eq (heatKernel_lintegral_one (n:=1) (t:=1) (by norm_num))

theorem allPoleEntranceRaw_mem_zero (C:Set (Spatial 1)){x:Spatial 1}(hx:x∈C):
    allPoleEntranceRaw C x=0:=by simp [allPoleEntranceRaw,infDist_zero_of_mem hx]

theorem allPoleEntranceRaw_pos {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    {x:Spatial 1}(hx:x∉C):0<allPoleEntranceRaw C x:=by
  have hD:0 < infDist x C:=((infDist_pos_iff_notMem_closure hCn).1 (by simpa [hC.closure_eq] using hx))
  exact ENNReal.ofReal_pos.mpr (mul_pos (heatKernel_pos x (by norm_num)) (lt_min one_pos (sq_pos_of_pos hD)))

theorem allPoleHeatOne_right_interval_lower (x:Spatial 1)(hx:‖x‖≤2):
    1/(Real.sqrt (4*π)*Real.exp 1)≤heatKernel x 1:=by
  have hP:0<4*π:=by positivity
  have hS:0<√(4*π):=sqrt_pos.2 hP
  have hSq:‖x‖^2/(4:ℝ)≤1:=by nlinarith [norm_nonneg x,mul_nonneg (sub_nonneg.mpr hx) (by positivity:0≤‖x‖+2)]
  have he:heatKernel x 1=1/(√(4*π)*Real.exp (‖x‖^2/4)):=by
    unfold heatKernel
    rw [if_pos (by norm_num:0<(1:ℝ))]
    simp only [mul_one,show -((1:ℕ):ℝ)/2=-(1/2:ℝ) by norm_num,
      Real.rpow_neg hP.le,←Real.sqrt_eq_rpow,neg_div,Real.exp_neg]
    ring
  rw [he]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hSq) hS.le

theorem allPoleHeatOne_interval_constant_gt:
    1/12<1/(Real.sqrt (4*π)*Real.exp 1):=by
  have hS:√(4*π)<4:=by
    apply (sqrt_lt (by positivity) (by norm_num)).2
    linarith [Real.pi_lt_four]
  have hE:Real.exp 1<3:=by linarith [Real.exp_one_lt_d9]
  have hD:0<√(4*π)*Real.exp 1:=by positivity
  apply one_div_lt_one_div_of_lt hD
  exact (mul_lt_mul_of_pos_right hS (Real.exp_pos _)).trans (by nlinarith)

theorem allPoleEntranceZ_lower {C:Set (Spatial 1)}(hCn:C.Nonempty)
    (hLeft:∀x∈C,x 0≤0):ENNReal.ofReal (1/12)<allPoleEntranceZ C:=by
  let P:Spatial 1→ℝ:=fun x=>x 0
  have hP:MeasurePreserving P volume volume:=
    spatialOneScalarEquiv_preserving
  let B:Set (Spatial 1):=P⁻¹' Ioo 1 2
  have hB:MeasurableSet B:=hP.measurable measurableSet_Ioo
  have hVol:volume B=1:=by
    calc
      _=Measure.map P volume (Ioo 1 2):=(Measure.map_apply hP.measurable measurableSet_Ioo).symm
      _=_:=by rw [hP.map_eq,Real.volume_Ioo];norm_num
  let b:ℝ≥0∞:=ENNReal.ofReal (1/(Real.sqrt (4*π)*Real.exp 1))
  have hLB:∀x∈B,b≤allPoleEntranceRaw C x:=by
    intro x hx
    have hx1:1<x 0:=hx.1
    have hx2:x 0<2:=hx.2
    have hD:1 ≤ infDist x C:=by
      apply (le_infDist hCn).2
      intro y hy
      rw [scalar_space_one_dist,abs_of_nonneg (by linarith [hLeft y hy])]
      linarith [hLeft y hy]
    have hS:1≤(infDist x C)^2:=by nlinarith [sq_nonneg (infDist x C-1)]
    have hn:‖x‖≤2:=by rw [←dist_zero_right,scalar_space_one_dist];simp [abs_of_pos (zero_lt_one.trans hx1),hx2.le]
    unfold allPoleEntranceRaw
    rw [min_eq_left hS,mul_one]
    exact ENNReal.ofReal_le_ofReal (allPoleHeatOne_right_interval_lower x hn)
  have hInt:(∫⁻x in B,b∂volume)≤allPoleEntranceZ C:=by
    rw [←lintegral_indicator hB]
    apply lintegral_mono
    intro x
    by_cases hx:x∈B
    · simpa only [indicator_of_mem hx] using hLB x hx
    · simp [indicator_of_notMem hx]
  rw [lintegral_const,Measure.restrict_apply_univ,hVol,mul_one] at hInt
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 allPoleHeatOne_interval_constant_gt).trans_le hInt

def allPoleEntranceWeight (C:Set (Spatial 1))(x:Spatial 1):ℝ≥0∞:=
  (allPoleEntranceZ C)⁻¹*allPoleEntranceRaw C x

theorem allPoleEntranceWeight_measurable (C:Set (Spatial 1)):Measurable (allPoleEntranceWeight C):=
  measurable_const.mul (allPoleEntranceRaw_measurable C)

theorem allPoleEntranceWeight_mass {C:Set (Spatial 1)}(hCn:C.Nonempty)(hLeft:∀x∈C,x 0≤0):
    (∫⁻x,allPoleEntranceWeight C x∂volume)=1:=by
  have hZ0:(allPoleEntranceZ C)≠0:=ne_of_gt ((by norm_num:0<ENNReal.ofReal (1/12:ℝ)).trans (allPoleEntranceZ_lower hCn hLeft))
  have hZF:(allPoleEntranceZ C)≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (allPoleEntranceZ_le_one C)
  unfold allPoleEntranceWeight
  rw [lintegral_const_mul _ (allPoleEntranceRaw_measurable C)]
  change (allPoleEntranceZ C)⁻¹*allPoleEntranceZ C=1
  exact ENNReal.inv_mul_cancel hZ0 hZF

def allPoleEntranceLaw (C:Set (Spatial 1)):Measure (SpaceTime 1):=
  Measure.map (fun x:Spatial 1=>(x,timeMake 0)) ((volume:Measure (Spatial 1)).withDensity (allPoleEntranceWeight C))

theorem allPoleEntranceLaw_mass {C:Set (Spatial 1)}(hCn:C.Nonempty)(hLeft:∀x∈C,x 0≤0):
    allPoleEntranceLaw C univ=1:=by
  unfold allPoleEntranceLaw
  have hMap:Measurable (fun x:Spatial 1=>(x,timeMake 0)):=measurable_id.prodMk measurable_const
  rw [Measure.map_apply hMap MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact allPoleEntranceWeight_mass hCn hLeft

theorem allPoleEntranceLaw_probability {C:Set (Spatial 1)}(hCn:C.Nonempty)(hLeft:∀x∈C,x 0≤0):
    IsProbabilityMeasure (allPoleEntranceLaw C):=⟨allPoleEntranceLaw_mass hCn hLeft⟩

theorem allPoleEntranceWeight_pos {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    {x:Spatial 1}(hx:x∉C):0<allPoleEntranceWeight C x:=by
  unfold allPoleEntranceWeight
  exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr
    (ne_top_of_le_ne_top ENNReal.one_ne_top (allPoleEntranceZ_le_one C)),allPoleEntranceRaw_pos hC hCn hx⟩

end Caloric.Actual
