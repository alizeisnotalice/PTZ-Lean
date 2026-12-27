import Caloric.ActualEllipticExitCore
import Caloric.ActualHarmonicDisk
import Caloric.ActualAnchorScale
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual spatial Brownian exit from the *center* of any planar
disk is normalized Lebesgue angle measure. Uses actual rotational and
Wiener scaling laws; no assumption of a Poisson kernel. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Complex Real

theorem ellipticUnitComplex_probability:IsProbabilityMeasure diskExitComplex:=by
  letI:IsProbabilityMeasure (unitBallExit 2):=
    harmonicMeasure_probability_of_bounded (by norm_num) isOpen_ball isBounded_ball
      (show (0:Spatial 2)∈ball 0 1 by simp)
  unfold diskExitComplex
  exact (Measure.isProbabilityMeasure_map_iff diskCoordinate.continuous.measurable.aemeasurable).mpr inferInstance

theorem ellipticUnitCircle_integral (f:ℂ→ᵇℝ):
    (∫z,f z∂diskExitComplex)=Real.circleAverage f 0 1:=by
  letI:=ellipticUnitComplex_probability
  let ν:Measure ℝ:=volume.restrict (Ioc 0 (2*Real.pi))
  letI:IsFiniteMeasure ν:=⟨by
    rw [show ν=volume.restrict (Ioc 0 (2*Real.pi)) from rfl,Measure.restrict_apply_univ,
      Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  let F:ℝ × ℂ→ℝ:=fun w=>f ((Circle.exp w.1:ℂ)*w.2)
  have hF:Measurable F:=f.continuous.measurable.comp
    (((Circle.measurable_coe.comp (Circle.exp.continuous.measurable.comp measurable_fst))).mul measurable_snd)
  have hInt:Integrable F (ν.prod diskExitComplex):=Integrable.of_bound
    hF.aestronglyMeasurable ‖f‖ (ae_of_all _ fun _=>f.norm_coe_le_norm _)
  have hTheta (θ:ℝ):(∫z,F (θ,z)∂diskExitComplex)=∫z,f z∂diskExitComplex:=by
    calc
      _=∫z,f z∂Measure.map (rotation (Circle.exp θ)) diskExitComplex:=by
        rw [integral_map (rotation (Circle.exp θ)).continuous.measurable.aemeasurable
          f.continuous.measurable.aestronglyMeasurable]
        simp only [F,rotation_apply]
      _=_:=by rw [diskExitComplex_rotation]
  have hZ:∀ᵐz∂diskExitComplex,
      (∫θ,F (θ,z)∂ν)=∫θ in 0..(2*Real.pi),f (circleMap 0 1 θ):=by
    have hSup:∀ᵐz∂diskExitComplex,z∈sphere 0 1:=ae_iff.mpr diskExitComplex_full_sphere
    filter_upwards [hSup] with z hz
    have hNorm:‖z‖=1:=by simpa [mem_sphere,dist_zero_right] using hz
    have hExp:Complex.exp (Complex.arg z*Complex.I)=z:=by
      simpa [hNorm] using norm_mul_exp_arg_mul_I z
    have hEq (θ:ℝ):F (θ,z)=f (circleMap 0 1 (θ+Complex.arg z)):=by
      change f ((Circle.exp θ:ℂ)*z)=_
      rw [Circle.coe_exp,circleMap_zero,Complex.ofReal_one,one_mul,
        Complex.ofReal_add,add_mul,Complex.exp_add,hExp]
    simp_rw [hEq]
    rw [show (∫θ,f (circleMap 0 1 (θ+Complex.arg z))∂ν)=
        ∫θ in 0..(2*Real.pi),f (circleMap 0 1 (θ+Complex.arg z)) from by
          rw [intervalIntegral.integral_of_le (by positivity)]]
    have H:=Real.circleAverage_eq_integral_add (f:=f) (c:=0) (R:=1) (Complex.arg z)
    rw [Real.circleAverage_def,smul_eq_mul,smul_eq_mul] at H
    exact (mul_left_cancel₀ (inv_ne_zero (by positivity : (2*Real.pi)≠0)) H).symm
  have hFub: (∫θ,∫z,F (θ,z)∂diskExitComplex∂ν)=
      ∫z,∫θ,F (θ,z)∂ν∂diskExitComplex:=by rw [←integral_prod F hInt,integral_prod_symm F hInt]
  have hν:ν.real univ=2*Real.pi:=by
    rw [Measure.real,show ν univ=ENNReal.ofReal (2*Real.pi) from by
      rw [show ν=volume.restrict (Ioc 0 (2*Real.pi)) from rfl,Measure.restrict_apply_univ,
        Real.volume_Ioc,sub_zero],ENNReal.toReal_ofReal (by positivity)]
  have hLeft:(∫θ,∫z,F (θ,z)∂diskExitComplex∂ν)=
      (2*Real.pi)*(∫z,f z∂diskExitComplex):=by
    rw [integral_congr_ae (ae_of_all _ hTheta),integral_const,hν,smul_eq_mul]
  have hRight:(∫z,∫θ,F (θ,z)∂ν∂diskExitComplex)=∫θ in 0..(2*Real.pi),f (circleMap 0 1 θ):=by
    rw [integral_congr_ae hZ,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  rw [hLeft,hRight] at hFub
  rw [Real.circleAverage_def,smul_eq_mul,←hFub]
  field_simp [Real.pi_ne_zero]

def ellipticBallScale (r:ℝ):ℝ≥0:=⟨r^2,sq_nonneg r⟩

theorem ellipticBallScale_pos {r:ℝ}(hr:0<r):0<ellipticBallScale r:=by
  exact_mod_cast (sq_pos_of_pos hr)

theorem ellipticScale_position {n:ℕ}(x:Spatial n){r:ℝ}(hr:0<r)
    (p:SpatialPath n)(u:ℝ≥0):
    x+√(2:ℝ) • p (ellipticBallScale r*u)=
      x+r • (√(2:ℝ) • spatialPathScale (ellipticBallScale r) p u):=by
  have hRoot:√(ellipticBallScale r:ℝ)=r:=by
    change √(r^2)=r
    rw [Real.sqrt_sq_eq_abs,abs_of_pos hr]
  simp only [spatialPathScale,ContinuousMap.coe_mk,hRoot,smul_smul]
  congr 1
  congr 1
  field_simp [hr.ne']

theorem ellipticScale_mem_ball {n:ℕ}(x:Spatial n){r:ℝ}(hr:0<r)
    (p:SpatialPath n)(u:ℝ≥0):
    x+√(2:ℝ) • p (ellipticBallScale r*u)∈ball x r ↔
      (0:Spatial n)+√(2:ℝ) • spatialPathScale (ellipticBallScale r) p u∈ball 0 1:=by
  rw [ellipticScale_position x hr]
  simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,zero_add,sub_zero,norm_smul,
    Real.norm_of_nonneg hr.le]
  exact ⟨fun h=>lt_of_mul_lt_mul_left (by simpa using h) hr.le,
    fun h=>by simpa using mul_lt_mul_of_pos_left h hr⟩

theorem ellipticScale_exitTime {n:ℕ}(x:Spatial n){r:ℝ}(hr:0<r)
    (p:SpatialPath n)(ht:harmonicExitTime (ball (0:Spatial n) 1) 0
      (spatialPathScale (ellipticBallScale r) p)≠⊤):
    harmonicExitTime (ball x r) x p=(ellipticBallScale r:ℝ≥0∞)*
      harmonicExitTime (ball (0:Spatial n) 1) 0 (spatialPathScale (ellipticBallScale r) p):=by
  let a:=ellipticBallScale r
  let q:=spatialPathScale a p
  let τ:=harmonicExitTime (ball (0:Spatial n) 1) 0 q
  have ha:0<a:=ellipticBallScale_pos hr
  have hHit:(0:Spatial n)+√(2:ℝ) • q τ.toNNReal∉ball 0 1:=harmonic_exit_outside isOpen_ball ht
  have hOut:x+√(2:ℝ) • p (a*τ.toNNReal)∉ball x r:=
    fun h=>hHit ((ellipticScale_mem_ball x hr p τ.toNNReal).mp h)
  have hLe:harmonicExitTime (ball x r) x p≤(a*τ.toNNReal:ℝ≥0):=
    (exitTime_le_iff_hit (harmonicCylinder_open isOpen_ball) (harmonicPole x) p _).mpr
      ⟨_,le_rfl,hOut⟩
  have hFin:=ne_top_of_le_ne_top ENNReal.coe_ne_top hLe
  let T:ℝ≥0:=(harmonicExitTime (ball x r) x p).toNNReal
  have hT:(T:ℝ≥0∞)=harmonicExitTime (ball x r) x p:=ENNReal.coe_toNNReal hFin
  have hDiv:a*(T/a)=T:=mul_div_cancel₀ _ ha.ne'
  have hOU: (0:Spatial n)+√(2:ℝ) • q (T/a)∉ball 0 1:=by
    intro h
    have hIn: x+√(2:ℝ) • p (a*(T/a))∈ball x r:=
      (ellipticScale_mem_ball x hr p (T/a)).mpr h
    rw [hDiv] at hIn
    exact harmonic_exit_outside isOpen_ball hFin hIn
  have hU:τ≤(T/a:ℝ≥0):=
    (exitTime_le_iff_hit (harmonicCylinder_open isOpen_ball) (harmonicPole (0:Spatial n)) q _).mpr
      ⟨_,le_rfl,hOU⟩
  have hU':τ.toNNReal≤T/a:=by
    exact_mod_cast (show (τ.toNNReal:ℝ≥0∞)≤(T/a:ℝ≥0) from by rwa [ENNReal.coe_toNNReal ht])
  have hLow:a*τ.toNNReal≤T:=by
    rw [←hDiv]
    exact mul_le_mul_of_nonneg_left hU' ha.le
  rw [←hT,←ENNReal.coe_toNNReal ht,←ENNReal.coe_mul]
  exact le_antisymm (hT.symm ▸ hLe) (by exact_mod_cast hLow)

theorem ellipticScale_exitPoint {n:ℕ}(x:Spatial n){r:ℝ}(hr:0<r)
    (p:SpatialPath n)(ht:harmonicExitTime (ball (0:Spatial n) 1) 0
      (spatialPathScale (ellipticBallScale r) p)≠⊤):
    harmonicExitPoint (ball x r) x p=
      x+r • harmonicExitPoint (ball (0:Spatial n) 1) 0 (spatialPathScale (ellipticBallScale r) p):=by
  rw [harmonicExitPoint_formula,ellipticScale_exitTime x hr p ht,
    ENNReal.toNNReal_mul,ENNReal.toNNReal_coe,ellipticScale_position x hr,
    harmonicExitPoint_formula,zero_add]

theorem ellipticBallMeasure_affine {n:ℕ}(hn:0<n)(x:Spatial n){r:ℝ}(hr:0<r):
    harmonicMeasure (ball x r) x=Measure.map (fun y:Spatial n=>x+r • y) (unitBallExit n):=by
  let a:=ellipticBallScale r
  let F:SpatialPath n→SpatialPath n:=spatialPathScale a
  have hm:Measurable F:=spatialPathScale_measurable a
  have hLaw:Measure.map F (wienerMeasure n)=wienerMeasure n:=
    actual_wiener_scale (wienerLaw_actual n) (ellipticBallScale_pos hr).ne'
  have hAe:∀ᵐp∂wienerMeasure n,harmonicExitTime (ball (0:Spatial n) 1) 0 (F p)≠⊤:=by
    have h:=harmonic_exit_finite_of_bounded hn isOpen_ball isBounded_ball
      (show (0:Spatial n)∈ball 0 1 by simp)
    rw [←hLaw] at h
    exact (ae_map_iff hm.aemeasurable (finiteExitSet_measurable
      (harmonicCylinder_open isOpen_ball) (harmonicPole (0:Spatial n)))).mp h
  have hR:(wienerMeasure n).restrict {p|harmonicExitTime (ball x r) x p≠⊤}=
      wienerMeasure n:=Measure.restrict_eq_self_of_ae_mem
        (ellipticExitTime_finite_all hn isOpen_ball isBounded_ball x)
  have hR0:(wienerMeasure n).restrict {p|harmonicExitTime (ball (0:Spatial n) 1) 0 p≠⊤}=
      wienerMeasure n:=Measure.restrict_eq_self_of_ae_mem
        (ellipticExitTime_finite_all hn isOpen_ball isBounded_ball _)
  have hL:Measurable (fun y:Spatial n=>x+r • y):=
    measurable_const.add (measurable_id.const_smul r)
  simp only [unitBallExit,harmonicMeasure]
  rw [hR,hR0]
  have hMap:Measure.map (harmonicExitPoint (ball (0:Spatial n) 1) 0) (wienerMeasure n)=
    Measure.map (harmonicExitPoint (ball (0:Spatial n) 1) 0∘F) (wienerMeasure n):=by
    conv_lhs => rw [←hLaw,Measure.map_map (harmonicExitPoint_measurable isOpen_ball _) hm]
  rw [hMap,Measure.map_map hL ((harmonicExitPoint_measurable isOpen_ball _).comp hm)]
  apply Measure.map_congr
  filter_upwards [hAe] with p hp
  exact ellipticScale_exitPoint x hr p hp

theorem ellipticBallExit_BCF_circle (c:Spatial 2){r:ℝ}(hr:0<r)(f:Spatial 2→ᵇℝ):
    (∫y,f y∂harmonicMeasure (ball c r) c)=
      Real.circleAverage (fun z=>f (diskCoordinate.symm z)) (diskCoordinate c) r:=by
  let T:ℂ→Spatial 2:=fun z=>c+r • diskCoordinate.symm z
  have hT:Continuous T:=continuous_const.add (diskCoordinate.symm.continuous.const_smul r)
  let g:ℂ→ᵇℝ:=f.compContinuous ⟨T,hT⟩
  have hEq:(fun z=>f (diskCoordinate.symm (r*z+diskCoordinate c)))=g:=by
    funext z
    change f (diskCoordinate.symm ((r:ℂ)*z+diskCoordinate c))=
      f (c+r • diskCoordinate.symm z)
    rw [show (r:ℂ)*z=r • z from rfl,map_add,map_smul,diskCoordinate.symm_apply_apply,add_comm]
  have hAffine:Measurable (fun y:Spatial 2=>c+r • y):=
    (continuous_const.add (continuous_id.const_smul r)).measurable
  rw [Real.circleAverage_eq_circleAverage_zero_one,hEq,←ellipticUnitCircle_integral g,
    diskExitComplex,integral_map diskCoordinate.continuous.measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable,ellipticBallMeasure_affine (by norm_num) c hr,
    integral_map hAffine.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by simp [g,T]

/-- The geometric (not stochastic) normalized arc measure. -/
def ellipticArcMeasure (c:Spatial 2)(r:ℝ):Measure (Spatial 2):=
  Measure.map (fun θ:ℝ=>diskCoordinate.symm (circleMap (diskCoordinate c) r θ))
    ((ENNReal.ofReal (2*Real.pi))⁻¹ • volume.restrict (Ioc 0 (2*Real.pi)))

instance (c:Spatial 2)(r:ℝ):IsFiniteMeasure (ellipticArcMeasure c r):=by
  constructor
  have hm:Measurable (fun θ:ℝ=>diskCoordinate.symm (circleMap (diskCoordinate c) r θ)):=
    diskCoordinate.symm.continuous.measurable.comp (continuous_circleMap _ _).measurable
  rw [ellipticArcMeasure,Measure.map_apply hm MeasurableSet.univ,preimage_univ,Measure.smul_apply,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero]
  change (ENNReal.ofReal (2*Real.pi))⁻¹*ENNReal.ofReal (2*Real.pi)<⊤
  rw [ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top]
  exact ENNReal.one_lt_top

theorem ellipticArcMeasure_integral (c:Spatial 2)(r:ℝ)(f:Spatial 2→ᵇℝ):
    (∫y,f y∂ellipticArcMeasure c r)=
      Real.circleAverage (fun z=>f (diskCoordinate.symm z)) (diskCoordinate c) r:=by
  have hm:Measurable (fun θ:ℝ=>diskCoordinate.symm (circleMap (diskCoordinate c) r θ)):=
    diskCoordinate.symm.continuous.measurable.comp (continuous_circleMap _ _).measurable
  rw [ellipticArcMeasure,integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity)]

theorem ellipticBallMeasure_arc (c:Spatial 2){r:ℝ}(hr:0<r):
    harmonicMeasure (ball c r) c=ellipticArcMeasure c r:=by
  letI:IsProbabilityMeasure (harmonicMeasure (ball c r) c):=ellipticMeasure_probability_all (by norm_num) isOpen_ball isBounded_ball c
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [ellipticBallExit_BCF_circle c hr f,ellipticArcMeasure_integral]

#print axioms ellipticUnitCircle_integral
#print axioms ellipticScale_exitTime
#print axioms ellipticBallMeasure_affine
#print axioms ellipticBallMeasure_arc
end Caloric.Actual
