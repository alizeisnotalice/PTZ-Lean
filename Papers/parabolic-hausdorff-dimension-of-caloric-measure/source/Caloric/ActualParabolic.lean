import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic

/-! Actual Euclidean space-time equipped with the exact paper metric.
The time wrapper changes the metric, not the underlying topology or
Borel structure. Draft supplement for public 2612.02317v1. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory Metric Real

abbrev Spatial (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev ParTime := Metric.Snowflaking ℝ (1/2:ℝ) (by norm_num) (by norm_num)

instance : MeasurableSpace ParTime := borel ParTime
instance : BorelSpace ParTime := ⟨rfl⟩

abbrev SpaceTime (n : ℕ) := Spatial n × ParTime

def timeValue (t : ParTime) : ℝ := t.val
def timeMake (t : ℝ) : ParTime := ⟨t⟩

@[simp] theorem timeValue_make (t : ℝ) : timeValue (timeMake t)=t := rfl
@[simp] theorem timeMake_value (t : ParTime) : timeMake (timeValue t)=t := by cases t; rfl

@[fun_prop] theorem continuous_timeValue : Continuous timeValue :=
  Metric.Snowflaking.continuous_ofSnowflaking
@[fun_prop] theorem continuous_timeMake : Continuous timeMake :=
  Metric.Snowflaking.continuous_toSnowflaking

@[simp] theorem time_dist (t s : ParTime) :
    dist t s=√|timeValue t-timeValue s| := by
  cases t
  cases s
  change dist _ _ ^ (1/2:ℝ)=_
  rw [Real.dist_eq,Real.sqrt_eq_rpow]
  rfl

/-- This is exactly the metric in the manuscript, not an ordinary
Euclidean time norm or a proxy graph. -/
theorem parabolic_dist {n : ℕ} (z w : SpaceTime n) :
    dist z w=max ‖z.1-w.1‖ (√|timeValue z.2-timeValue w.2|) := by
  rw [Prod.dist_eq,dist_eq_norm,time_dist]

def paraMake {n : ℕ} (x : Spatial n × ℝ) : SpaceTime n :=
  (x.1,timeMake x.2)
def paraValue {n : ℕ} (z : SpaceTime n) : Spatial n × ℝ :=
  (z.1,timeValue z.2)

@[simp] theorem paraValue_make {n : ℕ} (x : Spatial n × ℝ) :
    paraValue (paraMake x)=x := by cases x; rfl
@[simp] theorem paraMake_value {n : ℕ} (z : SpaceTime n) :
    paraMake (paraValue z)=z := by cases z; simp [paraMake,paraValue]

@[fun_prop] theorem continuous_paraMake {n : ℕ} :
    Continuous (@paraMake n) :=
  continuous_fst.prodMk (continuous_timeMake.comp continuous_snd)
@[fun_prop] theorem continuous_paraValue {n : ℕ} :
    Continuous (@paraValue n) :=
  continuous_fst.prodMk (continuous_timeValue.comp continuous_snd)

/-- The exact topology and Borel sets are those of the ordinary
space-time product despite the parabolic distance. -/
def paraHomeomorph (n : ℕ) : (Spatial n × ℝ)≃ₜ SpaceTime n where
  toFun := paraMake
  invFun := paraValue
  left_inv := paraValue_make
  right_inv := paraMake_value
  continuous_toFun := continuous_paraMake
  continuous_invFun := continuous_paraValue

theorem sqrt_abs_lt_iff {r x : ℝ} (hr : 0<r) :
    √|x|<r ↔ |x|<r^2 := by
  have hsq := Real.sq_sqrt (abs_nonneg x)
  have hp := Real.sqrt_nonneg |x|
  constructor <;> intro h <;> nlinarith

/-- Actual open parabolic ball is a Euclidean spatial ball and an
ordinary time interval of length 2r². -/
theorem paraMake_preimage_ball {n : ℕ} (z : SpaceTime n) {r : ℝ} (hr : 0<r) :
    paraMake ⁻¹' ball z r =
      ball z.1 r ×ˢ Ioo (timeValue z.2-r^2) (timeValue z.2+r^2) := by
  ext w
  simp only [mem_preimage,mem_ball,parabolic_dist,paraMake,timeValue_make,
    max_lt_iff,mem_prod,dist_eq_norm,mem_Ioo,sqrt_abs_lt_iff hr,abs_lt]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩

/-- True parabolic Lebesgue measure is ordinary space-time Lebesgue
measure transported by the topological identification. -/
def paraVolume (n : ℕ) : Measure (SpaceTime n) :=
  Measure.map paraMake (volume : Measure (Spatial n × ℝ))

theorem paraVolume_ball {n : ℕ} (hn : 0<n) (z : SpaceTime n) {r : ℝ} (hr : 0<r) :
    paraVolume n (ball z r) =
      (ENNReal.ofReal r)^n *
        ENNReal.ofReal (√π^n/Gamma ((n:ℝ)/2+1)) *
        ENNReal.ofReal (2*r^2) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  unfold paraVolume
  rw [Measure.map_apply continuous_paraMake.measurable measurableSet_ball,
    paraMake_preimage_ball z hr]
  change ((volume : Measure (Spatial n)).prod (volume : Measure ℝ)) _ = _
  rw [Measure.prod_prod,
    EuclideanSpace.volume_ball,Real.volume_Ioo,Fintype.card_fin]
  congr 1
  ring

/-- Reflection changes backward to forward clock by an isometry of
the true metric. -/
def timeReflect {n : ℕ} (z : SpaceTime n) : SpaceTime n :=
  (z.1,timeMake (-timeValue z.2))

theorem timeReflect_involutive {n : ℕ} :
    Function.Involutive (@timeReflect n) := by
  intro z
  simp [timeReflect]

theorem timeReflect_isometry {n : ℕ} : Isometry (@timeReflect n) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [parabolic_dist,parabolic_dist]
  simp only [timeReflect,timeValue_make]
  rw [show -timeValue z.2 - -timeValue w.2=-(timeValue z.2-timeValue w.2) by ring,abs_neg]

end Caloric.Actual
