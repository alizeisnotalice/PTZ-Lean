import AcuteSets.PackingVolume
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped ENNReal Pointwise
variable {d : ℕ}

def shiftedBody (C : Set (Point d)) (v : Point d) (t : ℝ) : Set (Point d) :=
  ({t • v}:Set (Point d))+C

def overlapBody (C : Set (Point d)) (v : Point d) (t : ℝ) : Set (Point d) :=
  C∩shiftedBody C v t

def directionalLoss (C : Set (Point d)) (v : Point d) (t : ℝ) : ℝ :=
  1-volume.real (overlapBody C v t)/volume.real C

theorem shiftedBody_compact {C : Set (Point d)} (hC : IsCompact C) (v : Point d) (t : ℝ) :
    IsCompact (shiftedBody C v t) := isCompact_singleton.add hC

theorem overlapBody_compact {C : Set (Point d)} (hC : IsCompact C) (v : Point d) (t : ℝ) :
    IsCompact (overlapBody C v t) := hC.inter (shiftedBody_compact hC v t)

/-- Genuine multiplicative Brunn–Minkowski over compact Euclidean sets in
real measure notation, derived from the previously accepted transport. -/
theorem BM_mul_euclidean_real {A B C : Set (Point d)}
    (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) (hm : a • A+b • B⊆C) :
    (volume.real A)^a*(volume.real B)^b≤volume.real C := by
  have H := BM_mul_euclidean hA.measurableSet hB.measurableSet hC.measurableSet ha hb hab hm
  have hf1 : ((volume:Measure (Point d)) A)^a≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ha.le hA.measure_ne_top
  have hf2 : ((volume:Measure (Point d)) B)^b≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hb.le hB.measure_ne_top
  have h := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hf1 hf2) hC.measure_ne_top).2 H
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow] at h
  exact h

/-- Every midpoint of a point of C and a point of the t-overlap lies in
the actual t/2-overlap. -/
theorem overlap_midpoint_subset {C : Set (Point d)} (hC : Convex ℝ C)
    (v : Point d) (t : ℝ) :
    (1/2:ℝ) • C+(1/2:ℝ) • overlapBody C v t⊆overlapBody C v (t/2) := by
  rintro z ⟨u,⟨x,hx,rfl⟩,w,⟨y,hy,rfl⟩,rfl⟩
  refine ⟨hC hx hy.1 (by norm_num) (by norm_num) (by norm_num),?_⟩
  obtain ⟨a,ha,b,hb,he⟩ := hy.2
  have ha' : a=t • v := mem_singleton_iff.mp ha
  subst a
  have hh : (1/2:ℝ) • x+(1/2:ℝ) • b∈C :=
    hC hx hb (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(t/2) • v,mem_singleton _,_,hh,?_⟩
  rw [←he]
  module

/-- Actual normalized loss coincides with the manuscript's set-difference
volume, for a compact positive-volume cell C. -/
theorem directionalLoss_literal {C : Set (Point d)} (hC : IsCompact C)
    (hpos : 0<volume.real C) (v : Point d) (t : ℝ) :
    directionalLoss C v t=volume.real (C\shiftedBody C v t)/volume.real C := by
  have hh := measureReal_diff_add_inter (μ:=volume) (s:=C)
    (shiftedBody_compact hC v t).measurableSet hC.measure_ne_top
  change volume.real (C\shiftedBody C v t)+volume.real (overlapBody C v t)=volume.real C at hh
  unfold directionalLoss
  apply (eq_div_iff hpos.ne').mpr
  field_simp [hpos.ne']
  linarith

/-- Literal deterministic overlap half-time inequality used for the
Gaussian heat bound in Prop 5.1. No stochastic or surface-area premise
is needed for this part. -/
theorem directionalLoss_half_time {C : Set (Point d)} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hpos : 0<volume.real C) (v : Point d) (t : ℝ) :
    directionalLoss C v (t/2)-directionalLoss C v t/2 ≤
      directionalLoss C v (t/2)^2/2 := by
  have hh := BM_mul_euclidean_real hC (overlapBody_compact hC v t)
    (overlapBody_compact hC v (t/2)) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)+1/2=1)
    (overlap_midpoint_subset hconv v t)
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  have hsq := mul_self_le_mul_self (by positivity :
    0≤Real.sqrt (volume.real C)*Real.sqrt (volume.real (overlapBody C v t))) hh
  rw [mul_mul_mul_comm,Real.mul_self_sqrt measureReal_nonneg,
    Real.mul_self_sqrt measureReal_nonneg,←pow_two] at hsq
  have hratio : volume.real (overlapBody C v t)/volume.real C ≤
      (volume.real (overlapBody C v (t/2))/volume.real C)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hpos 2)).mpr
    rw [show volume.real (overlapBody C v t)/volume.real C*volume.real C^2 =
        volume.real C*volume.real (overlapBody C v t) by field_simp [hpos.ne'] <;> ring]
    exact hsq
  unfold directionalLoss
  nlinarith

end AcuteSets
