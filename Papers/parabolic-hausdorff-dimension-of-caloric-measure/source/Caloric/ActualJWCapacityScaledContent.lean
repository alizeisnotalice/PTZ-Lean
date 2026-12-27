import Caloric.JWTreeLogCapacity
import Caloric.ActualJWCapacityScaling

/-! Arbitrary-scale version of the normalized power-gauge
capacity-content comparison. A physical square of side ℓ is written
as the image under a=2ℓ of a normalized half-coordinate cube so that
its Euclidean diameter is ≤1. True content and cap scale with their
own exponents. This connects the capacity calculation to actual
disk replacement; no harmonic-mass comparison is assumed here.
Source-only candidate. -/
noncomputable section
open scoped NNReal ENNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set MeasureTheory Metric
open Caloric.JWFrostman

theorem jwAffineHomeomorph_lip {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a:ℝ)(b:V)(ha:0<a):
    LipschitzWith a.toNNReal (jwAffineHomeomorph a b ha.ne'):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [jwAffineHomeomorph_dist a b ha,Real.coe_toNNReal _ ha.le]

theorem jwLogCapacity_le_one' {V:Type*} [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] (K:Set V):jwLogCapacity K≤1:=by
  unfold jwLogCapacity
  split
  · norm_num
  · rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

/-- A true Euclidean compact in the half-coordinate unit square has
diameter at most one; this is not an identification with sup norm. -/
theorem jw_half_square_diameter {K:Set (PlaneParam 2)}
    (hK:∀x∈K,∀i,0≤x i∧x i≤1/2):
    ∀x∈K,∀y∈K,dist x y≤1:=by
  intro x hx y hy
  have hCoord (i:Fin 2): |x i-y i|≤1/2 :=
    abs_le.mpr ⟨by linarith [(hK x hx i).1,(hK y hy i).2],
      by linarith [(hK x hx i).2,(hK y hy i).1]⟩
  have hSq (i:Fin 2):(x i-y i)^2≤(1/2:ℝ)^2:=by
    calc
      _=|x i-y i|^2 := (sq_abs _).symm
      _≤_ := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hCoord i)
  rw [dist_eq_norm]
  have hNorm:‖x-y‖^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    rfl
  nlinarith [hSq 0,hSq 1,norm_nonneg (x-y)]

/-- Actual scale-invariant power-gauge inequality for the physical
image of the compact normalized half-square. -/
theorem jw_scaled_square_capacity_content
    (K:Set (PlaneParam 2))(hK:IsCompact K)(hNe:K.Nonempty)
    (hHalf:∀x∈K,∀i,0≤x i∧x i≤1/2)
    (a:ℝ)(b:PlaneParam 2)(ha:0<a)(ha1:a≤1)
    (s:NNReal)(hs:0<s):
    (jwHausdorffContent (s:ℝ) (jwAffineHomeomorph a b ha.ne' '' K)).toReal≤
      (jwEuclideanChartLipschitz 2:ℝ)^(s:ℝ)*
        (Real.exp 1*(1+(7:ℝ)^2*(2:ℝ)^(s:ℝ)))*
        jwLogCapacity (jwAffineHomeomorph a b ha.ne' '' K)^(s:ℝ):=by
  let f:=jwAffineHomeomorph a b ha.ne'
  let L:ℝ:=(jwEuclideanChartLipschitz 2:ℝ)^(s:ℝ)
  let D:ℝ:=Real.exp 1*(1+(7:ℝ)^2*(2:ℝ)^(s:ℝ))
  have hCube:WithLp.ofLp '' K⊆unitCube 2:=by
    rintro _ ⟨x,hx,rfl⟩ i
    exact ⟨(hHalf x hx i).1,(hHalf x hx i).2.trans (by norm_num)⟩
  have hBound:=jw_compact_capacity_content (D:=2) (by norm_num) K hK hCube s hs
  have hfL:0<a.toNNReal:=Real.toNNReal_pos.mpr ha
  have hContent:=jwHausdorffContent_lipschitz hfL (jwAffineHomeomorph_lip a b ha)
    (s:ℝ) s.coe_nonneg K
  have hFinite:=jw_euclidean_content_finite (D:=2) (by norm_num) K hCube s
  have hRFin:(a.toNNReal:ℝ≥0∞)^(s:ℝ)≠∞:=
    ENNReal.rpow_ne_top_of_nonneg s.coe_nonneg ENNReal.coe_ne_top
  have hReal:=ENNReal.toReal_mono (ENNReal.mul_ne_top hRFin hFinite) hContent
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.coe_toReal,
    Real.coe_toNNReal _ ha.le] at hReal
  have hCap:=jwLogCapacity_affine_contraction K hK hNe
    (jw_half_square_diameter hHalf) a b ha ha1
  rw [hCap,Real.mul_rpow ha.le (jwLogCapacity_nonneg' K)]
  change _≤L*D*(a^(s:ℝ)*jwLogCapacity K^(s:ℝ))
  calc
    _≤a^(s:ℝ)*(jwHausdorffContent (s:ℝ) K).toReal:=hReal
    _≤a^(s:ℝ)*(L*D*jwLogCapacity K^(s:ℝ)):=mul_le_mul_of_nonneg_left
      hBound (Real.rpow_nonneg ha.le _)
    _=_:=by ring

/-- The replacement disk is strictly inside its actual ownership
square; an extra fixed factor 1/4 is harmless for the capacity
comparison and avoids relying on closed-square face conventions.
C is the *actual normalized capacity*, furnished by the preceding
scaling theorem when this algebra is used. -/
def jwReplacementRadius (ℓ C A:ℝ):ℝ:=ℓ/4*C^A

theorem jwReplacementRadius_pos {ℓ C A:ℝ} (hℓ:0<ℓ)(hC:0<C):
    0<jwReplacementRadius ℓ C A:=mul_pos (by positivity) (Real.rpow_pos_of_pos hC _)

theorem jwReplacementRadius_small {ℓ C A:ℝ} (hℓ:0<ℓ)
    (hC:0≤C)(hC1:C≤1)(hA:0≤A):
    jwReplacementRadius ℓ C A≤ℓ/4:=by
  unfold jwReplacementRadius
  have h:=Real.rpow_le_rpow hC hC1 hA
  rw [Real.one_rpow] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

/-- The exact power relation used in the Type-I content sum. An
appropriate A<s and p>1 are chosen before the annulus constant; the
numeric requirement s≥A p guarantees the needed exponent. -/
theorem jw_replacement_radius_power {ℓ C A s p:ℝ}
    (hℓ:0<ℓ)(hℓ1:ℓ≤1)(hC:0≤C)(hC1:C≤1)
    (hA:1≤A)(hp:0<p)(hsp:A*p≤s):
    (2*ℓ*C)^s≤(2:ℝ)^s*(4:ℝ)^p*(jwReplacementRadius ℓ C A)^p:=by
  have hps:p≤s:=(le_mul_of_one_le_left hp.le hA).trans hsp
  have hs:0≤s:=hp.le.trans hps
  have hℓPow:=Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hps
  have hCPow:=Real.rpow_le_rpow_of_exponent_ge' hC hC1 (by positivity:0≤A*p) hsp
  rw [Real.mul_rpow (by positivity:0≤(2:ℝ)*ℓ) hC,
      Real.mul_rpow (by norm_num:0≤(2:ℝ)) hℓ.le]
  have h1:(2:ℝ)^s*ℓ^s*C^s≤(2:ℝ)^s*ℓ^p*C^(A*p):=by gcongr
  refine h1.trans_eq ?_
  unfold jwReplacementRadius
  rw [Real.mul_rpow (by positivity:0≤ℓ/4) (Real.rpow_nonneg hC _),
    ←Real.rpow_mul hC,Real.div_rpow hℓ.le (by norm_num:0≤(4:ℝ))]
  have hz:(4:ℝ)^p≠0:=(Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hz]

#print axioms jw_half_square_diameter
#print axioms jw_scaled_square_capacity_content
#print axioms jw_replacement_radius_power
end Caloric.Actual
