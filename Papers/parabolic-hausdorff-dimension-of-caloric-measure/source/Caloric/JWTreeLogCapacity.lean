import Caloric.JWTreeEuclideanContent
import Caloric.ActualJWLogEnergy

/-! Quantitative compact Frostman-to-logarithmic-capacity bridge in the
actual Euclidean metric. On a diameter-one compact K, jwLogCapacity
agrees with the classical nonnegative logarithmic energy definition.
This is the normalized capacity/content estimate needed in the
Jones–Wolff proof, not the Green function or geometric stopping theorem.
Source-only new-pin candidate; no compiled acceptance is asserted. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators Classical
namespace Caloric.JWFrostman
open Set Filter MeasureTheory Metric Finset
open Caloric.Actual

theorem jwLogCapacity_nonneg' {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Set X) : 0≤jwLogCapacity E := by
  unfold jwLogCapacity
  split <;> positivity

theorem jw_capacity_power_lower {A s cap:ℝ} (hA:1≤A) (hs:0<s)
    (hCap:Real.exp (-(Real.log A+1)/s)≤cap) :
    (Real.exp 1*A)⁻¹≤cap^s := by
  have hA0 : 0<A:=zero_lt_one.trans_le hA
  have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hCap hs.le
  rw [←Real.exp_mul] at hpow
  have hEq : (-(Real.log A+1)/s)*s=-(Real.log A+1) := by
    field_simp [hs.ne']
  rw [hEq,Real.exp_neg,Real.exp_add,Real.exp_log hA0,mul_comm A] at hpow
  exact hpow

theorem jw_content_absorption {h C A s cap : ℝ}
    (hh:0<h) (hh1:h≤1) (hC:0≤C) (hA:A=1+h⁻¹*C) (hs:0<s)
    (hCap:Real.exp (-(Real.log A+1)/s)≤cap) :
    h≤Real.exp 1*(1+C)*cap^s := by
  have hA1 : 1≤A:=by
    rw [hA]
    exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hh.le) hC)
  have hCapPos := (Real.exp_pos _).trans_le hCap
  have hInv:=jw_capacity_power_lower hA1 hs hCap
  have hP : 1≤(Real.exp 1*A)*cap^s := by
    rw [←one_div] at hInv
    exact ((div_le_iff₀ (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hA1))).mp hInv).trans_eq (mul_comm _ _)
  have hProd : h*A≤1+C := by
    rw [hA,mul_add,mul_one,←mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
    linarith
  calc
    h=h*1:=by ring
    _≤h*((Real.exp 1*A)*cap^s):=mul_le_mul_of_nonneg_left hP hh.le
    _=Real.exp 1*(h*A)*cap^s:=by ring
    _≤Real.exp 1*(1+C)*cap^s:=by gcongr

/-- Content of a normalized Euclidean compact is genuinely finite,
so toReal in the capacity inequality does not erase any infinite
measure. In fact compactness is unnecessary for this upper bound. -/
theorem jw_euclidean_content_finite {D:ℕ} (hD:0<D)
    (E:Set (PlaneParam D)) (hCube:WithLp.ofLp '' E⊆unitCube D)
    (t:NNReal) : jwHausdorffContent (t:ℝ) E≠∞ := by
  let K : Set (Param D):=WithLp.ofLp '' E
  let L : ℝ≥0 := jwEuclideanChartLipschitz D
  have hL : 0<L := by
    unfold L jwEuclideanChartLipschitz
    apply NNReal.rpow_pos
    simpa using hD
  have hImage : jwEuclideanChart D '' K=E := by
    ext z
    constructor
    · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
      simpa [jwEuclideanChart] using hw
    · intro hz
      exact ⟨WithLp.ofLp z,⟨z,hz,rfl⟩,by simp [jwEuclideanChart]⟩
  have hK : jwHausdorffContent (t:ℝ) K≤1 :=
    (jwHausdorffContent_le_binary_capacity K hCube t).trans (capacity_le_one _ _)
  have h := jwHausdorffContent_lipschitz hL (jwEuclideanChart_lip D) (t:ℝ) t.coe_nonneg K
  rw [hImage] at h
  exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg t.coe_nonneg ENNReal.coe_ne_top)
        (ne_top_of_le_ne_top (by norm_num) hK)) h

/-- On an actual compact E in the normalized Euclidean coordinate
cube, the logarithmic capacity controls s-dimensional Hausdorff
content with a constant depending only on D and s. The formula uses
the actual metric Lipschitz constant and true countable Hausdorff
content. For literal classical energy require ediam E≤1; for larger
diameters this statement concerns only the truncated kernel.
All proof components in this file are source-only. -/
theorem jw_compact_capacity_content {D:ℕ} (hD:0<D)
    (E:Set (PlaneParam D)) (hE:IsCompact E)
    (hCube:WithLp.ofLp '' E⊆unitCube D)
    (t:NNReal)(ht:0<t) :
    (jwHausdorffContent (t:ℝ) E).toReal≤
      (jwEuclideanChartLipschitz D:ℝ)^(t:ℝ)*
        (Real.exp 1*(1+(7:ℝ)^D*(2:ℝ)^(t:ℝ)))*
        (jwLogCapacity E)^(t:ℝ) := by
  let K : Set (Param D):=WithLp.ofLp '' E
  let H : ℝ≥0∞ := jwHausdorffContent (t:ℝ) K
  let J : ℝ≥0∞ := jwHausdorffContent (t:ℝ) E
  let L : ℝ≥0 := jwEuclideanChartLipschitz D
  have hs : 0<(t:ℝ):=by exact_mod_cast ht
  have hL : 0<L := by
    unfold L jwEuclideanChartLipschitz
    apply NNReal.rpow_pos
    simpa using hD
  have hImage : jwEuclideanChart D '' K=E := by
    ext z
    constructor
    · rintro ⟨x,⟨w,hw,rfl⟩,rfl⟩
      simpa [jwEuclideanChart] using hw
    · intro hz
      exact ⟨WithLp.ofLp z,⟨z,hz,rfl⟩,by simp [jwEuclideanChart]⟩
  have hH1 : H≤1 :=
    (jwHausdorffContent_le_binary_capacity K hCube t).trans (capacity_le_one _ _)
  have hHfin : H≠∞:=ne_top_of_le_ne_top (by norm_num) hH1
  have hJH : J≤(L:ℝ≥0∞)^(t:ℝ)*H := by
    have h := jwHausdorffContent_lipschitz hL (jwEuclideanChart_lip D) (t:ℝ) hs.le K
    rwa [hImage] at h
  have hRfin : (L:ℝ≥0∞)^(t:ℝ)≠∞:=
    ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.coe_ne_top
  have hJfin : J≠∞:=ne_top_of_le_ne_top (ENNReal.mul_ne_top hRfin hHfin) hJH
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top hRfin hHfin) hJH
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,ENNReal.coe_toReal] at hR
  by_cases h0:H=0
  · have hJ0 : J=0:=le_antisymm (by simpa [h0] using hJH) zero_le
    change J.toReal≤_
    rw [hJ0,ENNReal.toReal_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg L.coe_nonneg _) (by positivity))
      (Real.rpow_nonneg (jwLogCapacity_nonneg' E) _)
  have hHpos:0<H:=zero_lt_iff.mpr h0
  have hHreal:0<H.toReal:=ENNReal.toReal_pos h0 hHfin
  obtain ⟨σ,hσ,hNull,hGrowth⟩:=
    compact_frostman_euclidean_content E hE hCube t hHpos
  letI:IsProbabilityMeasure σ:=hσ
  let C:ℝ:=(7:ℝ)^D*(2:ℝ)^(t:ℝ)
  let A:ℝ:=1+H.toReal⁻¹*C
  have hC:0≤C:=by unfold C;positivity
  have hA:1≤A:=le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hHreal.le) hC)
  have hG : ∀ x:PlaneParam D,∀ r:ℝ,0<r→σ (ball x r)≤ENNReal.ofReal (A*r^(t:ℝ)) := by
    intro x r hr
    apply (hGrowth x r hr).trans_eq
    have hB : (1+H⁻¹*(7:ℝ≥0∞)^D*(2:ℝ≥0∞)^(t:ℝ))≠∞ := by
      apply ENNReal.add_ne_top.mpr
      refine ⟨by norm_num,ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg hs.le (by norm_num))⟩
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0) (ENNReal.pow_ne_top (by norm_num))
    rw [←ENNReal.ofReal_toReal hB,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.toReal_add (by norm_num) (ENNReal.add_ne_top.mp hB).2,
        ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,
        ←ENNReal.toReal_rpow]
    norm_num [A,C,mul_assoc]
  have hCap:=jwLogCapacity_lower_of_growth E σ hNull hA hs hG
  have hAbs := jw_content_absorption hHreal
    (by simpa using ENNReal.toReal_mono (by norm_num: (1:ℝ≥0∞)≠∞) hH1)
    hC (rfl:A=1+H.toReal⁻¹*C) hs hCap
  calc
    J.toReal≤(L:ℝ)^(t:ℝ)*H.toReal:=hR
    _≤(L:ℝ)^(t:ℝ)*(Real.exp 1*(1+C)*jwLogCapacity E^(t:ℝ)):=
      mul_le_mul_of_nonneg_left hAbs (Real.rpow_nonneg L.coe_nonneg _)
    _=_:=by unfold L C;ring

#print axioms jw_capacity_power_lower
#print axioms jw_content_absorption
#print axioms jw_euclidean_content_finite
#print axioms jw_compact_capacity_content
end Caloric.JWFrostman
