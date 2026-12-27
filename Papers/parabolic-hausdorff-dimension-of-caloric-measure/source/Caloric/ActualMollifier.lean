import Caloric.ActualHeatWindow
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Actual smooth compact parabolic mollifier, normalized on the
physical space-time Lebesgue measure. The time scale is ε², and
prefactor ε^{-n-2} follows from the true product-volume change.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def actualBaseBump (n : ℕ) : ContDiffBump (0 : Spatial n×ℝ) :=
  ⟨1/4,1/2,by norm_num,by norm_num⟩

def actualBaseMollifier (n : ℕ) : Spatial n×ℝ→ℝ :=
  (actualBaseBump n).normed volume

def actualParaUnscale {n : ℕ} (ε : ℝ) (z : Spatial n×ℝ) : Spatial n×ℝ :=
  (ε⁻¹ • z.1,(ε^2)⁻¹*z.2)

def actualMollifier (n : ℕ) (ε : ℝ) (z : Spatial n×ℝ) :=
  (ε^(n+2))⁻¹*actualBaseMollifier n (actualParaUnscale ε z)

theorem actualBaseMollifier_contDiff (n : ℕ) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (actualBaseMollifier n) := (actualBaseBump n).contDiff_normed

theorem actualBaseMollifier_nonneg (n : ℕ) (z : Spatial n×ℝ) :
    0≤actualBaseMollifier n z := (actualBaseBump n).nonneg_normed _

theorem actualBaseMollifier_integral (n : ℕ) :
    (∫ z,actualBaseMollifier n z)=1 := (actualBaseBump n).integral_normed

theorem actualBaseMollifier_compact (n : ℕ) :
    HasCompactSupport (actualBaseMollifier n) := (actualBaseBump n).hasCompactSupport_normed

theorem actualMollifier_contDiff (n : ℕ) (ε : ℝ) :
    ContDiff ℝ (↑(⊤:ℕ∞)) (actualMollifier n ε) := by
  have hU : ContDiff ℝ (↑(⊤:ℕ∞)) (@actualParaUnscale n ε) := by unfold actualParaUnscale;fun_prop
  exact contDiff_const.mul ((actualBaseMollifier_contDiff n).comp hU)

theorem actualMollifier_nonneg {n : ℕ} {ε : ℝ} (hε : 0<ε) (z : Spatial n×ℝ) :
    0≤actualMollifier n ε z :=
  mul_nonneg (by positivity) (actualBaseMollifier_nonneg _ _)

theorem actualMollifier_support_radius {n : ℕ} {ε : ℝ} (hε : 0<ε)
    {z : Spatial n×ℝ} (hz : actualMollifier n ε z≠0) :
    ‖z.1‖<ε ∧ |z.2|<ε^2 := by
  have hb : actualBaseMollifier n (actualParaUnscale ε z)≠0 := by
    intro h;exact hz (by simp [actualMollifier,h])
  have hs : actualParaUnscale ε z∈Function.support (actualBaseMollifier n) := hb
  rw [actualBaseMollifier,(actualBaseBump n).support_normed_eq,mem_ball,dist_zero_right] at hs
  change ‖actualParaUnscale ε z‖<(1:ℝ)/2 at hs
  rw [actualParaUnscale,Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε,
    Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos (sq_pos_of_pos hε)] at hs
  have h := max_lt_iff.mp hs
  constructor
  · have hh : ‖z.1‖<ε/2 := by
      have := (mul_lt_mul_of_pos_left h.1 hε)
      field_simp [hε.ne'] at this
      linarith
    linarith
  · have hh := mul_lt_mul_of_pos_left h.2 (sq_pos_of_pos hε)
    field_simp [hε.ne'] at hh
    nlinarith

theorem actualMollifier_compact {n : ℕ} {ε : ℝ} (hε : 0<ε) :
    HasCompactSupport (actualMollifier n ε) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Spatial n×ℝ) (max ε (ε^2))) ?_
  intro z hz
  have h := actualMollifier_support_radius hε hz
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
  exact max_le_max h.1.le h.2.le

theorem actualMollifier_radius_zero {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (z : Spatial n×ℝ) (hz : ε≤parabolicRadius z.1 z.2) :
    actualMollifier n ε z=0 := by
  by_contra hn
  have h := actualMollifier_support_radius hε hn
  exact hz.not_gt (max_lt_iff.mpr ⟨h.1,(sqrt_abs_lt_iff hε).2 h.2⟩)

theorem actualMollifier_bound (n : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ ε>0,∀ z,actualMollifier n ε z≤C*(ε^(n+2))⁻¹ := by
  obtain ⟨M,hM⟩ := (actualBaseMollifier_compact n).exists_bound_of_continuous
    (actualBaseMollifier_contDiff n).continuous
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro ε hε z
  have h := (le_abs_self (actualBaseMollifier n (actualParaUnscale ε z))).trans
    ((hM (actualParaUnscale ε z)).trans (le_max_left M (1:ℝ)))
  unfold actualMollifier
  calc
    _≤(ε^(n+2))⁻¹*max M 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _=_ := mul_comm _ _

theorem actualParaUnscale_map_volume {n : ℕ} {ε : ℝ} (hε : 0<ε) :
    Measure.map (@actualParaUnscale n ε) volume =
      ENNReal.ofReal (ε^(n+2)) • (volume : Measure (Spatial n×ℝ)) := by
  let f (x : Spatial n) := ε⁻¹ • x
  let g (t : ℝ) := (ε^2)⁻¹ • t
  have hf : Measurable f := by unfold f;fun_prop
  have hg : Measurable g := by unfold g;fun_prop
  have he : @actualParaUnscale n ε=Prod.map f g := rfl
  change Measure.map (@actualParaUnscale n ε) ((volume : Measure (Spatial n)).prod (volume : Measure ℝ))=
    ENNReal.ofReal (ε^(n+2)) • ((volume : Measure (Spatial n)).prod (volume : Measure ℝ))
  rw [he,←Measure.map_prod_map (volume : Measure (Spatial n)) (volume : Measure ℝ) hf hg]
  have hF := Measure.map_addHaar_smul (volume : Measure (Spatial n)) (r:=ε⁻¹) (inv_ne_zero hε.ne')
  have hG := Measure.map_addHaar_smul (volume : Measure ℝ) (r:=(ε^2)⁻¹) (inv_ne_zero (pow_ne_zero 2 hε.ne'))
  change (Measure.map f (volume : Measure (Spatial n))).prod (Measure.map g (volume : Measure ℝ))=_
  rw [show Measure.map f (volume : Measure (Spatial n))=
      ENNReal.ofReal (ε^n) • (volume : Measure (Spatial n)) by
        simpa [f,abs_of_nonneg (pow_nonneg hε.le n),inv_pow,inv_inv,finrank_euclideanSpace,Fintype.card_fin] using hF,
    show Measure.map g (volume : Measure ℝ)=
      ENNReal.ofReal (ε^2) • (volume : Measure ℝ) by
        simpa [g,abs_of_nonneg (sq_nonneg ε),inv_inv,Module.finrank_self] using hG,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ←ENNReal.ofReal_mul (pow_nonneg hε.le _),←pow_add]

theorem actualMollifier_integral {n : ℕ} {ε : ℝ} (hε : 0<ε) :
    (∫ z,actualMollifier n ε z)=1 := by
  have hU : Measurable (@actualParaUnscale n ε) := by unfold actualParaUnscale;fun_prop
  unfold actualMollifier
  rw [integral_const_mul,←integral_map hU.aemeasurable
    (actualBaseMollifier_contDiff n).continuous.measurable.aestronglyMeasurable,
    actualParaUnscale_map_volume hε,integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hε.le _),actualBaseMollifier_integral,smul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ hε.ne')

end Caloric.Actual
