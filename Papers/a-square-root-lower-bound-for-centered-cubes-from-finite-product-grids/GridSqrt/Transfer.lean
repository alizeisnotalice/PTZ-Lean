import GridSqrt.GridGeometry
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Filter.Finite

/-! Finite atom to actual L¹ bump transfer foundation. Explicit cube
approximants suffice; smoothness is not needed for the weak constant.
Draft, no kernel PASS asserted. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Real Finset Filter
open scoped ENNReal BigOperators Topology

/-- Continuity from below receiver for eventual inclusion a.e.;
no regularity or convergence of total integrals is assumed. -/
theorem measure_le_of_eventual_mem {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : Set Ω) (S : ℕ→Set Ω) (C : ℝ≥0∞)
    (hE : ∀ᵐ x ∂μ, x∈E → ∀ᶠ k in atTop,x∈S k)
    (hS : ∀ k,μ (S k)≤C) : μ E≤C := by
  let T (N : ℕ) := {x | ∀ k≥N,x∈S k}
  have ht : Monotone T := by
    intro a b hab x hx k hk
    exact hx k (hab.trans hk)
  have hs : ∀ N, μ (T N)≤C := fun N =>
    (measure_mono (show T N⊆S N from fun x hx=>hx N le_rfl)).trans (hS N)
  have he : E ≤ᵐ[μ] ⋃ N,T N := by
    filter_upwards [hE] with x hx hxe
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hx hxe)
    exact mem_iUnion.mpr ⟨N,hN⟩
  refine (measure_mono_ae he).trans ?_
  rw [ht.measure_iUnion]
  exact iSup_le hs

theorem cube_volume {n : ℕ} (x : Point n) {b : ℝ} (hb : 0<b) :
    volume (cube b x)=ENNReal.ofReal (b^n) := by
  unfold cube
  rw [volume_pi_pi]
  simp_rw [Real.volume_Icc,show ∀ i, x i+b/2-(x i-b/2)=b from by intro;ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow hb.le]

def bump {n : ℕ} (r : ℝ) (y : Point n) : Point n→ℝ :=
  (cube r y).indicator (fun _=>(r^n)⁻¹)

theorem bump_nonneg {n : ℕ} {r : ℝ} (hr : 0<r) (y x : Point n) :
    0≤bump r y x := by
  by_cases hx : x∈cube r y
  · simp [bump,Set.indicator_of_mem hx,inv_nonneg,pow_nonneg hr.le]
  · simp [bump,Set.indicator_of_notMem hx]

theorem bump_integrable {n : ℕ} {r : ℝ} (hr : 0<r) (y : Point n) :
    Integrable (bump r y) volume := by
  unfold bump
  apply (integrable_indicator_iff (cube_measurable r y)).mpr
  apply integrableOn_const
  · rw [cube_volume y hr]
    exact ENNReal.ofReal_ne_top
  · finiteness

theorem bump_integral {n : ℕ} {r : ℝ} (hr : 0<r) (y : Point n) :
    ∫ x,bump r y x ∂volume=1 := by
  unfold bump
  rw [integral_indicator_const _ (cube_measurable r y),Measure.real,
    cube_volume y hr,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    mul_inv_cancel₀ (pow_pos hr _).ne']

def smoothGrid {n : ℕ} (m : ℕ) (r : ℝ) (d : Point n) (x : Point n) : ℝ :=
  ((m:ℝ)⁻¹)^n * ∑ k : Label n m,bump r (gridPoint d k) x

theorem smoothGrid_nonneg {n : ℕ} {m : ℕ} {r : ℝ} (hr : 0<r) (d x : Point n) :
    0≤smoothGrid m r d x := by
  unfold smoothGrid
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _=>bump_nonneg hr _ _)

theorem smoothGrid_integrable {n : ℕ} {m : ℕ} {r : ℝ} (hr : 0<r) (d : Point n) :
    Integrable (smoothGrid m r d) volume := by
  exact (integrable_finsetSum Finset.univ (fun k _=>bump_integrable hr (gridPoint d k))).const_mul _

theorem smoothGrid_L1 {n : ℕ} {m : ℕ} {r : ℝ} (hm : 0<m) (hr : 0<r) (d : Point n) :
    (∫ x,|smoothGrid m r d x| ∂volume)=1 := by
  simp_rw [abs_of_nonneg (smoothGrid_nonneg hr d _)]
  unfold smoothGrid
  rw [integral_const_mul,integral_finsetSum _ (fun k _=>bump_integrable hr (gridPoint d k))]
  simp_rw [bump_integral hr]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,nsmul_eq_mul,mul_one]
  rw [←mul_pow,inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m:ℝ)≠0),one_pow]

/-- Product-Lebesgue hyperplane nullity, using one coordinate singleton. -/
theorem coord_hyperplane_null {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {x : Point n | x i=c}=0 := by
  let A (k : Fin n) : Set ℝ := if k=i then {c} else univ
  have he : {x : Point n | x i=c}=univ.pi A := by
    ext x
    constructor
    · intro hx k hk
      by_cases h : k=i
      · subst k;simpa [A] using hx
      · simp [A,h]
    · intro hx
      have hh := hx i (mem_univ _)
      simpa [A] using hh
  rw [he,volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [A]

/-- Avoid both faces on every coordinate. -/
def awayBoundary {n : ℕ} (b : ℝ) (x y : Point n) : Prop :=
  ∀ i, y i≠x i-b/2 ∧ y i≠x i+b/2

theorem ae_awayBoundary {n : ℕ} (b : ℝ) (y : Point n) :
    ∀ᵐ x ∂volume, awayBoundary b x y := by
  have hi (i : Fin n) : ∀ᵐ x : Point n ∂volume,
      y i≠x i-b/2 ∧ y i≠x i+b/2 := by
    have h₁ : ∀ᵐ x : Point n ∂volume, x i≠y i+b/2 := by
      rw [ae_iff]
      simpa using coord_hyperplane_null i (y i+b/2)
    have h₂ : ∀ᵐ x : Point n ∂volume, x i≠y i-b/2 := by
      rw [ae_iff]
      simpa using coord_hyperplane_null i (y i-b/2)
    filter_upwards [h₁,h₂] with x hx₁ hx₂
    exact ⟨fun h=>hx₁ (by linarith),fun h=>hx₂ (by linarith)⟩
  exact ae_all_iff.mpr hi

/-- For a center avoiding the two faces, all sufficiently small bump
cubes around the atom are either contained in the test cube or disjoint
from it. This is literal geometry of actual cubes. -/
theorem cube_small_contains_or_disjoint {n : ℕ} {b : ℝ} {x y : Point n}
    (hb : 0<b) (haway : awayBoundary b x y)
    {r : ℝ} (hr : 0<r)
    (hmarg : ∀ i, r/2 < |y i-(x i-b/2)| ∧ r/2 < |y i-(x i+b/2)|) :
    if y∈cube b x then cube r y⊆cube b x
      else Disjoint (cube r y) (cube b x) := by
  classical
  split_ifs with hy
  · intro z hz i hi
    obtain ⟨hyl,hyu⟩ := hy i (mem_univ _)
    obtain ⟨hzl,hzu⟩ := hz i (mem_univ _)
    obtain ⟨hl,hu⟩ := hmarg i
    rw [abs_of_nonneg (sub_nonneg.mpr hyl)] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr hyu)] at hu
    exact ⟨by linarith,by linarith⟩
  · rw [Set.disjoint_left]
    intro z hz hzb
    apply hy
    intro i hi
    obtain ⟨hzl,hzu⟩ := hz i (mem_univ _)
    obtain ⟨hzbl,hzbu⟩ := hzb i (mem_univ _)
    obtain ⟨hl,hu⟩ := hmarg i
    constructor
    · by_contra! hh
      rw [abs_of_neg (sub_neg.mpr hh)] at hl
      linarith
    · by_contra! hh
      rw [abs_of_pos (sub_pos.mpr hh)] at hu
      linarith

/-- Exact test integral of one bump, when inside or disjoint. -/
theorem bump_test_exact {n : ℕ} {b r : ℝ} {x y : Point n}
    (hr : 0<r) (h : if y∈cube b x then cube r y⊆cube b x
      else Disjoint (cube r y) (cube b x)) :
    (∫ z in cube b x,bump r y z ∂volume)=
      if y∈cube b x then 1 else 0 := by
  classical
  unfold bump
  rw [setIntegral_indicator (cube_measurable r y)]
  by_cases hy : y∈cube b x
  · rw [if_pos hy] at h ⊢
    rw [inter_eq_right.mpr h]
    rw [setIntegral_const,Measure.real,cube_volume y hr,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_inv_cancel₀ (pow_pos hr _).ne']
  · rw [if_neg hy] at h ⊢
    rw [Set.disjoint_iff_inter_eq_empty.mp h.symm,MeasureTheory.setIntegral_empty]

end GridSqrt
