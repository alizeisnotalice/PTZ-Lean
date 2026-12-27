import Caloric.ActualOpeningThreshold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-! Literal space–time Taylor error and cutoff-gradient bounds for the
area loss, with constants independent of the mollification and opening. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace
namespace Caloric.Actual
open Set Real Filter Metric

theorem compact_fderiv_bound {n : ℕ} {ψ : OrdinaryST n→ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ,0≤C ∧ ∀ z,‖fderiv ℝ ψ z‖≤C := by
  obtain ⟨C,hC⟩ := (hψ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hψc.fderiv (𝕜:=ℝ))
  exact ⟨max 0 C,le_max_left _ _,fun z=>(hC z).trans (le_max_right _ _)⟩

/-- Global quadratic Taylor bound for a genuine twice smooth compact
cutoff, by two ordinary mean value inequalities. -/
theorem compact_ordinary_taylor {n : ℕ} {ψ : OrdinaryST n→ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ,0≤C ∧ ∀ z w,
      |ψ w-ψ z-fderiv ℝ ψ z (w-z)|≤C*‖w-z‖^2 := by
  have hD := hψ.fderiv_right (m:=1) (by norm_num)
  obtain ⟨C,hC,hBound⟩ : ∃ C:ℝ,0≤C ∧ ∀ z,
      ‖fderiv ℝ (fderiv ℝ ψ) z‖≤C := by
    obtain ⟨A,hA⟩ := (hD.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
      ((hψc.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ))
    exact ⟨max 0 A,le_max_left _ _,fun z=>(hA z).trans (le_max_right _ _)⟩
  refine ⟨C,hC,?_⟩
  intro z w
  have hLip (x y : OrdinaryST n) :
      ‖fderiv ℝ ψ x-fderiv ℝ ψ y‖≤C*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (s:=univ)
      (fun x _=>hD.differentiable (by norm_num) x) (fun x _=>hBound x)
      convex_univ (mem_univ y) (mem_univ x)
  let R (x : OrdinaryST n) := ψ x-ψ z-fderiv ℝ ψ z (x-z)
  have hR (x : OrdinaryST n) : HasFDerivAt R (fderiv ℝ ψ x-fderiv ℝ ψ z) x := by
    have hL := (fderiv ℝ ψ z).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
    convert (((hψ.differentiable (by norm_num) x).hasFDerivAt.sub_const (ψ z)).sub hL) using 1
    · rfl
    · simp
  have hBoundR : ∀ x∈segment ℝ z w,‖fderiv ℝ R x‖≤C*‖w-z‖ := by
    intro x hx
    rw [(hR x).fderiv]
    exact (hLip x z).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hC)
  have hh := (convex_segment (𝕜:=ℝ) z w).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>(hR x).differentiableAt) hBoundR
    (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  simpa [R,Real.norm_eq_abs,pow_two,mul_assoc] using hh

def contactB {n : ℕ} (ψ v : OrdinaryST n→ℝ) (z : OrdinaryST n) : ℝ :=
  -⟪spatialGradient ψ z,spatialGradient v z⟫_ℝ+timeDerivative ψ z*v z

/-- True Taylor formula for the graph contact map, using the slope
constraint to bound positive temporal displacement. -/
theorem contactMap_taylor_bound {n : ℕ} {ψ : OrdinaryST n→ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : OrdinaryST n→ℝ) {a : ℝ},
      0<a → ∀ z,0<v z → ‖spatialGradient v z‖^2≤2*a*v z →
      |ψ (contactMap v a z)-ψ z-contactB ψ v z/a|≤
        C*(‖spatialGradient v z‖^2+v z^2)/a^2 := by
  obtain ⟨C,hC,hT⟩ := compact_ordinary_taylor hψ hψc
  obtain ⟨D,hD,hD'⟩ := compact_fderiv_bound (hψ.of_le (by norm_num)) hψc
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro v a ha z hv hs
  let p := spatialGradient v z
  let Δ := contactMap v a z-z
  have hΔ : Δ=(-a⁻¹•p,v z/a-‖p‖^2/(2*a^2)) := by
    ext <;> simp [Δ,contactMap,p,div_eq_mul_inv,sub_eq_add_neg,add_comm,add_assoc]
  have ht0 : 0≤Δ.2 := by
    rw [hΔ]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*a^2)).mpr
    field_simp [ha.ne']
    nlinarith
  have ht : Δ.2≤v z/a := by
    rw [hΔ]
    exact sub_le_self _ (by positivity)
  have hΔnorm : ‖Δ‖^2≤(‖p‖^2+v z^2)/a^2 := by
    have h1 : ‖Δ.1‖≤‖p‖/a := by
      rw [hΔ]
      simp [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ha,div_eq_mul_inv,mul_comm]
    have h2 : ‖Δ.2‖≤v z/a := by rwa [Real.norm_eq_abs,abs_of_nonneg ht0]
    rw [Prod.norm_def]
    have hh : max ‖Δ.1‖ ‖Δ.2‖≤√(‖p‖^2+v z^2)/a := by
      apply max_le_iff.mpr
      constructor
      · refine h1.trans (div_le_div_of_nonneg_right ?_ ha.le)
        apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
        linarith [sq_nonneg (v z)]
      · refine h2.trans (div_le_div_of_nonneg_right ?_ ha.le)
        apply (Real.le_sqrt hv.le (by positivity)).mpr
        linarith [sq_nonneg ‖p‖]
    calc
      _ ≤ (√(‖p‖^2+v z^2)/a)^2 := pow_le_pow_left₀ (by positivity) hh 2
      _ = _ := by rw [div_pow,Real.sq_sqrt (by positivity)]
  have hDer : fderiv ℝ ψ z Δ=
      contactB ψ v z/a-timeDerivative ψ z*‖p‖^2/(2*a^2) := by
    rw [fderiv_spaceTime_split (hψ.differentiable (by norm_num) z),hΔ]
    unfold contactB
    simp only [real_inner_smul_right]
    unfold p
    field_simp [ha.ne']
    ring
  have hTime : |timeDerivative ψ z|≤D := by
    change ‖fderiv ℝ ψ z (timeIn n 1)‖≤D
    refine ((fderiv ℝ ψ z).le_opNorm (timeIn n 1)).trans ?_
    simpa using hD' z
  have hErr := hT z (contactMap v a z)
  change |ψ (contactMap v a z)-ψ z-fderiv ℝ ψ z Δ|≤C*‖Δ‖^2 at hErr
  have heq : ψ (contactMap v a z)-ψ z-contactB ψ v z/a=
      (ψ (contactMap v a z)-ψ z-fderiv ℝ ψ z Δ)-
        timeDerivative ψ z*‖p‖^2/(2*a^2) := by rw [hDer];ring
  rw [heq]
  calc
    _ ≤ |ψ (contactMap v a z)-ψ z-fderiv ℝ ψ z Δ|+
        |timeDerivative ψ z*‖p‖^2/(2*a^2)| := abs_sub _ _
    _ ≤ C*((‖p‖^2+v z^2)/a^2)+D*‖p‖^2/(2*a^2) := by
      apply add_le_add (hErr.trans (mul_le_mul_of_nonneg_left hΔnorm hC))
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖p‖),abs_of_pos (by positivity : (0:ℝ)<2*a^2)]
      gcongr
    _ ≤ _ := by
      field_simp [ha.ne']
      nlinarith [mul_nonneg hD (sq_nonneg ‖p‖),mul_nonneg hD (sq_nonneg (v z))]

/-- The actual derivative of the square of a nonnegative cutoff has
a square-root bound, not a separately postulated weighting. -/
theorem contactB_square_bound {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∃ C : ℝ,0≤C ∧ ∀ v : OrdinaryST n→ℝ,∀ z,
      |contactB (fun w=>φ w^2) v z|≤
        C*√((φ z)^2)*√(‖spatialGradient v z‖^2+v z^2) := by
  obtain ⟨J,hJ,hJ'⟩ := compact_fderiv_bound (hφ.of_le (by norm_num)) hφc
  refine ⟨4*J,by positivity,?_⟩
  intro v z
  let ψ : OrdinaryST n→ℝ := fun w=>φ w^2
  have hD : fderiv ℝ ψ z= (2*φ z) • fderiv ℝ φ z := by
    have hh := (hφ.differentiable (by norm_num) z).hasFDerivAt.pow 2
    simpa [ψ,pow_one] using hh.fderiv
  have hψ : DifferentiableAt ℝ ψ z := ((hφ.pow 2).differentiable (by norm_num) z)
  have hc : contactB ψ v z=fderiv ℝ ψ z (-spatialGradient v z,v z) := by
    rw [fderiv_spaceTime_split hψ]
    simp [contactB,inner_neg_right]
  have hn : ‖((-spatialGradient v z,v z):OrdinaryST n)‖≤
      √(‖spatialGradient v z‖^2+v z^2) := by
    rw [Prod.norm_def,norm_neg,Real.norm_eq_abs]
    apply max_le_iff.mpr
    constructor
    · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      linarith [sq_nonneg (v z)]
    · apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      rw [sq_abs]
      linarith [sq_nonneg ‖spatialGradient v z‖]
  rw [hc,←Real.norm_eq_abs,hD]
  rw [Real.sqrt_sq_eq_abs]
  calc
    _ ≤ ‖(2*φ z) • fderiv ℝ φ z‖*‖((-spatialGradient v z,v z):OrdinaryST n)‖ :=
      ((2*φ z) • fderiv ℝ φ z).le_opNorm _
    _ ≤ (2*|φ z| *J)*√(‖spatialGradient v z‖^2+v z^2) := by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      gcongr
      exact hJ' z
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (abs_nonneg (φ z)) hJ)
        (Real.sqrt_nonneg (‖spatialGradient v z‖^2+v z^2))
      nlinarith

end Caloric.Actual
