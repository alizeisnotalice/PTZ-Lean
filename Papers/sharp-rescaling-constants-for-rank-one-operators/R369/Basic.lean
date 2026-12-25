import Mathlib

/-!
# R369: Sharp Rescaling Constants for Rank-One Operators — Basic Definitions

Core definitions from Section 1 of Peng–Tang–Zheng (*Sharp Rescaling Constants
for Rank-One Operators*):
- Rank-one operator factorization `⟨x, β_n • ψ_n⟩ • (α_n • φ_n) = (α_n * star β_n) • ⟨x, ψ_n⟩ • φ_n`
- Bessel bound `b(f) = sup_{‖x‖ = 1} ∑ n, ‖⟨x, f_n⟩‖²`
- Unconditional norm `C = sup_{‖x‖ = ‖y‖ = 1} ∑ n, |m_n| * |⟨x, ψ_n⟩| * |⟨y, φ_n⟩|`
- Optimal rescaling cost `B = inf_{α_n * star β_n = m_n} max(b(α • φ), b(β • ψ))`
- Elementary Cauchy–Schwarz lower bound `C ≤ B`
- Sharp constants `K_pq`, `K_real = π / 2`, `K_complex = 4 / π`
-/

noncomputable section

namespace R369

open scoped BigOperators RealInnerProductSpace ComplexConjugate

/-- Real Gaussian first-moment constant `c_R = √(2 / π)`. -/
def cReal : ℝ := Real.sqrt (2 / Real.pi)

/-- Complex Gaussian first-moment constant `c_C = √π / 2`. -/
def cComplex : ℝ := Real.sqrt Real.pi / 2

/-- Universal sharp rescaling constant over `ℝ`: `K_R = π / 2`. -/
def KReal : ℝ := Real.pi / 2

/-- Universal sharp rescaling constant over `ℂ`: `K_C = 4 / π`. -/
def KComplex : ℝ := 4 / Real.pi

/-- Finite-dimensional sharp rescaling constant `K_{p,q} = 1 / (√(p*q) * μ_p * μ_q)`. -/
def Kpq (p q : ℕ) (μp μq : ℝ) : ℝ :=
  1 / (Real.sqrt ((p : ℝ) * (q : ℝ)) * μp * μq)

lemma cReal_pos : 0 < cReal := by
  unfold cReal
  exact Real.sqrt_pos.mpr (by positivity)

lemma cComplex_pos : 0 < cComplex := by
  unfold cComplex
  positivity

lemma cReal_sq : cReal ^ 2 = 2 / Real.pi := by
  unfold cReal
  exact Real.sq_sqrt (by positivity)

lemma cComplex_sq : cComplex ^ 2 = Real.pi / 4 := by
  unfold cComplex
  rw [div_pow, Real.sq_sqrt (Real.pi_pos.le)]
  norm_num

lemma KReal_eq_inv_cReal_sq : KReal = 1 / cReal ^ 2 := by
  rw [KReal, cReal_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma KComplex_eq_inv_cComplex_sq : KComplex = 1 / cComplex ^ 2 := by
  rw [KComplex, cComplex_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma KReal_pos : 0 < KReal := by
  unfold KReal
  positivity

lemma KComplex_pos : 0 < KComplex := by
  unfold KComplex
  positivity

lemma Kpq_pos {p q : ℕ} {μp μq : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hμp : 0 < μp) (hμq : 0 < μq) : 0 < Kpq p q μp μq := by
  unfold Kpq
  have hpq : 0 < (p : ℝ) * (q : ℝ) := by positivity
  positivity

/-! ### Rank-One Factorization (Equation (1.1)) -/

/-- Equation (1.1) over `ℂ`: with inner product linear in the first argument (or equivalently
conjugate-linear in the second argument), rescaling `a_n = α_n • φ_n` and `b_n = β_n • ψ_n` with
`α_n * conj β_n = m_n` reproduces the rank-one operator `T_n x = m_n • ⟨x, ψ_n⟩ • φ_n`.

In Mathlib, `inner ℂ x y` is conjugate-linear in `x` and linear in `y`, so we pass the bilinear
pairing directly as `inner_first : H₁ → H₁ → ℂ` with `inner_first x (β • ψ) = conj β * inner_first x ψ`.
-/
theorem rank_one_factorization_complex
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℂ H₁] [AddCommGroup H₂] [Module ℂ H₂]
    (inner_first : H₁ → H₁ → ℂ)
    (h_conj_right : ∀ x y (β : ℂ), inner_first x (β • y) = conj β * inner_first x y)
    {m α β : ℂ} (hfac : α * conj β = m) (φ : H₂) (ψ : H₁) (x : H₁) :
    inner_first x (β • ψ) • (α • φ) = (m * inner_first x ψ) • φ := by
  rw [h_conj_right, smul_smul, ← hfac]
  ring_nf

/-- Equation (1.1) over `ℝ`: rescaling `a_n = α_n • φ_n` and `b_n = β_n • ψ_n` with `α_n * β_n = m_n`
reproduces the rank-one operator `T_n x = m_n • ⟪x, ψ_n⟫_ℝ • φ_n`. -/
theorem rank_one_factorization_real
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {m α β : ℝ} (hfac : α * β = m) (φ : H₂) (ψ : H₁) (x : H₁) :
    ⟪x, β • ψ⟫ • (α • φ) = (m * ⟪x, ψ⟫) • φ := by
  rw [inner_smul_right, smul_smul, ← hfac]
  congr 1
  ring

/-! ### Finite-Family Norms: Bessel Bound, `C`, and `B` -/

section FiniteFamily

variable {ι : Type*} [Fintype ι]

/-- Squared Bessel sum of a finite family at a vector `x`: `∑ n, |⟨x, f_n⟩|²`. -/
def besselSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) (x : H) : ℝ :=
  ∑ n : ι, (⟪x, f n⟫) ^ 2

/-- Upper Bessel bound `b(f) = sup_{‖x‖ = 1} ∑ n, |⟨x, f_n⟩|²` for a finite family in a real
inner product space. -/
def besselBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) : ℝ :=
  sSup {s : ℝ | ∃ x : H, ‖x‖ = 1 ∧ s = besselSum f x}

/-- Unconditional sum for a fixed pair of vectors `(x, y)`:
`∑ n, |m_n| * |⟨x, ψ_n⟩| * |⟨y, φ_n⟩|`. -/
def uncondSum {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m : ι → ℝ) (ψ : ι → H₁) (φ : ι → H₂) (x : H₁) (y : H₂) : ℝ :=
  ∑ n : ι, |m n| * |⟪x, ψ n⟫| * |⟪y, φ n⟫|

/-- Unconditional norm `C = sup_{‖x‖ = ‖y‖ = 1} ∑ n, |m_n| * |⟨x, ψ_n⟩| * |⟨y, φ_n⟩|`. -/
def uncondNorm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m : ι → ℝ) (ψ : ι → H₁) (φ : ι → H₂) : ℝ :=
  sSup {s : ℝ | ∃ (x : H₁) (y : H₂), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ s = uncondSum m ψ φ x y}

/-- Admissible real factorization `(α, β)` with `α_n * β_n = m_n`. -/
def IsAdmissibleReal (m α β : ι → ℝ) : Prop :=
  ∀ n : ι, α n * β n = m n

/-- Optimal rescaling cost `B = inf_{α_n β_n = m_n} max(b(α • φ), b(β • ψ))`. -/
def rescalingCost {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m : ι → ℝ) (ψ : ι → H₁) (φ : ι → H₂) : ℝ :=
  sInf {M : ℝ | ∃ α β : ι → ℝ, IsAdmissibleReal m α β ∧
    M = max (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n))}

lemma besselSum_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) (x : H) : 0 ≤ besselSum f x := by
  unfold besselSum
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma besselSum_le_of_norm_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) {x : H} (hx : ‖x‖ = 1) :
    besselSum f x ≤ ∑ n : ι, ‖f n‖ ^ 2 := by
  unfold besselSum
  refine Finset.sum_le_sum (fun n _ => ?_)
  have h := abs_real_inner_le_norm x (f n)
  rw [hx, one_mul] at h
  calc
    (⟪x, f n⟫) ^ 2 = |⟪x, f n⟫| ^ 2 := (sq_abs _).symm
    _ ≤ ‖f n‖ ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪x, f n⟫]) h

lemma besselSet_bddAbove {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) :
    BddAbove {s : ℝ | ∃ x : H, ‖x‖ = 1 ∧ s = besselSum f x} :=
  ⟨∑ n : ι, ‖f n‖ ^ 2, fun _ ⟨_, hx, hs⟩ => hs ▸ besselSum_le_of_norm_eq_one f hx⟩

lemma besselSum_le_besselBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) {x : H} (hx : ‖x‖ = 1) :
    besselSum f x ≤ besselBound f :=
  le_csSup (besselSet_bddAbove f) ⟨x, hx, rfl⟩

lemma besselBound_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ι → H) (hunit : ∃ x : H, ‖x‖ = 1) :
    0 ≤ besselBound f := by
  rcases hunit with ⟨x, hx⟩
  exact le_trans (besselSum_nonneg f x) (besselSum_le_besselBound f hx)

/-- Pointwise Cauchy–Schwarz inequality for any admissible factorization:
`∑ n, |m_n| * |⟨x, ψ_n⟩| * |⟨y, φ_n⟩| ≤ √(besselSum (β • ψ) x) * √(besselSum (α • φ) y)`. -/
theorem uncondSum_le_sqrt_besselSum_mul
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m α β : ι → ℝ) (hfac : IsAdmissibleReal m α β)
    (ψ : ι → H₁) (φ : ι → H₂) (x : H₁) (y : H₂) :
    uncondSum m ψ φ x y ≤
      Real.sqrt (besselSum (fun n => β n • ψ n) x) *
      Real.sqrt (besselSum (fun n => α n • φ n) y) := by
  have hrewrite : uncondSum m ψ φ x y =
      ∑ n : ι, |⟪x, β n • ψ n⟫| * |⟪y, α n • φ n⟫| := by
    unfold uncondSum
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul, ← hfac n, abs_mul]
    ring
  rw [hrewrite]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun n => |⟪x, β n • ψ n⟫|) (fun n => |⟪y, α n • φ n⟫|)
  have hsq1 : ∑ n : ι, |⟪x, β n • ψ n⟫| ^ 2 = besselSum (fun n => β n • ψ n) x := by
    unfold besselSum
    refine Finset.sum_congr rfl (fun n _ => sq_abs _)
  have hsq2 : ∑ n : ι, |⟪y, α n • φ n⟫| ^ 2 = besselSum (fun n => α n • φ n) y := by
    unfold besselSum
    refine Finset.sum_congr rfl (fun n _ => sq_abs _)
  rw [hsq1, hsq2] at hcs
  have hnonneg : 0 ≤ ∑ n : ι, |⟪x, β n • ψ n⟫| * |⟪y, α n • φ n⟫| :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    ∑ n : ι, |⟪x, β n • ψ n⟫| * |⟪y, α n • φ n⟫|
        = Real.sqrt ((∑ n : ι, |⟪x, β n • ψ n⟫| * |⟪y, α n • φ n⟫|) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
    _ ≤ Real.sqrt (besselSum (fun n => β n • ψ n) x *
          besselSum (fun n => α n • φ n) y) := Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (besselSum (fun n => β n • ψ n) x) *
        Real.sqrt (besselSum (fun n => α n • φ n) y) :=
          Real.sqrt_mul (besselSum_nonneg _ x) _

/-- The geometric mean of two nonnegative reals is bounded by their maximum. -/
lemma sqrt_mul_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a * Real.sqrt b ≤ max a b := by
  have hm : 0 ≤ max a b := le_trans ha (le_max_left a b)
  calc
    Real.sqrt a * Real.sqrt b
        ≤ Real.sqrt (max a b) * Real.sqrt (max a b) :=
          mul_le_mul (Real.sqrt_le_sqrt (le_max_left a b))
                     (Real.sqrt_le_sqrt (le_max_right a b))
                     (Real.sqrt_nonneg b) (Real.sqrt_nonneg _)
    _ = max a b := Real.mul_self_sqrt hm

/-- For every admissible factorization `(α, β)` and every unit pair `(x, y)`,
`uncondSum m ψ φ x y ≤ max (besselBound (α • φ)) (besselBound (β • ψ))`. -/
theorem uncondSum_le_max_besselBound
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m α β : ι → ℝ) (hfac : IsAdmissibleReal m α β)
    (ψ : ι → H₁) (φ : ι → H₂)
    {x : H₁} {y : H₂} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    uncondSum m ψ φ x y ≤
      max (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n)) := by
  have h1 := uncondSum_le_sqrt_besselSum_mul m α β hfac ψ φ x y
  have hb1 : besselSum (fun n => β n • ψ n) x ≤ besselBound (fun n => β n • ψ n) :=
    besselSum_le_besselBound _ hx
  have hb2 : besselSum (fun n => α n • φ n) y ≤ besselBound (fun n => α n • φ n) :=
    besselSum_le_besselBound _ hy
  have h2 : Real.sqrt (besselSum (fun n => β n • ψ n) x) *
      Real.sqrt (besselSum (fun n => α n • φ n) y) ≤
      Real.sqrt (besselBound (fun n => β n • ψ n)) *
      Real.sqrt (besselBound (fun n => α n • φ n)) :=
    mul_le_mul (Real.sqrt_le_sqrt hb1) (Real.sqrt_le_sqrt hb2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h3 := sqrt_mul_le_max
    (le_trans (besselSum_nonneg _ x) hb1)
    (le_trans (besselSum_nonneg _ y) hb2)
  rw [max_comm] at h3
  exact le_trans h1 (le_trans h2 h3)

/-- Section 1 elementary lower bound: `C ≤ B` for every finite family with nonempty unit spheres
and at least one admissible factorization. -/
theorem uncondNorm_le_rescalingCost
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m : ι → ℝ) (ψ : ι → H₁) (φ : ι → H₂)
    (hunit1 : ∃ x : H₁, ‖x‖ = 1) (hunit2 : ∃ y : H₂, ‖y‖ = 1) :
    uncondNorm m ψ φ ≤ rescalingCost m ψ φ := by
  have hC_le : ∀ α β : ι → ℝ, IsAdmissibleReal m α β →
      uncondNorm m ψ φ ≤
        max (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n)) := by
    intro α β hfac
    unfold uncondNorm
    rcases hunit1 with ⟨x₀, hx₀⟩
    rcases hunit2 with ⟨y₀, hy₀⟩
    refine csSup_le ⟨uncondSum m ψ φ x₀ y₀, x₀, y₀, hx₀, hy₀, rfl⟩ ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact uncondSum_le_max_besselBound m α β hfac ψ φ hx hy
  have hne : {M : ℝ | ∃ α β : ι → ℝ, IsAdmissibleReal m α β ∧
      M = max (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n))}.Nonempty :=
    ⟨_, m, fun _ => 1, fun n => mul_one (m n), rfl⟩
  unfold rescalingCost
  refine le_csInf hne ?_
  rintro _ ⟨α, β, hfac, rfl⟩
  exact hC_le α β hfac

end FiniteFamily

end R369
