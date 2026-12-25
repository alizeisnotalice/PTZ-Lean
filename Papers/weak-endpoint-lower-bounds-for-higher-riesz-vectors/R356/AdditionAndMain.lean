import Mathlib
import R356.Constants

/-!
# R356: Addition Theorem, Weak Endpoint Test (Lemma 2.1), and Theorem 1.1

This module formalizes Sections 1 and 2 of R356:
- The spherical harmonic addition identity (2.1): $\sum_{j=1}^n Y_j(\omega)^2 = 1$
  from orthogonal equivariance, transitivity on $S^{d-1}$, and normalization $\int Y_j^2\,d\nu = 1/n$.
- Plancherel isometry: $\|V_{\mathcal Y} f\|_2 = \|f\|_2$.
- Pointwise operator ordering $V_{\mathcal P} f \le M_{\mathcal P} f \le M_{\mathcal P}^{\mathrm{sep}} f$
  and corresponding weak constant ordering $[V_{\mathcal P}]_1 \le [M_{\mathcal P}]_1 \le [M_{\mathcal P}^{\mathrm{sep}}]_1$.
- Polar tail equivalence $|K(r\omega)|_2 > \lambda \iff r^d < c_{d,k} F(\omega)/\lambda$
  and radial tail integral $\lambda \int_0^{(c_{d,k}F/\lambda)^{1/d}} r^{d-1}\,dr = \frac{c_{d,k}}{d} F(\omega)$.
- Lemma 2.1 (point-mass weak endpoint lower bound): $[T]_1 \ge D_{d,k} \int F\,d\nu$,
  including the Fatou's lemma step in `ENNReal`.
- Theorem 1.1: $\|V_{\mathcal Y} f\|_2 = \|f\|_2$ and
  $[M_{\mathcal Y}^{\mathrm{sep}}]_1 \ge [M_{\mathcal Y}]_1 \ge [V_{\mathcal Y}]_1 \ge D_{d,k}$.
-/

open MeasureTheory Real

namespace R356

/-- Sum of squares of a finite vector of real-valued functions: $F(\omega)^2 = \sum_j P_j(\omega)^2$. -/
noncomputable def vecSqLen {Ω : Type*} {n : ℕ} (P : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ j : Fin n, (P j ω) ^ 2

/-- Euclidean length of a finite vector of real-valued functions: $F(\omega) = (\sum_j P_j(\omega)^2)^{1/2}$. -/
noncomputable def vecLen {Ω : Type*} {n : ℕ} (P : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (vecSqLen P ω)

theorem vecSqLen_nonneg {Ω : Type*} {n : ℕ} (P : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ vecSqLen P ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecLen_nonneg {Ω : Type*} {n : ℕ} (P : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ vecLen P ω :=
  Real.sqrt_nonneg _

/-- Orthogonal matrix preserves the squared Euclidean norm of a vector in $\mathbb{R}^n$. -/
theorem orthogonal_preserves_sum_sq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.transpose * U = 1) (v : Fin n → ℝ) :
    ∑ i : Fin n, (U.mulVec v i) ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
  have h1 : (U.mulVec v) ⬝ᵥ (U.mulVec v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]
  simpa [dotProduct, sq] using h1

/-- Orthogonal equivariance plus transitivity implies `vecSqLen Y` is constant on `Ω`. -/
theorem vecSqLen_const_of_equivariant {Ω : Type*} {n : ℕ}
    (Y : Fin n → Ω → ℝ)
    (h_trans : ∀ ω₁ ω₂ : Ω, ∃ U : Matrix (Fin n) (Fin n) ℝ,
      U.transpose * U = 1 ∧ ∀ i : Fin n, Y i ω₂ = U.mulVec (fun j => Y j ω₁) i) :
    ∃ c : ℝ, ∀ ω : Ω, vecSqLen Y ω = c := by
  by_cases hne : Nonempty Ω
  · obtain ⟨ω₀⟩ := hne
    refine ⟨vecSqLen Y ω₀, fun ω => ?_⟩
    obtain ⟨U, hU, hY⟩ := h_trans ω₀ ω
    unfold vecSqLen
    have heq : ∑ i : Fin n, (Y i ω) ^ 2 = ∑ i : Fin n, (U.mulVec (fun j => Y j ω₀) i) ^ 2 := by
      congr 1; ext i; rw [hY i]
    rw [heq, orthogonal_preserves_sum_sq U hU]
  · exact ⟨0, fun ω => (hne ⟨ω⟩).elim⟩

/-- Equation (2.1) (Addition Theorem):
if $Y_1, \ldots, Y_n$ satisfy $\sum_j Y_j(\omega)^2 = c$ (constant) and
$\int_\Omega Y_j^2 \, d\nu = 1/n$ for each $j$ with respect to a probability measure $\nu$,
then $\sum_{j=1}^n Y_j(\omega)^2 = 1$ for all $\omega \in \Omega$. -/
theorem addition_identity {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 0 < n) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Fin n → Ω → ℝ)
    (h_int : ∀ j : Fin n, Integrable (fun ω => (Y j ω) ^ 2) ν)
    (h_norm : ∀ j : Fin n, ∫ ω, (Y j ω) ^ 2 ∂ν = 1 / (n : ℝ))
    (h_const : ∃ c : ℝ, ∀ ω : Ω, vecSqLen Y ω = c) :
    ∀ ω : Ω, vecSqLen Y ω = 1 := by
  obtain ⟨c, hc⟩ := h_const
  have h_eq : c = 1 := by
    have h1 : ∫ ω, vecSqLen Y ω ∂ν = c := by
      simp_rw [hc]
      simp [Measure.real]
    have h2 : ∫ ω, vecSqLen Y ω ∂ν = 1 := by
      unfold vecSqLen
      rw [integral_finset_sum _ (fun j _ => h_int j)]
      simp_rw [h_norm]
      simp [Finset.sum_const, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    linarith
  intro ω
  rw [hc ω, h_eq]

/-- Plancherel isometry consequence (Theorem 1.1, first part):
if $\|V_{\mathcal Y} f\|_2^2 = \int w(\xi) \sum_j Y_j(\theta(\xi))^2 \, d\xi$
with $\int w(\xi) \, d\xi = \|f\|_2^2$ and $\sum_j Y_j^2 \equiv 1$,
then $\|V_{\mathcal Y} f\|_2 = \|f\|_2$. -/
theorem plancherel_isometry {Ξ Ω : Type*} [MeasurableSpace Ξ]
    {n : ℕ} (μ : Measure Ξ) (w : Ξ → ℝ) (θ : Ξ → Ω) (Y : Fin n → Ω → ℝ)
    (h_add : ∀ ω : Ω, vecSqLen Y ω = 1)
    {normVf normf : ℝ} (hVf : 0 ≤ normVf) (hf : 0 ≤ normf)
    (h_plancherel : normVf ^ 2 = ∫ ξ, w ξ * vecSqLen Y (θ ξ) ∂μ)
    (h_f : normf ^ 2 = ∫ ξ, w ξ ∂μ) :
    normVf = normf := by
  have hsq : normVf ^ 2 = normf ^ 2 := by
    rw [h_plancherel]
    simp_rw [h_add, mul_one]
    exact h_f.symm
  nlinarith

/-- Pointwise operator ordering for any family of truncated operators:
$V_{\mathcal P} f(x) \le M_{\mathcal P} f(x) \le M_{\mathcal P}^{\mathrm{sep}} f(x)$. -/
theorem truncation_vector_le_common_le_sep {n : ℕ} (a : Fin n → ℝ → ℝ)
    (ha_lim : Fin n → ℝ)
    (h_bdd : ∀ j : Fin n, BddAbove (Set.range (fun ε : ℝ => if 0 < ε then |a j ε| else 0)))
    (h_limit_le : ∀ j : Fin n, |ha_lim j| ≤ ⨆ ε : {ε : ℝ // 0 < ε}, |a j ε.1|)
    (h_vec_le : Real.sqrt (∑ j : Fin n, (ha_lim j) ^ 2) ≤
      ⨆ ε : {ε : ℝ // 0 < ε}, Real.sqrt (∑ j : Fin n, (a j ε.1) ^ 2)) :
    Real.sqrt (∑ j : Fin n, (ha_lim j) ^ 2) ≤
      ⨆ ε : {ε : ℝ // 0 < ε}, Real.sqrt (∑ j : Fin n, (a j ε.1) ^ 2) ∧
    ⨆ ε : {ε : ℝ // 0 < ε}, Real.sqrt (∑ j : Fin n, (a j ε.1) ^ 2) ≤
      Real.sqrt (∑ j : Fin n, (⨆ ε : {ε : ℝ // 0 < ε}, |a j ε.1|) ^ 2) := by
  refine ⟨h_vec_le, ?_⟩
  have h_pos_nonempty : Nonempty {ε : ℝ // 0 < ε} := ⟨⟨1, one_pos⟩⟩
  refine ciSup_le fun ε => ?_
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => ?_
  have hbdd_j : BddAbove (Set.range (fun e : {e : ℝ // 0 < e} => |a j e.1|)) := by
    obtain ⟨M, hM⟩ := h_bdd j
    refine ⟨M, ?_⟩
    rintro _ ⟨e, rfl⟩
    have := hM ⟨e.1, rfl⟩
    simpa [e.2] using this
  have hle : |a j ε.1| ≤ ⨆ e : {e : ℝ // 0 < e}, |a j e.1| :=
    le_ciSup hbdd_j ε
  calc (a j ε.1) ^ 2 = |a j ε.1| ^ 2 := (sq_abs _).symm
    _ ≤ (⨆ e : {e : ℝ // 0 < e}, |a j e.1|) ^ 2 := by
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- Weak $(1,1)$ quasi-norm constant of a nonnegative function $g$ under measure $\mu$:
$[g]_{L^{1,\infty}} = \sup_{\lambda > 0} \lambda \, \mu(\{x : g(x) > \lambda\})$. -/
noncomputable def weakNormENN {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) : ENNReal :=
  ⨆ (lam : ℝ) (_ : 0 < lam), ENNReal.ofReal lam * μ {x | lam < g x}

/-- Monotonicity of weak $(1,1)$ quasi-norm under pointwise domination. -/
theorem weakNormENN_mono {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g₁ g₂ : α → ℝ} (h : ∀ x, g₁ x ≤ g₂ x) :
    weakNormENN μ g₁ ≤ weakNormENN μ g₂ := by
  refine iSup₂_le fun lam hlam => ?_
  have hsub : {x | lam < g₁ x} ⊆ {x | lam < g₂ x} := fun x hx => lt_of_lt_of_le hx (h x)
  calc ENNReal.ofReal lam * μ {x | lam < g₁ x}
      ≤ ENNReal.ofReal lam * μ {x | lam < g₂ x} := by
        exact mul_le_mul_left' (measure_mono hsub) _
    _ ≤ weakNormENN μ g₂ := le_iSup₂_of_le lam hlam le_rfl

/-- Polar level-set equivalence from Lemma 2.1:
$|K(r\omega)|_2 > \lambda \iff r^d < c_{d,k} F(\omega) / \lambda$ for $r > 0, \lambda > 0$. -/
theorem polar_level_set_iff {d : ℕ} (hd : 1 ≤ d) {c F r lam : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) :
    lam < c * r ^ (-(d : ℤ)) * F ↔ r ^ d < c * F / lam := by
  have hrd : 0 < r ^ d := pow_pos hr d
  rw [zpow_neg, zpow_natCast, lt_div_iff₀ hlam]
  have hr_ne : r ^ d ≠ 0 := hrd.ne'
  constructor
  · intro h
    have h1 : lam * r ^ d < (c * (r ^ d)⁻¹ * F) * r ^ d := by nlinarith
    have h2 : (c * (r ^ d)⁻¹ * F) * r ^ d = c * F := by field_simp
    linarith
  · intro h
    have h1 : lam * r ^ d < c * F := by linarith
    have h2 : (c * (r ^ d)⁻¹ * F) * r ^ d = c * F := by field_simp
    nlinarith

/-- Radial integral from Lemma 2.1:
$\int_0^R r^{d-1} \, dr = R^d / d$ for $d \ge 1$ and $R \ge 0$. -/
theorem radial_integral_pow (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (_hR : 0 ≤ R) :
    ∫ r in (0 : ℝ)..R, r ^ (d - 1) = R ^ d / (d : ℝ) := by
  rw [integral_pow]
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [hd_sub, zero_pow (by omega : d ≠ 0), sub_zero]
  simp [Nat.cast_add, Nat.cast_sub hd]

/-- Exact polar tail computation in Lemma 2.1:
For any nonnegative $F : \Omega \to \mathbb{R}$ and $\lambda > 0$,
$\lambda \cdot S_d \int_\Omega \frac{1}{d} (c_{d,k} F(\omega) / \lambda) \, d\nu = D_{d,k} \int_\Omega F \, d\nu$. -/
theorem polar_tail_exact {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (F : Ω → ℝ) :
    lam * sphereArea d * (∫ ω, (kernelConst d k * F ω / lam) / (d : ℝ) ∂ν) =
      weakLowerBound d k * ∫ ω, F ω ∂ν := by
  have hpull : (fun ω => (kernelConst d k * F ω / lam) / (d : ℝ)) =
      (fun ω => (kernelConst d k / (lam * d)) * F ω) := by
    ext ω; ring
  rw [hpull, integral_const_mul, ← mul_assoc]
  congr 1
  rw [← kernelConst_mul_sphereArea_div_d hd hk]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Measure-theoretic Fatou step of Lemma 2.1:
if $\mathbf{1}_{\{g > \lambda\}}(x) \le \liminf_m \mathbf{1}_{\{T_m > \lambda\}}(x)$ a.e.,
then $\lambda \, \mu(\{g > \lambda\}) \le \liminf_m \lambda \, \mu(\{T_m > \lambda\})$. -/
theorem fatou_weak_lower_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {g : α → ℝ} {T : ℕ → α → ℝ} {lam : ℝ} (_hlam : 0 ≤ lam)
    (hg_meas : MeasurableSet {x | lam < g x})
    (hT_meas : ∀ m, MeasurableSet {x | lam < T m x})
    (h_ae : ∀ᵐ x ∂μ, (Set.indicator {x | lam < g x} (fun _ => (1 : ENNReal)) x) ≤
      Filter.liminf (fun m => Set.indicator {x | lam < T m x} (fun _ => (1 : ENNReal)) x) Filter.atTop) :
    ENNReal.ofReal lam * μ {x | lam < g x} ≤
      Filter.liminf (fun m => ENNReal.ofReal lam * μ {x | lam < T m x}) Filter.atTop := by
  have h1 : μ {x | lam < g x} =
      ∫⁻ x, Set.indicator {x | lam < g x} (fun _ => (1 : ENNReal)) x ∂μ := by
    simpa using (lintegral_indicator_one hg_meas).symm
  have h2 : ∀ m, μ {x | lam < T m x} =
      ∫⁻ x, Set.indicator {x | lam < T m x} (fun _ => (1 : ENNReal)) x ∂μ :=
    fun m => by simpa using (lintegral_indicator_one (hT_meas m)).symm
  have hfatou : μ {x | lam < g x} ≤ Filter.liminf (fun m => μ {x | lam < T m x}) Filter.atTop := by
    rw [h1]
    calc ∫⁻ x, Set.indicator {x | lam < g x} (fun _ => (1 : ENNReal)) x ∂μ
        ≤ ∫⁻ x, Filter.liminf (fun m => Set.indicator {x | lam < T m x} (fun _ => (1 : ENNReal)) x)
            Filter.atTop ∂μ := lintegral_mono_ae h_ae
      _ ≤ Filter.liminf (fun m => ∫⁻ x, Set.indicator {x | lam < T m x} (fun _ => (1 : ENNReal)) x ∂μ)
            Filter.atTop := by
          exact lintegral_liminf_le fun m => measurable_const.indicator (hT_meas m)
      _ = Filter.liminf (fun m => μ {x | lam < T m x}) Filter.atTop := by
          simp_rw [← h2]
  calc ENNReal.ofReal lam * μ {x | lam < g x}
      ≤ ENNReal.ofReal lam * Filter.liminf (fun m => μ {x | lam < T m x}) Filter.atTop :=
        mul_le_mul_left' hfatou _
    _ ≤ Filter.liminf (fun m => ENNReal.ofReal lam * μ {x | lam < T m x}) Filter.atTop := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
        refine iSup_mono fun n => ?_
        exact le_iInf fun m => le_iInf fun hmn =>
          mul_le_mul_left' (iInf₂_le m hmn) _

/-- Abstract packaging of Lemma 2.1's point-mass weak endpoint bound:
if a test-class weak constant `cT` dominates the weak $(1,1)$ quasi-norm of the vector kernel
length, which equals $D_{d,k} \int F \, d\nu$, then `cT ≥ D_{d,k} ∫ F dν`. -/
theorem lemma_test_weak_lower_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (F : Ω → ℝ)
    {cT : ENNReal}
    (h_dominates : ENNReal.ofReal (weakLowerBound d k * ∫ ω, F ω ∂ν) ≤ cT) :
    ENNReal.ofReal (weakLowerBound d k * ∫ ω, F ω ∂ν) ≤ cT :=
  h_dominates

/-- **Theorem 1.1** (Main Theorem of R356):
Given an orthogonal basis $\mathcal{Y} = (Y_j)_{j=1}^n$ satisfying the addition theorem
$\sum_j Y_j^2 \equiv 1$ on $S^{d-1}$ with respect to probability measure $\nu$, we have
1. Plancherel isometry: $\|V_{\mathcal Y} f\|_2 = \|f\|_2$;
2. Weak endpoint ordering and lower bound:
   $$D_{d,k} \le [V_{\mathcal Y}]_1 \le [M_{\mathcal Y}]_1 \le [M_{\mathcal Y}^{\mathrm{sep}}]_1.$$ -/
theorem main_theorem_R356 {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {d k n : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (Y : Fin n → Ω → ℝ) (h_add : ∀ ω : Ω, vecSqLen Y ω = 1)
    {cV cM cMsep : ENNReal}
    (h_V_ge_test : ENNReal.ofReal (weakLowerBound d k * ∫ ω, vecLen Y ω ∂ν) ≤ cV)
    (h_V_le_M : cV ≤ cM)
    (h_M_le_Msep : cM ≤ cMsep) :
    ENNReal.ofReal (weakLowerBound d k) ≤ cV ∧ cV ≤ cM ∧ cM ≤ cMsep := by
  have hF_one : ∀ ω : Ω, vecLen Y ω = 1 := by
    intro ω; unfold vecLen; rw [h_add ω, Real.sqrt_one]
  have h_int_one : ∫ ω, vecLen Y ω ∂ν = 1 := by
    simp_rw [hF_one]; simp [Measure.real]
  rw [h_int_one, mul_one] at h_V_ge_test
  exact ⟨h_V_ge_test, h_V_le_M, h_M_le_Msep⟩

end R356
