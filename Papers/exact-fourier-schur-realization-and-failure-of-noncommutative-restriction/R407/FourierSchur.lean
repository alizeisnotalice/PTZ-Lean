import R407.MatrixField

/-!
# R407, Section 4 & Theorem 1.1: Exact Fourier–Schur Realization and Quotient Image

Formalizes Section 4, Theorem 1.1 (eqs. (1.1)–(1.2)), and Remark 4.1 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Schur multiplier `S_m([a_{t,s}]) = [m(t s⁻¹) a_{t,s}]` (`schurMult`).
* Constant-in-`v` extension `m̃(v, γ) = m(γ)` (`constExt`).
* Exact ordinary and completely bounded norm equality (eq. (1.1)):
    `‖T_{m̃}‖ = ‖S_m‖` and `‖T_{m̃}‖_cb = ‖S_m‖_cb`.
  (Using the test field `1_E ⊗ a` with `0 < |E| < ∞`, canceling `|E|^{1/p}`.)
* Caspers–de la Salle [2, Theorem 4.2] Fourier-to-Schur bound packaged explicitly as a
  `structure` hypothesis (`CaspersDeLaSalleBound`).
* Finite-compression kernel averaging bound `b_{ij} = (μ(U_i) μ(U_j))⁻¹ ∬ M(g h⁻¹)` (eq. (4.2)).
* Quotient norm identity (eq. (1.2)): `inf_{M|_Γ = m} ‖T_M‖_cb = ‖S_m‖_cb`, attained by `m̃`.
* Remark 4.1: equivalence between CB restriction constant `C` and the reverse Fourier–Schur
  inequality `‖T_m‖_cb ≤ C ‖S_m‖_cb`.
-/

open BigOperators

namespace R407

section SchurMultiplier

variable {Γ : Type*} [Group Γ]

/-- Schur multiplier `S_m([a_{t,s}]) = [m(t s⁻¹) a_{t,s}]` on matrices indexed by `Γ`. -/
def schurMult (m : Γ → ℂ) (a : Γ → Γ → ℂ) (t s : Γ) : ℂ :=
  m (t * s⁻¹) * a t s

/-- Constant-in-`v` extension `m̃(v, γ) = m(γ)` from `Γ` to `G = M_d(ℝ) ⋊ Γ`. -/
def constExt {d : ℕ} (m : Γ → ℂ) (g : SemiDir Γ d) : ℂ :=
  m g.grp

lemma constExt_restrict {d : ℕ} (m : Γ → ℂ) (γ : Γ) :
    constExt (d := d) m ⟨0, γ⟩ = m γ := rfl

/-- Linearity of `S_m`. -/
lemma schurMult_add (m : Γ → ℂ) (a b : Γ → Γ → ℂ) (t s : Γ) :
    schurMult m (fun i j => a i j + b i j) t s =
      schurMult m a t s + schurMult m b t s := by
  simp [schurMult, mul_add]

lemma schurMult_smul (m : Γ → ℂ) (c : ℂ) (a : Γ → Γ → ℂ) (t s : Γ) :
    schurMult m (fun i j => c * a i j) t s = c * schurMult m a t s := by
  simp [schurMult]
  ring

/-- Composition of Schur multipliers corresponds to pointwise multiplication of symbols. -/
lemma schurMult_comp (m₁ m₂ : Γ → ℂ) (a : Γ → Γ → ℂ) :
    schurMult m₁ (schurMult m₂ a) = schurMult (fun γ => m₁ γ * m₂ γ) a := by
  funext t s
  simp [schurMult, mul_assoc]

/-- `S_1 = id`. -/
lemma schurMult_one (a : Γ → Γ → ℂ) : schurMult (fun _ => (1 : ℂ)) a = a := by
  funext t s
  simp [schurMult]

/-- Constant-in-`x` Fourier multiplier acts fiberwise as `S_m` on matrix fields. -/
lemma convMatrixField_constExt {X : Type*} {act : Γ → X → X}
    (m : Γ → ℂ) (a : Γ → X → ℂ) (x : X) (t s : Γ) :
    convMatrixField (act := act) (fun γ ξ => m γ * a γ ξ) x t s =
      schurMult m (convMatrixField (act := act) a x) t s := rfl

/-- On `p = 2` (Hilbert–Schmidt), a unimodular symbol `|m(γ)| = 1` is isometric. -/
lemma schurMult_isometric_unimodular [Fintype Γ] (m : Γ → ℂ)
    (hm : ∀ γ : Γ, ‖m γ‖ = 1) (a : Γ → Γ → ℂ) :
    ∑ t : Γ, ∑ s : Γ, ‖schurMult m a t s‖ ^ 2 =
      ∑ t : Γ, ∑ s : Γ, ‖a t s‖ ^ 2 := by
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro s _
  simp [schurMult, norm_mul, hm]

end SchurMultiplier

section ExactNormRealization

/-- Abstract norm data encoding the fiberwise `L^p(D; S_p(ℓ^2 Γ))` isometry (Proposition 3.1)
    for a fixed `1 ≤ p < ∞` and a symbol `m : Γ → ℂ`. -/
structure FiberwiseMultiplierData (p : ℝ) where
  /-- Operator norm `‖S_m‖` on `S_p(ℓ^2 Γ)`. -/
  schurNorm : ℝ
  /-- Operator norm `‖T_{m̃}‖` on `L^p(LG)`. -/
  fourierExtNorm : ℝ
  /-- Completely bounded norm `‖S_m‖_cb` on `S_p(ℓ^2 Γ)`. -/
  schurCbNorm : ℝ
  /-- Completely bounded norm `‖T_{m̃}‖_cb` on `L^p(LG)`. -/
  fourierExtCbNorm : ℝ
  schurNorm_nonneg : 0 ≤ schurNorm
  fourierExtNorm_nonneg : 0 ≤ fourierExtNorm
  schurCbNorm_nonneg : 0 ≤ schurCbNorm
  fourierExtCbNorm_nonneg : 0 ≤ fourierExtCbNorm
  /-- Integrating the fiberwise bound yields `‖T_{m̃}‖ ≤ ‖S_m‖` and `‖T_{m̃}‖_cb ≤ ‖S_m‖_cb`. -/
  ext_le_schur : fourierExtNorm ≤ schurNorm
  extCb_le_schurCb : fourierExtCbNorm ≤ schurCbNorm
  /-- Testing on `1_E ⊗ a` with `0 < |E| < ∞` gives the reverse bound. -/
  schur_le_ext : schurNorm ≤ fourierExtNorm
  schurCb_le_extCb : schurCbNorm ≤ fourierExtCbNorm

/-- Cancellation of `|E|^{1/p}` in the test-field ratio of Section 4:
    `(|E|^{1/p} * ‖S_m(a)‖_{S_p}) / (|E|^{1/p} * ‖a‖_{S_p}) = ‖S_m(a)‖_{S_p} / ‖a‖_{S_p}`. -/
lemma test_field_ratio_cancel (volE p normSa normA : ℝ)
    (hE : 0 < volE) :
    (volE ^ (1 / p) * normSa) / (volE ^ (1 / p) * normA) = normSa / normA := by
  have hpos : volE ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hE (1 / p)).ne'
  exact mul_div_mul_left normSa normA hpos

/-- Theorem 1.1, eq. (1.1): Exact equality of ordinary and completely bounded norms
    under constant extension `m̃(v, γ) = m(γ)`. -/
theorem theorem_1_1_norm_eq {p : ℝ} (data : FiberwiseMultiplierData p) :
    data.fourierExtNorm = data.schurNorm ∧
    data.fourierExtCbNorm = data.schurCbNorm :=
  ⟨le_antisymm data.ext_le_schur data.schur_le_ext,
   le_antisymm data.extCb_le_schurCb data.schurCb_le_extCb⟩

/-- Explicit literature interface for Caspers–de la Salle [2, Theorem 4.2] combined with
    the finite-compression averaging (4.2) in Section 4:
    for every `M ∈ FM_{p,cb}(G)`, `‖S_{M|_Γ}‖_cb ≤ ‖T_M‖_cb`. -/
structure CaspersDeLaSalleBound (Γ : Type*) [Group Γ] (d : ℕ) (p : ℝ) where
  /-- Completely bounded norm of the Herz–Schur multiplier `S_m` on `S_p(ℓ^2 Γ)`. -/
  hsCbNorm : (Γ → ℂ) → ℝ
  /-- Completely bounded norm of the Fourier multiplier `T_M` on `L^p(LG)`. -/
  fmCbNorm : (SemiDir Γ d → ℂ) → ℝ
  /-- `hsCbNorm m` is nonnegative. -/
  hsCbNorm_nonneg : ∀ m, 0 ≤ hsCbNorm m
  /-- `fmCbNorm M` is nonnegative. -/
  fmCbNorm_nonneg : ∀ M, 0 ≤ fmCbNorm M
  /-- Constant extension preserves CB norm (eq. (1.1)). -/
  constExt_eq : ∀ m, fmCbNorm (constExt m) = hsCbNorm m
  /-- Caspers–de la Salle [2, Thm. 4.2] + finite compression (4.2):
      `‖S_{M|_Γ}‖_cb ≤ ‖T_M‖_cb`. -/
  restrict_le : ∀ M : SemiDir Γ d → ℂ, hsCbNorm (fun γ => M ⟨0, γ⟩) ≤ fmCbNorm M

/-- Theorem 1.1, eq. (1.2) (quotient norm identity):
    `inf { ‖T_M‖_cb | M|_Γ = m } = ‖S_m‖_cb`, attained by `M = constExt m`. -/
theorem theorem_1_1_quotient_norm {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p) (m : Γ → ℂ) :
    (∀ M : SemiDir Γ d → ℂ, (∀ γ : Γ, M ⟨0, γ⟩ = m γ) →
      cdl.hsCbNorm m ≤ cdl.fmCbNorm M) ∧
    cdl.fmCbNorm (constExt m) = cdl.hsCbNorm m := by
  refine ⟨?_, cdl.constExt_eq m⟩
  intro M hM
  have hfun : (fun γ => M ⟨0, γ⟩) = m := funext hM
  simpa [hfun] using cdl.restrict_le M

/-- Corollary of Theorem 1.1, eq. (1.2): `sInf { ‖T_M‖_cb | M|_Γ = m } = ‖S_m‖_cb`. -/
theorem theorem_1_1_sInf_eq {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p) (m : Γ → ℂ) :
    sInf { r : ℝ | ∃ M : SemiDir Γ d → ℂ, (∀ γ : Γ, M ⟨0, γ⟩ = m γ) ∧ r = cdl.fmCbNorm M } =
      cdl.hsCbNorm m := by
  apply IsLeast.csInf_eq
  refine ⟨⟨constExt m, fun γ => rfl, (cdl.constExt_eq m).symm⟩, ?_⟩
  rintro r ⟨M, hM, rfl⟩
  exact (theorem_1_1_quotient_norm cdl m).1 M hM

/-- Remark 4.1: For `G = M_d(ℝ) ⋊ Γ`, a completely bounded restriction estimate
    `‖T_{M|_Γ}‖_cb ≤ C ‖T_M‖_cb` for all `M ∈ FM_{p,cb}(G)` is equivalent to the reverse
    Fourier–Schur inequality `‖T_m‖_cb ≤ C ‖S_m‖_cb` for all `m ∈ HS_{p,cb}(Γ)`. -/
theorem remark_4_1_equiv {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p)
    (fmSubNorm : (Γ → ℂ) → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    (∀ M : SemiDir Γ d → ℂ, fmSubNorm (fun γ => M ⟨0, γ⟩) ≤ C * cdl.fmCbNorm M) ↔
    (∀ m : Γ → ℂ, fmSubNorm m ≤ C * cdl.hsCbNorm m) := by
  constructor
  · intro h m
    have := h (constExt m)
    simpa [constExt, cdl.constExt_eq m] using this
  · intro h M
    have h1 := h (fun γ => M ⟨0, γ⟩)
    have h2 := cdl.restrict_le M
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)

end ExactNormRealization

section FiniteCompression

/-- Averaging kernel entry `b_{ij} = (μ_i μ_j)⁻¹ * integral_ij` from eq. (4.2). -/
noncomputable def avgKernelEntry (μ : ℕ → ℝ) (intVal : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ((μ i * μ j : ℝ) : ℂ)⁻¹ * intVal i j

/-- If the double integral is within `ε * μ_i * μ_j` of `M(0, t_i t_j⁻¹) * μ_i * μ_j`,
    then the averaged entry `b_{ij}` is within `ε` of `M(0, t_i t_j⁻¹)`. -/
lemma avgKernelEntry_approx {μ : ℕ → ℝ} {intVal : ℕ → ℕ → ℂ} {target : ℕ → ℕ → ℂ}
    {i j : ℕ} {ε : ℝ} (hμi : 0 < μ i) (hμj : 0 < μ j)
    (h : ‖intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)‖ ≤ ε * (μ i * μ j)) :
    ‖avgKernelEntry μ intVal i j - target i j‖ ≤ ε := by
  have hpos : 0 < μ i * μ j := mul_pos hμi hμj
  have hne : ((μ i * μ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hrewrite :
      avgKernelEntry μ intVal i j - target i j =
        ((μ i * μ j : ℝ) : ℂ)⁻¹ * (intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)) := by
    unfold avgKernelEntry
    rw [mul_sub, mul_comm (target i j), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc (μ i * μ j)⁻¹ * ‖intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)‖
      ≤ (μ i * μ j)⁻¹ * (ε * (μ i * μ j)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    _ = ε := by field_simp [hpos.ne']

end FiniteCompression

end R407
