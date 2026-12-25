import R368.TailBasis
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# R368 Section 3: Finite approximations and an invertible analysis map

Given a tail-adapted orthonormal basis `B` for a complete sequence `f : ℕ → H` and `0 < δ < 1`,
we construct finite tail approximations `g_k = ∑_{n ∈ F_k} c_{kn} f_n` with
`‖g_k - b_k‖ ≤ δ · 2^{-(s(k)+1)}`, establish the column count and `ℓ²` perturbation bound
`∑_k ‖g_k - b_k‖² ≤ 2δ²/3`, construct the bounded analysis operator `U : H →L[𝕜] ℓ²(I)`,
and invert `U` via the Neumann series with `‖U⁻¹‖ ≤ (1 - δ)⁻¹`.
-/

namespace R368

open scoped InnerProductSpace BigOperators ENNReal

section TailApprox

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Finite tail approximation data for a tail-adapted basis `B` with accuracy `δ`. -/
structure TailApprox {f : ℕ → H} (B : TailAdaptedBasis (𝕜 := 𝕜) f) (δ : ℝ) where
  /-- Finite row support `F_k ⊆ {s(k), s(k)+1, ...}`. -/
  F : B.I → Finset ℕ
  /-- Coefficients `c_{kn}` supported on `F_k`. -/
  c : B.I → ℕ → 𝕜
  /-- Row restriction: every index in `F_k` is at least `s(k)`. -/
  row_le : ∀ (k : B.I) (n : ℕ), n ∈ F k → B.label k ≤ n
  /-- Coefficients vanish outside `F_k`. -/
  c_zero_of_not_mem : ∀ (k : B.I) (n : ℕ), n ∉ F k → c k n = 0
  /-- Approximation error bound `‖g_k - b_k‖ ≤ δ · 2^{-(s(k)+1)}`. -/
  err_bound : ∀ k : B.I,
    ‖(∑ n ∈ F k, c k n • f n) - B.basis k‖ ≤ δ * (1 / 2 : ℝ) ^ (B.label k + 1)

/-- The approximating vector `g_k = ∑_{n ∈ F_k} c_{kn} f_n`. -/
def TailApprox.g {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (k : B.I) : H :=
  ∑ n ∈ A.F k, A.c k n • f n

/-- The finite column set `{k ∈ I : n ∈ F_k}` (subset of `{k : s(k) ≤ n}`). -/
noncomputable def TailApprox.col {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (n : ℕ) : Finset B.I := by
  classical
  exact (B.labelLe n).filter (fun k => n ∈ A.F k)

lemma TailApprox.mem_col {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (n : ℕ) (k : B.I) :
    k ∈ A.col n ↔ n ∈ A.F k := by
  classical
  simp only [TailApprox.col, Finset.mem_filter, B.mem_labelLe]
  exact ⟨fun h => h.2, fun h => ⟨A.row_le k n h, h⟩⟩

lemma TailApprox.card_col_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (n : ℕ) :
    (A.col n).card ≤ 2 * (n + 1) := by
  classical
  calc (A.col n).card
      ≤ (B.labelLe n).card := Finset.card_filter_le _ _
    _ ≤ 2 * (n + 1) := B.card_labelLe_le n

lemma TailApprox.c_zero_of_not_mem_col {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) {k : B.I} {n : ℕ} (hk : k ∉ A.col n) :
    A.c k n = 0 :=
  A.c_zero_of_not_mem k n (by rwa [← A.mem_col n k])

/-- Existence of finite tail approximations for any `δ > 0`. -/
theorem exists_tailApprox {f : ℕ → H} (B : TailAdaptedBasis (𝕜 := 𝕜) f) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (TailApprox B δ) := by
  classical
  have hex : ∀ k : B.I, ∃ (Fk : Finset ℕ) (ck : ℕ → 𝕜),
      (∀ n ∈ Fk, B.label k ≤ n) ∧
      (∀ n ∉ Fk, ck n = 0) ∧
      ‖(∑ n ∈ Fk, ck n • f n) - B.basis k‖ ≤ δ * (1 / 2 : ℝ) ^ (B.label k + 1) := by
    intro k
    have hmem' : B.basis k ∈ closure (Submodule.span 𝕜 (Set.range (fun j : {j : ℕ // B.label k ≤ j} => f j.1)) : Set H) := by
      have hset : Set.range (fun j : {j : ℕ // B.label k ≤ j} => f j.1) = f '' Set.Ici (B.label k) := by
        ext x; simp
      simpa [tailSubspace, Submodule.topologicalClosure_coe, hset] using B.mem_tail k
    have hε : 0 < δ * (1 / 2 : ℝ) ^ (B.label k + 1) := by positivity
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hmem' _ hε
    change y ∈ Submodule.span 𝕜 (Set.range (fun j : {j : ℕ // B.label k ≤ j} => f j.1)) at hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    rcases hy with ⟨c, rfl⟩
    let Fk : Finset ℕ := c.support.image Subtype.val
    let ck : ℕ → 𝕜 := fun n => if h : B.label k ≤ n then c ⟨n, h⟩ else 0
    refine ⟨Fk, ck, ?_, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩
      exact j.2
    · intro n hn
      by_cases h : B.label k ≤ n
      · simp only [ck, dif_pos h]
        have : (⟨n, h⟩ : {j : ℕ // B.label k ≤ j}) ∉ c.support := by
          intro hmem_s
          exact hn (Finset.mem_image.mpr ⟨⟨n, h⟩, hmem_s, rfl⟩)
        exact Finsupp.notMem_support_iff.mp this
      · simp [ck, dif_neg h]
    · have hsum : (∑ n ∈ Fk, ck n • f n) = Finsupp.sum c fun j a => a • f j.1 := by
        simp only [Fk, Finsupp.sum]
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [ck, dif_pos j.2]
      rw [hsum, ← dist_eq_norm, dist_comm]
      exact le_of_lt hdist
  refine ⟨⟨fun k => (hex k).choose,
           fun k => (hex k).choose_spec.choose,
           fun k => (hex k).choose_spec.choose_spec.1,
           fun k => (hex k).choose_spec.choose_spec.2.1,
           fun k => (hex k).choose_spec.choose_spec.2.2⟩⟩

/-- Finite-sum bound for the squared approximation errors. -/
lemma TailApprox.sum_err_sq_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) (s : Finset B.I) :
    ∑ k ∈ s, ‖A.g k - B.basis k‖ ^ 2 ≤ 2 * δ ^ 2 / 3 := by
  classical
  let M : ℕ := s.sup B.label
  have hsub : s ⊆ B.labelLe M := by
    intro k hk
    exact (B.mem_labelLe M k).mpr (Finset.le_sup hk)
  have h1 : ∑ k ∈ s, ‖A.g k - B.basis k‖ ^ 2 ≤
      ∑ k ∈ B.labelLe M, ‖A.g k - B.basis k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)) : Set ℕ) B.labelFiber := by
    intro m₁ _ m₂ _ hne
    exact Finset.disjoint_left.mpr fun k hk1 hk2 =>
      hne (((B.mem_labelFiber m₁ k).mp hk1).symm.trans ((B.mem_labelFiber m₂ k).mp hk2))
  have h2 : ∑ k ∈ B.labelLe M, ‖A.g k - B.basis k‖ ^ 2 ≤
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ B.labelFiber m, ‖A.g k - B.basis k‖ ^ 2 := by
    exact le_of_eq (Finset.sum_biUnion hdisj)
  have h3 : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ B.labelFiber m, ‖A.g k - B.basis k‖ ^ 2 ≤
      ∑ m ∈ Finset.range (M + 1), 2 * δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) := by
    refine Finset.sum_le_sum fun m _ => ?_
    have hterm : ∀ k ∈ B.labelFiber m,
        ‖A.g k - B.basis k‖ ^ 2 ≤ δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) := by
      intro k hk
      have hlbl : B.label k = m := (B.mem_labelFiber m k).mp hk
      have he : ‖A.g k - B.basis k‖ ≤ δ * (1 / 2 : ℝ) ^ (m + 1) := by
        simpa [TailApprox.g, hlbl] using A.err_bound k
      have hsq : ‖A.g k - B.basis k‖ ^ 2 ≤ (δ * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) he 2
      have hpow : (δ * (1 / 2 : ℝ) ^ (m + 1)) ^ 2 = δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) := by
        rw [mul_pow, ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
      linarith
    calc ∑ k ∈ B.labelFiber m, ‖A.g k - B.basis k‖ ^ 2
        ≤ ∑ _k ∈ B.labelFiber m, δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) := Finset.sum_le_sum hterm
      _ = (B.labelFiber m).card * (δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1)) := by simp
      _ ≤ 2 * (δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1)) := by
          gcongr; exact_mod_cast B.card_labelFiber_le m
      _ = 2 * δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) := by ring
  have h4 : ∑ m ∈ Finset.range (M + 1), 2 * δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) ≤
      2 * δ ^ 2 / 3 := by
    have hgeom : ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m ≤ 4 / 3 := by
      have hsum : HasSum (fun m : ℕ => (1 / 4 : ℝ) ^ m) (1 - 1 / 4)⁻¹ :=
        hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
      calc ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m
          ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ m :=
            hsum.summable.sum_le_tsum _ (fun _ _ => by positivity)
        _ = (1 - 1 / 4)⁻¹ := hsum.tsum_eq
        _ = 4 / 3 := by norm_num
    have hshift : ∑ m ∈ Finset.range (M + 1), 2 * δ ^ 2 * (1 / 4 : ℝ) ^ (m + 1) =
        (2 * δ ^ 2 * (1 / 4)) * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ]; ring
    rw [hshift]
    calc (2 * δ ^ 2 * (1 / 4)) * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m
        ≤ (2 * δ ^ 2 * (1 / 4)) * (4 / 3) := by gcongr
      _ = 2 * δ ^ 2 / 3 := by ring
  linarith

lemma TailApprox.summable_err_sq {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    Summable (fun k : B.I => ‖A.g k - B.basis k‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (A.sum_err_sq_le hδ)

lemma TailApprox.tsum_err_sq_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    ∑' k : B.I, ‖A.g k - B.basis k‖ ^ 2 ≤ 2 * δ ^ 2 / 3 :=
  (A.summable_err_sq hδ).tsum_le_of_sum_le (A.sum_err_sq_le hδ)

/-- Helper: `ℓ²` membership and norm bound for the perturbation operator `D x = (⟪g_k - b_k, x⟫)_k`. -/
lemma TailApprox.memlp_diff {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) (x : H) :
    Memℓp (fun k : B.I => ⟪A.g k - B.basis k, x⟫_𝕜) 2 := by
  refine memℓp_gen ?_
  have hle : ∀ k : B.I, ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ (2 : ℝ) ≤
      ‖A.g k - B.basis k‖ ^ 2 * ‖x‖ ^ 2 := by
    intro k
    have hcs : ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ≤ ‖A.g k - B.basis k‖ * ‖x‖ :=
      norm_inner_le_norm _ _
    have hsq : ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ 2 ≤ (‖A.g k - B.basis k‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcs 2
    simpa [mul_pow, Real.rpow_two] using hsq
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hle
    ((A.summable_err_sq hδ).mul_right (‖x‖ ^ 2))

/-- The perturbation operator `D = U - J : H →L[𝕜] ℓ²(I)`. -/
noncomputable def TailApprox.diffOp {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) : H →L[𝕜] lp (fun _ : B.I => 𝕜) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩
      map_add' := fun x y => by ext k; exact inner_add_right _ x y
      map_smul' := fun c x => by ext k; exact inner_smul_right _ x c }
    δ
    (fun x => by
      have hsq : ‖(⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩ :
          lp (fun _ : B.I => 𝕜) 2)‖ ^ 2 ≤ (δ * ‖x‖) ^ 2 := by
        have hsum_eq : ‖(⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩ :
            lp (fun _ : B.I => 𝕜) 2)‖ ^ 2 =
            ∑' k : B.I, ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
            (⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩ : lp (fun _ : B.I => 𝕜) 2)
          simpa [Real.rpow_two] using this
        rw [hsum_eq]
        have hle : ∀ k : B.I, ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ 2 ≤
            ‖A.g k - B.basis k‖ ^ 2 * ‖x‖ ^ 2 := by
          intro k
          have hcs := @norm_inner_le_norm 𝕜 H _ _ _ (A.g k - B.basis k) x
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcs 2
        have hsum_le : ∑' k : B.I, ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ 2 ≤
            (∑' k : B.I, ‖A.g k - B.basis k‖ ^ 2) * ‖x‖ ^ 2 := by
          rw [← tsum_mul_right]
          exact Summable.tsum_le_tsum hle
            (by simpa [Real.rpow_two] using (A.memlp_diff hδ x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal))
            ((A.summable_err_sq hδ).mul_right _)
        have htsum : ∑' k : B.I, ‖A.g k - B.basis k‖ ^ 2 ≤ δ ^ 2 := by
          have h := A.tsum_err_sq_le hδ
          nlinarith [sq_nonneg δ]
        calc ∑' k : B.I, ‖⟪A.g k - B.basis k, x⟫_𝕜‖ ^ 2
            ≤ (∑' k : B.I, ‖A.g k - B.basis k‖ ^ 2) * ‖x‖ ^ 2 := hsum_le
          _ ≤ δ ^ 2 * ‖x‖ ^ 2 := by gcongr
          _ = (δ * ‖x‖) ^ 2 := by rw [mul_pow]
      change ‖(⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩ :
          lp (fun _ : B.I => 𝕜) 2)‖ ≤ δ * ‖x‖
      nlinarith [norm_nonneg (⟨fun k => ⟪A.g k - B.basis k, x⟫_𝕜, A.memlp_diff hδ x⟩ :
          lp (fun _ : B.I => 𝕜) 2), mul_nonneg hδ (norm_nonneg x)])

lemma TailApprox.norm_diffOp_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    ‖A.diffOp hδ‖ ≤ δ :=
  LinearMap.mkContinuous_norm_le _ hδ _

/-- The unitary map `J = B.basis.repr : H →L[𝕜] ℓ²(I)` as a continuous linear map. -/
noncomputable def TailApprox.basisReprCLM {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (_A : TailApprox B δ) : H →L[𝕜] lp (fun _ : B.I => 𝕜) 2 :=
  B.basis.repr.toLinearIsometry.toContinuousLinearMap

/-- The inverse unitary map `J⁻¹ = B.basis.repr.symm : ℓ²(I) →L[𝕜] H` as a continuous linear map. -/
noncomputable def TailApprox.basisReprSymmCLM {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (_A : TailApprox B δ) : lp (fun _ : B.I => 𝕜) 2 →L[𝕜] H :=
  B.basis.repr.symm.toLinearIsometry.toContinuousLinearMap

/-- The analysis operator `U : H →L[𝕜] ℓ²(I)`, `(U x)_k = ⟪g_k, x⟫_𝕜`
(matching `⟨x, g_k⟩` in R368 where inner products are linear in the first argument). -/
noncomputable def TailApprox.analysisOp {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) : H →L[𝕜] lp (fun _ : B.I => 𝕜) 2 :=
  A.basisReprCLM + A.diffOp hδ

lemma TailApprox.analysisOp_apply {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) (x : H) (k : B.I) :
    (A.analysisOp hδ x) k = ⟪A.g k, x⟫_𝕜 := by
  change (B.basis.repr x) k + ⟪A.g k - B.basis k, x⟫_𝕜 = ⟪A.g k, x⟫_𝕜
  rw [HilbertBasis.repr_apply_apply, inner_sub_left]
  ring

/-- The perturbation `E = id - U J⁻¹` on `ℓ²(I)`. -/
noncomputable def TailApprox.errOp {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    lp (fun _ : B.I => 𝕜) 2 →L[𝕜] lp (fun _ : B.I => 𝕜) 2 :=
  ContinuousLinearMap.id 𝕜 _ - (A.analysisOp hδ).comp A.basisReprSymmCLM

lemma TailApprox.errOp_eq {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    A.errOp hδ = -((A.diffOp hδ).comp A.basisReprSymmCLM) := by
  ext y k
  simp [TailApprox.errOp, TailApprox.analysisOp, TailApprox.basisReprCLM, TailApprox.basisReprSymmCLM]

lemma TailApprox.norm_errOp_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    ‖A.errOp hδ‖ ≤ δ := by
  rw [A.errOp_eq hδ, norm_neg]
  calc ‖(A.diffOp hδ).comp A.basisReprSymmCLM‖
      ≤ ‖A.diffOp hδ‖ * ‖A.basisReprSymmCLM‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ δ * 1 := by
        gcongr
        · exact A.norm_diffOp_le hδ
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            simpa [TailApprox.basisReprSymmCLM] using le_of_eq (B.basis.repr.symm.norm_map y)
    _ = δ := mul_one δ

/-- The Neumann series inverse `Q = ∑_{j≥0} E^j` of `U J⁻¹ = id - E` on `ℓ²(I)`. -/
noncomputable def TailApprox.neumannInv {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ : 0 ≤ δ) :
    lp (fun _ : B.I => 𝕜) 2 →L[𝕜] lp (fun _ : B.I => 𝕜) 2 :=
  ∑' j : ℕ, (A.errOp hδ) ^ j

lemma TailApprox.norm_errOp_pow_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (j : ℕ) :
    ‖(A.errOp hδ0) ^ j‖ ≤ δ ^ j := by
  induction j with
  | zero =>
    change ‖ContinuousLinearMap.id 𝕜 (lp (fun _ : B.I => 𝕜) 2)‖ ≤ 1
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    calc ‖(A.errOp hδ0) ^ j * A.errOp hδ0‖
        ≤ ‖(A.errOp hδ0) ^ j‖ * ‖A.errOp hδ0‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ ^ j * δ := by gcongr; exact A.norm_errOp_le hδ0

lemma TailApprox.summable_errOp_pow {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    Summable (fun j : ℕ => (A.errOp hδ0) ^ j) :=
  Summable.of_norm_bounded (g := fun j : ℕ => δ ^ j)
    (summable_geometric_of_lt_one hδ0 hδ1) (A.norm_errOp_pow_le hδ0)

lemma TailApprox.norm_neumannInv_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ‖A.neumannInv hδ0‖ ≤ (1 - δ)⁻¹ := by
  have hgeom : HasSum (fun j : ℕ => δ ^ j) (1 - δ)⁻¹ :=
    hasSum_geometric_of_lt_one hδ0 hδ1
  calc ‖A.neumannInv hδ0‖
      ≤ ∑' j : ℕ, ‖(A.errOp hδ0) ^ j‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (A.norm_errOp_pow_le hδ0) hgeom.summable)
    _ ≤ ∑' j : ℕ, δ ^ j :=
        Summable.tsum_le_tsum (A.norm_errOp_pow_le hδ0)
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (A.norm_errOp_pow_le hδ0) hgeom.summable)
          hgeom.summable
    _ = (1 - δ)⁻¹ := hgeom.tsum_eq

lemma TailApprox.neumannInv_mul_one_sub {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    A.neumannInv hδ0 * (1 - A.errOp hδ0) = 1 := by
  have hs := (A.summable_errOp_pow hδ0 hδ1).hasSum
  have h1 : Filter.Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m, (A.errOp hδ0) ^ j) * (1 - A.errOp hδ0))
      Filter.atTop (nhds (A.neumannInv hδ0 * (1 - A.errOp hδ0))) :=
    hs.tendsto_sum_nat.mul_const (1 - A.errOp hδ0)
  have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, (A.errOp hδ0) ^ j) * (1 - A.errOp hδ0) =
      1 - (A.errOp hδ0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have hpow0 : Filter.Tendsto (fun m : ℕ => (A.errOp hδ0) ^ m) Filter.atTop (nhds 0) :=
    (A.summable_errOp_pow hδ0 hδ1).tendsto_atTop_zero
  have h2 : Filter.Tendsto (fun m : ℕ => 1 - (A.errOp hδ0) ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow0
  simp_rw [htel] at h1
  exact tendsto_nhds_unique h1 h2

lemma TailApprox.one_sub_mul_neumannInv {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (1 - A.errOp hδ0) * A.neumannInv hδ0 = 1 := by
  have hs := (A.summable_errOp_pow hδ0 hδ1).hasSum
  have h1 : Filter.Tendsto (fun m : ℕ => (1 - A.errOp hδ0) * (∑ j ∈ Finset.range m, (A.errOp hδ0) ^ j))
      Filter.atTop (nhds ((1 - A.errOp hδ0) * A.neumannInv hδ0)) :=
    hs.tendsto_sum_nat.const_mul (1 - A.errOp hδ0)
  have htel : ∀ m : ℕ, (1 - A.errOp hδ0) * (∑ j ∈ Finset.range m, (A.errOp hδ0) ^ j) =
      1 - (A.errOp hδ0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hpow0 : Filter.Tendsto (fun m : ℕ => (A.errOp hδ0) ^ m) Filter.atTop (nhds 0) :=
    (A.summable_errOp_pow hδ0 hδ1).tendsto_atTop_zero
  have h2 : Filter.Tendsto (fun m : ℕ => 1 - (A.errOp hδ0) ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow0
  simp_rw [htel] at h1
  exact tendsto_nhds_unique h1 h2

/-- The bounded two-sided inverse `U⁻¹ = J⁻¹ Q : ℓ²(I) →L[𝕜] H`. -/
noncomputable def TailApprox.analysisInv {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) : lp (fun _ : B.I => 𝕜) 2 →L[𝕜] H :=
  A.basisReprSymmCLM.comp (A.neumannInv hδ0)

lemma TailApprox.norm_analysisInv_le {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ‖A.analysisInv hδ0‖ ≤ (1 - δ)⁻¹ := by
  calc ‖A.analysisInv hδ0‖
      ≤ ‖A.basisReprSymmCLM‖ * ‖A.neumannInv hδ0‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 - δ)⁻¹ := by
        gcongr
        · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
            simpa [TailApprox.basisReprSymmCLM] using le_of_eq (B.basis.repr.symm.norm_map y)
        · exact A.norm_neumannInv_le hδ0 hδ1
    _ = (1 - δ)⁻¹ := one_mul _

lemma TailApprox.analysisInv_analysisOp {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (x : H) :
    A.analysisInv hδ0 (A.analysisOp hδ0 x) = x := by
  have h1 : (1 - A.errOp hδ0) = (A.analysisOp hδ0).comp A.basisReprSymmCLM := by
    simp [TailApprox.errOp, ContinuousLinearMap.one_def]
  have hmul : A.neumannInv hδ0 ((1 - A.errOp hδ0) (B.basis.repr x)) = B.basis.repr x := by
    have := congrArg (fun T => T (B.basis.repr x)) (A.neumannInv_mul_one_sub hδ0 hδ1)
    simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_def] using this
  rw [h1] at hmul
  have hsymm : A.basisReprSymmCLM (B.basis.repr x) = x := B.basis.repr.symm_apply_apply x
  simp only [ContinuousLinearMap.comp_apply, hsymm] at hmul
  change A.basisReprSymmCLM (A.neumannInv hδ0 (A.analysisOp hδ0 x)) = x
  rw [hmul, hsymm]

lemma TailApprox.analysisOp_analysisInv {f : ℕ → H} {B : TailAdaptedBasis (𝕜 := 𝕜) f} {δ : ℝ}
    (A : TailApprox B δ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (y : lp (fun _ : B.I => 𝕜) 2) :
    A.analysisOp hδ0 (A.analysisInv hδ0 y) = y := by
  have h1 : (1 - A.errOp hδ0) = (A.analysisOp hδ0).comp A.basisReprSymmCLM := by
    simp [TailApprox.errOp, ContinuousLinearMap.one_def]
  have hmul : (1 - A.errOp hδ0) (A.neumannInv hδ0 y) = y := by
    have := congrArg (fun T => T y) (A.one_sub_mul_neumannInv hδ0 hδ1)
    simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_def] using this
  rw [h1] at hmul
  simpa [TailApprox.analysisInv, ContinuousLinearMap.comp_apply] using hmul

end TailApprox

end R368
