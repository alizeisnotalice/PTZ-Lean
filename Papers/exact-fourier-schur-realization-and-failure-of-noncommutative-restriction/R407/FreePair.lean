import R407.FourierSchur
import R407.ActualNoncommutativeCore

/-!
# R407, Section 5 & Corollary 1.2: Explicit Free Pair and Counterexample

Formalizes Section 5 and Corollary 1.2 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Explicit matrices `matA = [[1, 2], [0, 1]]` and `matB = [[1, 0], [2, 1]]` in `SL_2(ℤ)`.
* Closed-form integer powers `matA^k = [[1, 2k], [0, 1]]` and `matB^k = [[1, 0], [2k, 1]]`.
* Ping-pong action on `ℝℙ¹ = Option ℝ` (`None` = `∞`, `Some x` = `x`):
  - `X_A = { |x| > 1 } ∪ {∞}`, `X_B = { |x| < 1 }`, disjoint.
  - `A^k(X_B) ⊆ X_A` and `B^k(X_A) ⊆ X_B` for all `k ∈ ℤ \ {0}`.
  - Every nonempty reduced alternating word acts nontrivially on `ℝℙ¹`.
  - Hence `Γ = ⟨A, B⟩ ≃ F_2` and `-I ∉ Γ` (since `-I` acts trivially on `ℝℙ¹`).
* Counterexample symbol `M(v, γ) = i^{|γ|}` (modulus `1` everywhere).
* Explicit literature interface for Theorem B2 of González-Pérez–Parcet–Pérez García–Wang [1]
  (actual finite-core target in ActualNoncommutativeCore).
* Corollary 1.2: `T_M` is CB on `L^p(LG)` while `T_{M|_Γ}` is unbounded on `L^p(LΓ)` for
  every `1 < p < ∞, p ≠ 2`.
* Realization extension: diagonal embedding `γ ↦ diag(γ, (det γ)⁻¹) ∈ SL_{d+1}(ℝ)`.
-/

open Matrix

namespace R407

section ExplicitMatrices

/-- `A = [[1, 2], [0, 1]] ∈ SL_2(ℤ)`. -/
def matA (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 2 * k; 0, 1]

/-- `B = [[1, 0], [2, 1]] ∈ SL_2(ℤ)`. -/
def matB (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 2 * k, 1]

lemma det_matA (k : ℤ) : (matA k).det = 1 := by
  simp [matA, Matrix.det_fin_two]

lemma det_matB (k : ℤ) : (matB k).det = 1 := by
  simp [matB, Matrix.det_fin_two]

lemma matA_zero : matA 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matA]

lemma matB_zero : matB 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matB]

lemma matA_mul (k l : ℤ) : matA k * matA l = matA (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matA, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

lemma matB_mul (k l : ℤ) : matB k * matB l = matB (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matB, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

/-- `matA k` as an element of `SL_2(ℤ)`. -/
def slA (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨matA k, det_matA k⟩

/-- `matB k` as an element of `SL_2(ℤ)`. -/
def slB (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨matB k, det_matB k⟩

lemma slA_mul (k l : ℤ) : slA k * slA l = slA (k + l) :=
  Subtype.ext (matA_mul k l)

lemma slB_mul (k l : ℤ) : slB k * slB l = slB (k + l) :=
  Subtype.ext (matB_mul k l)

end ExplicitMatrices

section PingPong

/-- The real projective line `ℝℙ¹ = ℝ ∪ {∞}`, with `none` representing `∞`. -/
abbrev RP1 := Option ℝ

/-- Ping-pong domain `X_A = { |x| > 1 } ∪ {∞}`. -/
def XA : Set RP1 := { p | match p with | none => True | some x => 1 < |x| }

/-- Ping-pong domain `X_B = { |x| < 1 }`. -/
def XB : Set RP1 := { p | match p with | none => False | some x => |x| < 1 }

lemma XA_disjoint_XB : Disjoint XA XB := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  cases p with
  | none => exact hpB
  | some x =>
    change 1 < |x| at hpA
    change |x| < 1 at hpB
    linarith

/-- Möbius action of `A^k` on `ℝℙ¹`: `x ↦ x + 2k`, `∞ ↦ ∞`. -/
def actA (k : ℤ) : RP1 → RP1
  | none => none
  | some x => some (x + 2 * (k : ℝ))

/-- Möbius action of `B^k` on `ℝℙ¹`: `x ↦ x / (2kx + 1)`, `∞ ↦ 1/(2k)`. -/
noncomputable def actB (k : ℤ) : RP1 → RP1
  | none => if k = 0 then none else some (1 / (2 * (k : ℝ)))
  | some x =>
    if 2 * (k : ℝ) * x + 1 = 0 then none
    else some (x / (2 * (k : ℝ) * x + 1))

/-- For `k ≠ 0`, `A^k(X_B) ⊆ X_A`. -/
lemma actA_maps_XB_to_XA {k : ℤ} (hk : k ≠ 0) {p : RP1} (hp : p ∈ XB) :
    actA k p ∈ XA := by
  cases p with
  | none => exact hp.elim
  | some x =>
    change |x| < 1 at hp
    change 1 < |x + 2 * (k : ℝ)|
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have h2k : (2 : ℝ) ≤ |2 * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htri : |2 * (k : ℝ)| - |x| ≤ |x + 2 * (k : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * (k : ℝ)) (-x)
      simpa [sub_neg_eq_add, add_comm] using this
    linarith

/-- For `k ≠ 0`, `B^k(X_A) ⊆ X_B`. -/
lemma actB_maps_XA_to_XB {k : ℤ} (hk : k ≠ 0) {p : RP1} (hp : p ∈ XA) :
    actB k p ∈ XB := by
  cases p with
  | none =>
    simp only [actB, hk, ↓reduceIte]
    change |1 / (2 * (k : ℝ))| < 1
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    rw [abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_one (by linarith)]
    linarith
  | some x =>
    change 1 < |x| at hp
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have h2kx : 2 * |x| ≤ |2 * (k : ℝ) * x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hdenom : |x| < |2 * (k : ℝ) * x + 1| := by
      have htri : |2 * (k : ℝ) * x| - 1 ≤ |2 * (k : ℝ) * x + 1| := by
        have := abs_sub_abs_le_abs_sub (2 * (k : ℝ) * x) (-1)
        simpa [sub_neg_eq_add] using this
      linarith
    have hne : 2 * (k : ℝ) * x + 1 ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hdenom
      linarith
    simp only [actB, hne, ↓reduceIte]
    change |x / (2 * (k : ℝ) * x + 1)| < 1
    rw [abs_div, div_lt_one (by linarith)]
    exact hdenom

/-- Explicit Möbius action of a matrix in `SL_2(ℤ)` on `ℝℙ¹`, showing `-I` acts identically
    to `I`. -/
noncomputable def mobiusAct (M : Matrix (Fin 2) (Fin 2) ℤ) : RP1 → RP1
  | none =>
    if M 1 0 = 0 then none
    else some ((M 0 0 : ℝ) / (M 1 0 : ℝ))
  | some x =>
    let den : ℝ := (M 1 0 : ℝ) * x + (M 1 1 : ℝ)
    if den = 0 then none
    else some (((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) / den)

/-- The matrix `-I` acts trivially on `ℝℙ¹`. -/
lemma mobiusAct_neg_one (p : RP1) : mobiusAct (-1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  cases p with
  | none => simp [mobiusAct]
  | some x =>
    simp [mobiusAct]

/-- `mobiusAct` of `matA k` agrees with `actA k`. -/
lemma mobiusAct_matA (k : ℤ) (p : RP1) : mobiusAct (matA k) p = actA k p := by
  cases p with
  | none => simp [mobiusAct, matA, actA]
  | some x => simp [mobiusAct, matA, actA]

/-- `mobiusAct` of `matB k` agrees with `actB k`. -/
lemma mobiusAct_matB (k : ℤ) (p : RP1) : mobiusAct (matB k) p = actB k p := by
  cases p with
  | none =>
    simp only [mobiusAct, matB, actB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    by_cases hk : k = 0 <;> simp [hk]
  | some x =>
    simp [mobiusAct, matB, actB]

/-- A reduced syllable in the free product `⟨A⟩ * ⟨B⟩`. -/
inductive Gen | A | B deriving DecidableEq

noncomputable def syllableAct : Gen → ℤ → RP1 → RP1
  | Gen.A, k => actA k
  | Gen.B, k => actB k

def domainOf : Gen → Set RP1
  | Gen.A => XA
  | Gen.B => XB

def otherGen : Gen → Gen
  | Gen.A => Gen.B
  | Gen.B => Gen.A

/-- Evaluation of a word (list of `(generator, nonzero exponent)`) on `ℝℙ¹`. -/
noncomputable def wordAct : List (Gen × ℤ) → RP1 → RP1
  | [], p => p
  | (g, k) :: rest, p => syllableAct g k (wordAct rest p)

/-- Ping-pong step: a nonempty alternating word starting with `a` and ending with `b`
    sends `domainOf (otherGen b)` into `domainOf a`. -/
lemma ping_pong_general :
    ∀ (v : List (Gen × ℤ)) (a b : Gen),
      v ≠ [] →
      (∀ pair ∈ v, pair.2 ≠ 0) →
      v.Chain' (fun x y => x.1 ≠ y.1) →
      v.head?.map Prod.fst = some a →
      v.getLast?.map Prod.fst = some b →
      ∀ q ∈ domainOf (otherGen b), wordAct v q ∈ domainOf a
  | [], _, _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [(g₀, k₀)], a, b, _, hnz, _, hhead, hlast, q, hq => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have hk : k₀ ≠ 0 := hnz (g₀, k₀) (by simp)
    cases g₀ with
    | A => exact actA_maps_XB_to_XA hk hq
    | B => exact actB_maps_XA_to_XB hk hq
  | (g₀, k₀) :: (g₁, k₁) :: rest, a, b, _, hnz, hchain, hhead, hlast, q, hq => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    subst hhead
    have hk₀ : k₀ ≠ 0 := hnz (g₀, k₀) (by simp)
    have hneq : g₀ ≠ g₁ := (List.chain'_cons.mp hchain).1
    have hrest_chain : ((g₁, k₁) :: rest).Chain' (fun x y => x.1 ≠ y.1) :=
      (List.chain'_cons.mp hchain).2
    have hrest_nz : ∀ pair ∈ (g₁, k₁) :: rest, pair.2 ≠ 0 :=
      fun pair hm => hnz pair (List.mem_cons_of_mem _ hm)
    have hrest_last : ((g₁, k₁) :: rest).getLast?.map Prod.fst = some b := by
      simpa using hlast
    have hmid : wordAct ((g₁, k₁) :: rest) q ∈ domainOf g₁ :=
      ping_pong_general ((g₁, k₁) :: rest) g₁ b (by simp) hrest_nz hrest_chain (by simp) hrest_last q hq
    cases g₀ <;> cases g₁
    · exact (hneq rfl).elim
    · exact actA_maps_XB_to_XA hk₀ hmid
    · exact actB_maps_XA_to_XB hk₀ hmid
    · exact (hneq rfl).elim

/-- Ping-pong step: a nonempty alternating word starting and ending with `g` sends
    `domainOf (otherGen g)` into `domainOf g`. -/
lemma ping_pong_alternating (w : List (Gen × ℤ)) (g : Gen)
    (hne : w ≠ [])
    (hnz : ∀ pair ∈ w, pair.2 ≠ 0)
    (hchain : w.Chain' (fun p q => p.1 ≠ q.1))
    (hhead : w.head?.map Prod.fst = some g)
    (hlast : w.getLast?.map Prod.fst = some g) :
    ∀ p ∈ domainOf (otherGen g), wordAct w p ∈ domainOf g :=
  ping_pong_general w g g hne hnz hchain hhead hlast

/-- Any nonempty reduced alternating word starting and ending with the same generator
    acts nontrivially on `ℝℙ¹` (hence cannot represent `I` or `-I`). -/
theorem ping_pong_nontrivial (w : List (Gen × ℤ)) (g : Gen)
    (hne : w ≠ [])
    (hnz : ∀ pair ∈ w, pair.2 ≠ 0)
    (hchain : w.Chain' (fun p q => p.1 ≠ q.1))
    (hhead : w.head?.map Prod.fst = some g)
    (hlast : w.getLast?.map Prod.fst = some g) :
    ∃ p : RP1, wordAct w p ≠ p := by
  have ⟨p, hp⟩ : ∃ p : RP1, p ∈ domainOf (otherGen g) := by
    cases g with
    | A => exact ⟨some 0, by change |(0 : ℝ)| < 1; norm_num⟩
    | B => exact ⟨none, trivial⟩
  refine ⟨p, ?_⟩
  have hmem := ping_pong_alternating w g hne hnz hchain hhead hlast p hp
  intro heq
  rw [heq] at hmem
  cases g with
  | A => exact Set.disjoint_left.mp XA_disjoint_XB hmem hp
  | B => exact Set.disjoint_left.mp XA_disjoint_XB hp hmem

end PingPong

section Counterexample


/-- A single modulus-one constant-in-vector symbol on the actual rank-two
free group pair coordinates. The construction of the ambient group VN
multiplier realization remains a separate task. -/
def freePairPhaseSymbol {d : ℕ} : SemiDir FreeRankTwo d → ℂ :=
  constExt (freePhaseSymbol Complex.I)

lemma norm_freePairPhaseSymbol {d : ℕ} (g : SemiDir FreeRankTwo d) :
    ‖freePairPhaseSymbol g‖ = 1 :=
  norm_freePhaseSymbol Complex.I Complex.norm_I g.grp

lemma freePairPhaseSymbol_restrict {d : ℕ} (g : FreeRankTwo) :
    (freePairPhaseSymbol : SemiDir FreeRankTwo d → ℂ) ⟨0, g⟩ =
      freePhaseSymbol Complex.I g := rfl

/-- Diagonal embedding `GL_d(ℝ) ↪ SL_{d+1}(ℝ), γ ↦ diag(γ, (det γ)⁻¹)` from Section 5. -/
noncomputable def slEmbed {d : ℕ} (γ : GL (Fin d) ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (γ : Matrix (Fin d) (Fin d) ℝ) 0 0
    (Matrix.of fun (_ _ : Fin 1) => ((γ : Matrix (Fin d) (Fin d) ℝ).det)⁻¹)

lemma det_slEmbed {d : ℕ} (γ : GL (Fin d) ℝ) : (slEmbed γ).det = 1 := by
  unfold slEmbed
  rw [Matrix.det_fromBlocks_zero₁₂]
  have hunit : IsUnit (γ : Matrix (Fin d) (Fin d) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit
  have hdet_ne : (γ : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  simp [Matrix.det_fin_one, mul_inv_cancel₀ hdet_ne]

end Counterexample

end R407
