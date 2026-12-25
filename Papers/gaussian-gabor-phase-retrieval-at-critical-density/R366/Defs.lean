import Mathlib

/-!
# R366: Gaussian Gabor Phase Retrieval at Critical Density — Core Definitions

Core definitions for Peng, Tang, and Zheng, *Gaussian Gabor Phase Retrieval at Critical Density*:
* Unimodular phases and phase equivalence
* Uniqueness set `uniquenessSet` up to global phase
* Phase-orbit distance `phaseDist`
* Dominance predicates `DominantAt` and `DominanceCone`
* Lattice `Z2` and sign factor `(-1)^(n+m)`
* Gaussian window parameter space `{γ : ℂ | 0 < γ.re}` and metaplectic generators
-/

namespace R366

open scoped BigOperators Topology

/-- Unimodular complex phase: `‖ω‖ = 1`. -/
def IsPhase (ω : ℂ) : Prop := ‖ω‖ = 1

/-- The unit circle as a subtype of `ℂ`. -/
abbrev Circle := {ω : ℂ // ‖ω‖ = 1}

instance : Nonempty Circle := ⟨⟨1, by simp⟩⟩

instance : CompactSpace Circle := by
  have h : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have heq : {ω : ℂ | ‖ω‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext ω; simp [Metric.mem_sphere, dist_zero_right]
  rw [← heq] at h
  exact isCompact_iff_compactSpace.mp h

/-- Two elements of a complex vector space agree up to a global unimodular phase. -/
def PhaseEquiv {E : Type*} [AddCommGroup E] [Module ℂ E] (f h : E) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ h = ω • f

namespace PhaseEquiv

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

lemma refl (f : E) : PhaseEquiv f f :=
  ⟨1, by simp, by simp⟩

lemma symm {f h : E} (hfh : PhaseEquiv f h) : PhaseEquiv h f := by
  rcases hfh with ⟨ω, hω, rfl⟩
  refine ⟨ω⁻¹, ?_, ?_⟩
  · simp [hω]
  · have hne : ω ≠ 0 := by intro h0; simp [h0] at hω
    simp [smul_smul, inv_mul_cancel₀ hne]

lemma trans {f g h : E} (hfg : PhaseEquiv f g) (hgh : PhaseEquiv g h) : PhaseEquiv f h := by
  rcases hfg with ⟨ω₁, hω₁, rfl⟩
  rcases hgh with ⟨ω₂, hω₂, rfl⟩
  exact ⟨ω₂ * ω₁, by simp [hω₁, hω₂], by simp [smul_smul]⟩

lemma equivalence : Equivalence (@PhaseEquiv E _ _) :=
  ⟨refl, symm, trans⟩

lemma norm_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {f h : E} (hfh : PhaseEquiv f h) : ‖h‖ = ‖f‖ := by
  rcases hfh with ⟨ω, hω, rfl⟩
  simp [norm_smul, hω]

lemma eq_zero_iff {f h : E} (hfh : PhaseEquiv f h) : h = 0 ↔ f = 0 := by
  rcases hfh with ⟨ω, hω, rfl⟩
  have hne : ω ≠ 0 := by intro h0; simp [h0] at hω
  simp [smul_eq_zero, hne]

end PhaseEquiv

/-- The uniqueness set of a measurement map `T : H → J → ℂ`:
    signals determined up to global phase by the magnitudes `j ↦ ‖T f j‖`. -/
def uniquenessSet {H J : Type*} [AddCommGroup H] [Module ℂ H] (T : H → J → ℂ) : Set H :=
  {f | ∀ h : H, (∀ j : J, ‖T h j‖ = ‖T f j‖) → PhaseEquiv f h}

/-- Zero always belongs to the uniqueness set of any linear map with trivial kernel. -/
lemma zero_mem_uniquenessSet {H J : Type*} [AddCommGroup H] [Module ℂ H]
    (T : H →ₗ[ℂ] J → ℂ) (hinj : Function.Injective T) :
    (0 : H) ∈ uniquenessSet (fun f j => T f j) := by
  intro h hh
  have hTh : T h = 0 := by
    ext j
    have := hh j
    simpa using this
  have h0 : h = 0 := hinj (by simpa using hTh)
  exact ⟨1, by simp, by simp [h0]⟩

/-- The magnitude-dominance equality (equation (1.1) in R366):
    `|c j₀| = ∑_{j ≠ j₀} |c j|`, including absolute summability. -/
def DominantAt {J : Type*} (c : J → ℂ) (j₀ : J) : Prop :=
  Summable (fun j : {j : J // j ≠ j₀} => ‖c j‖) ∧
    ‖c j₀‖ = ∑' j : {j : J // j ≠ j₀}, ‖c j‖

/-- The magnitude-dominance inequality defining the cone `C_{j₀}` in Section 6:
    `∑_{j ≠ j₀} |c j| ≤ |c j₀|`, including absolute summability. -/
def DominanceCone {J : Type*} (c : J → ℂ) (j₀ : J) : Prop :=
  Summable (fun j : {j : J // j ≠ j₀} => ‖c j‖) ∧
    ∑' j : {j : J // j ≠ j₀}, ‖c j‖ ≤ ‖c j₀‖

/-- Dominance equality implies membership in the dominance cone. -/
lemma DominantAt.toCone {J : Type*} {c : J → ℂ} {j₀ : J} (h : DominantAt c j₀) :
    DominanceCone c j₀ :=
  ⟨h.1, h.2.symm.le⟩

/-- Dominance of a sequence implies full absolute summability. -/
lemma DominanceCone.summable_norm {J : Type*} {c : J → ℂ} {j₀ : J} (h : DominanceCone c j₀) :
    Summable (fun j : J => ‖c j‖) := by
  classical
  have h1 : Summable (fun j : ({j₀} : Set J) => ‖c j‖) :=
    Set.Finite.summable (Set.finite_singleton j₀) (fun j : J => ‖c j‖)
  have h2 : Summable (fun j : (({j₀} : Set J)ᶜ : Set J) => ‖c j‖) := by
    let heq : (({j₀} : Set J)ᶜ : Set J) ≃ {j : J // j ≠ j₀} :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact heq.summable_iff.mpr h.1
  exact (summable_subtype_and_compl (f := fun j : J => ‖c j‖) (s := {j₀})).mp ⟨h1, h2⟩

/-- Dominance implies full summability of the complex sequence itself. -/
lemma DominanceCone.summable {J : Type*} {c : J → ℂ} {j₀ : J} (h : DominanceCone c j₀) :
    Summable c :=
  h.summable_norm.of_norm

/-- Helper: splitting `tsum` over a single index `j₀` and its complement. -/
lemma tsum_eq_add_tsum_ne {J α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] [T2Space α] {f : J → α} {j₀ : J} (hf : Summable f) :
    ∑' j : J, f j = f j₀ + ∑' j : {j : J // j ≠ j₀}, f j := by
  classical
  rw [hf.tsum_eq_add_tsum_ite j₀]
  congr 1
  have hsub : ∑' j : {j : J // j ≠ j₀}, f j = ∑' n : J, ({j₀}ᶜ : Set J).indicator f n := by
    let heq : {j : J // j ∈ ({j₀}ᶜ : Set J)} ≃ {j : J // j ≠ j₀} :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := heq.tsum_eq (fun j => f j)
    rw [← h1]
    exact tsum_subtype ({j₀}ᶜ : Set J) f
  rw [hsub]
  congr 1; ext n
  by_cases hn : n = j₀ <;> simp [Set.indicator, hn]

/-- The integer lattice `ℤ²`. -/
abbrev Z2 := ℤ × ℤ

/-- The critical-density sign factor `(-1)^(n + m)` arising from translating by `(1/2, 1/2)`. -/
noncomputable def signFactor (k : Z2) : ℂ := (-1 : ℂ) ^ (k.1 + k.2)

@[simp] lemma norm_signFactor (k : Z2) : ‖signFactor k‖ = 1 := by
  unfold signFactor
  rw [norm_zpow]
  simp

lemma signFactor_ne_zero (k : Z2) : signFactor k ≠ 0 := by
  intro h
  have := norm_signFactor k
  simp [h] at this

/-- Multiplying a sequence by `signFactor` preserves all magnitudes. -/
lemma norm_signFactor_mul (k : Z2) (z : ℂ) : ‖signFactor k * z‖ = ‖z‖ := by
  simp [norm_mul, norm_signFactor]

/-- Squared Euclidean norm on `ℤ²`. -/
def z2NormSq (k : Z2) : ℝ := (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2

lemma z2NormSq_nonneg (k : Z2) : 0 ≤ z2NormSq k := by
  unfold z2NormSq; positivity

lemma z2NormSq_zero_iff (k : Z2) : z2NormSq k = 0 ↔ k = (0, 0) := by
  unfold z2NormSq
  constructor
  · intro h
    have h1 : (k.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have h2 : (k.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
    have hk1 : k.1 = 0 := by exact_mod_cast (sq_eq_zero_iff.mp h1)
    have hk2 : k.2 = 0 := by exact_mod_cast (sq_eq_zero_iff.mp h2)
    exact Prod.ext hk1 hk2
  · rintro rfl; simp

/-- Gaussian window `g_γ(t) = C * exp(-π γ t²)` from Section 3. -/
noncomputable def gaussianWindow (C γ : ℂ) (t : ℝ) : ℂ :=
  C * Complex.exp (-Real.pi * γ * (t : ℂ) ^ 2)

/-- Metaplectic generator 1 (chirp): adds an imaginary number `i b` to `γ`, preserving `Re γ > 0`. -/
lemma metaplectic_chirp_re_pos {γ : ℂ} (hγ : 0 < γ.re) (b : ℝ) :
    0 < (γ + Complex.I * b).re := by
  simpa using hγ

/-- Metaplectic generator 2 (dilation): multiplies `γ` by `a²` (`a ≠ 0`), preserving `Re γ > 0`. -/
lemma metaplectic_dilation_re_pos {γ : ℂ} (hγ : 0 < γ.re) {a : ℝ} (ha : a ≠ 0) :
    0 < ((a ^ 2 : ℝ) * γ).re := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  rw [Complex.mul_re]
  have h1 : ((a ^ 2 : ℝ) : ℂ).re = a ^ 2 := by norm_cast
  have h2 : ((a ^ 2 : ℝ) : ℂ).im = 0 := by norm_cast
  rw [h1, h2]
  linarith [mul_pos ha2 hγ]

/-- Metaplectic generator 3 (Fourier transform): replaces `γ` by `γ⁻¹`, preserving `Re γ > 0`. -/
lemma metaplectic_fourier_re_pos {γ : ℂ} (hγ : 0 < γ.re) :
    0 < γ⁻¹.re := by
  rw [Complex.inv_re]
  exact div_pos hγ (Complex.normSq_pos.mpr (fun h0 => by simp [h0] at hγ))

end R366
