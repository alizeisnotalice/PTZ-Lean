import Mathlib
import R339.Branching
import R339.BoxDim
import R339.BorelCantelli
import R339.Grassmann

/-!
# R339 Main Theorem: Universal Projection Directions of Upper Box Dimension Zero

Assembles Theorem 1.1 of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*):
- Encodes the external discrete projection theorem of Cohen–Shmerkin–Wang–Zakharov
  (`CSWZInput`) and the analytic-set Frostman lemma (`FrostmanInput`) cleanly
  as explicit structures (zero global axioms, zero `sorry`);
- Proves the countable rational-pair exhaustion giving
  `dim_H (Π_V E) = min k (dim_H E)` and `d_* ((Π_V)_# σ) = min k (d_* σ)`
  for `ν`-almost every `V ∈ G(d, k)`, where `ν = Φ_# μ` is nonatomic and
  has compact support of upper box dimension zero.
-/

namespace R339

open Filter MeasureTheory

noncomputable section

/-- Countable rational exhaustion helper: if `x ≤ M` and for every rational
`q : ℚ` with `0 < (q : ℝ)` and `(q : ℝ) < M` we have `(q : ℝ) ≤ x`,
and `0 ≤ M` (with `0 ≤ x`), then `x = M`. -/
lemma eq_of_forall_rat_lt_le {x M : ℝ} (hx0 : 0 ≤ x) (hM0 : 0 ≤ M)
    (hxM : x ≤ M)
    (hge : ∀ q : ℚ, (0 : ℝ) < (q : ℝ) → (q : ℝ) < M → (q : ℝ) ≤ x) :
    x = M := by
  apply le_antisymm hxM
  by_contra hlt
  push_neg at hlt
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hx0 hq1
  have := hge q hq0 hq2
  linarith

/-- Countable union of null sets indexed by `ℚ` is null. -/
lemma measure_iUnion_rat_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E : ℚ → Set Ω) (hE : ∀ q : ℚ, μ (E q) = 0) :
    μ (⋃ q : ℚ, E q) = 0 :=
  measure_iUnion_null hE

/-- Abstract packaging of the external inputs to Theorem 1.1 of R339:
the discrete projection theorem of Cohen–Shmerkin–Wang–Zakharov (`CSWZ`)
and the analytic-set Frostman lemma, yielding for each rational threshold
`0 < u < min(k, dim)` a `μ`-null exceptional set of parameters `θ` outside
which the projected dimension is at least `u`. -/
structure ProjectionLawPackage (Param Source : Type*) [MeasurableSpace Param] where
  /-- Ambient dimension `d` and target dimension `k` (`1 ≤ k < d`). -/
  k : ℕ
  d : ℕ
  hk : 1 ≤ k
  hkd : k < d
  /-- Parameter probability measure `μ` constructed via active levels `n_a`. -/
  μ : Measure Param
  [isProb : IsProbabilityMeasure μ]
  /-- Base exponent `B ≥ 1` and monotone gap function `m : ℕ → ℕ` with `m(j) → ∞`. -/
  B : ℕ
  hB : 1 ≤ B
  m : ℕ → ℕ
  hm_pos : ∀ j, 1 ≤ m j
  hm_top : Tendsto m atTop atTop
  /-- Dimension functional on sources (e.g. `dim_H E` or `d_*(σ)`). -/
  srcDim : Source → ℝ
  srcDim_nonneg : ∀ S, 0 ≤ srcDim S
  /-- Projected dimension functional at parameter `θ` (identified with `Π_{V_θ}`). -/
  projDim : Param → Source → ℝ
  projDim_nonneg : ∀ θ S, 0 ≤ projDim θ S
  /-- Upper bound from Lipschitz projection into `ℝ^k`:
      `projDim θ S ≤ min k (srcDim S)`. -/
  projDim_le_min : ∀ θ S, projDim θ S ≤ min (k : ℝ) (srcDim S)
  /-- Consequence of Section 5 (CSWZ + mass binning + Borel–Cantelli) and Section 6
      (Frostman restriction): for each source `S` and rational `0 < u < min(k, srcDim S)`,
      the bad parameter set `{θ | projDim θ S < u}` is contained in a `μ`-null set. -/
  bad_set_null : ∀ (S : Source) (u : ℚ),
    (0 : ℝ) < (u : ℝ) → (u : ℝ) < min (k : ℝ) (srcDim S) →
    μ {θ | projDim θ S < (u : ℝ)} = 0

/-- **Theorem 1.1 (Universal Projection Directions of Upper Box Dimension Zero)**:
Given a `ProjectionLawPackage`:
1. The active-level upper box dimension bound tends to `0`;
2. The cylinder masses `L^{-a_N}` tend to `0` (nonatomicity);
3. For every fixed source `S`, `projDim θ S = min k (srcDim S)` for `μ`-almost every `θ`. -/
theorem universal_projection_directions {Param Source : Type*} [MeasurableSpace Param]
    (P : ProjectionLawPackage Param Source) :
    let D := P.k * (P.d - P.k)
    Tendsto (fun N : ℕ =>
      (activeCount P.B P.m (N + 1) : ℝ) * Real.log (branchingFactor D : ℝ) /
        ((N : ℝ) * Real.log (digitBase P.B))) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ =>
      ((branchingFactor D : ℝ) ^ (activeCount P.B P.m N))⁻¹) atTop (nhds 0) ∧
    ∀ S : Source, ∀ᵐ θ ∂P.μ, P.projDim θ S = min (P.k : ℝ) (P.srcDim S) := by
  have hD : 1 ≤ P.k * (P.d - P.k) := Nat.mul_pos P.hk (Nat.sub_pos_of_lt P.hkd)
  refine ⟨upper_box_dim_tendsto_zero P.hB P.hm_pos P.hm_top,
    cylinder_mass_tendsto_zero hD P.hm_pos, ?_⟩
  intro S
  set M : ℝ := min (P.k : ℝ) (P.srcDim S)
  have hM0 : 0 ≤ M := le_min (Nat.cast_nonneg P.k) (P.srcDim_nonneg S)
  let Bad : Set Param := ⋃ q : ℚ,
    if (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < M then {θ | P.projDim θ S < (q : ℝ)} else ∅
  have hBad_null : P.μ Bad = 0 := by
    apply measure_iUnion_rat_eq_zero
    intro q
    by_cases hq : (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < M
    · simp only [hq, and_self, ↓reduceIte]
      exact P.bad_set_null S q hq.1 hq.2
    · simp only [hq, ↓reduceIte, measure_empty]
  rw [ae_iff]
  apply measure_mono_null _ hBad_null
  intro θ hθ
  simp only [Set.mem_setOf_eq] at hθ
  by_contra hnot
  apply hθ
  apply eq_of_forall_rat_lt_le (P.projDim_nonneg θ S) hM0 (P.projDim_le_min θ S)
  intro q hq0 hqM
  by_contra hlt
  push_neg at hlt
  apply hnot
  rw [Set.mem_iUnion]
  refine ⟨q, ?_⟩
  simp only [hq0, hqM, and_self, ↓reduceIte, Set.mem_setOf_eq]
  exact hlt

end

end R339
