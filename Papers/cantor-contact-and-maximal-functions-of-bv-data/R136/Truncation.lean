import Mathlib

/-!
# R136: Section 2 — Truncation on a Contact Set

Proves:
* `trunc_lipschitz`: `|min a l - min b l| ≤ |a - b|`.
* `trunc_L1_dist_le`: `∫ y in D, |min (h₁ y) l - min (h₂ y) l| ≤ ∫ y in D, |h₁ y - h₂ y|`.
* `trunc_tendsto_L1`: `L^1(D)` convergence `h_j → h` implies `min(h_j, l) → min(h, l)` in `L^1(D)`.
* `BVTheory`: clean structure packaging standard Ambrosio–Fusco–Pallara (AFP) BV truncation,
  coarea, and lower semicontinuity hypotheses on an open ball `D`.
* `truncation_constancy`: if `h_j → h` in `L^1(D)`, `|Dh_j|(D \ G_j) → 0`, and
  `|D(min(h_j, l))|(G_j) = 0`, then `min(h, l)` is constant a.e. on `D`.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace R136

variable {d : ℕ}

/-- Pointwise `1`-Lipschitz property of lower truncation `x ↦ min x l`. -/
lemma trunc_lipschitz (a b l : ℝ) : |min a l - min b l| ≤ |a - b| := by
  by_cases ha : a ≤ l <;> by_cases hb : b ≤ l
  · rw [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right (le_of_not_ge hb)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right (le_of_not_ge ha), min_eq_left hb]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right (le_of_not_ge ha), min_eq_right (le_of_not_ge hb), sub_self, abs_zero]
    exact abs_nonneg _

/-- Truncation `y ↦ min (h y) l` is a `1`-Lipschitz contraction in `L^1(D)`. -/
theorem trunc_L1_dist_le {D : Set (EuclideanSpace ℝ (Fin d))} {l : ℝ}
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint₁ : IntegrableOn (fun y => |min (h₁ y) l - min (h₂ y) l|) D volume)
    (hint₂ : IntegrableOn (fun y => |h₁ y - h₂ y|) D volume) :
    ∫ y in D, |min (h₁ y) l - min (h₂ y) l| ∂volume ≤
      ∫ y in D, |h₁ y - h₂ y| ∂volume :=
  integral_mono hint₁ hint₂ (fun y => trunc_lipschitz (h₁ y) (h₂ y) l)

/-- `L^1(D)` convergence `h_j → h` implies `min(h_j, l) → min(h, l)` in `L^1(D)`. -/
theorem trunc_tendsto_L1 {D : Set (EuclideanSpace ℝ (Fin d))} {l : ℝ}
    {h_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint_trunc : ∀ j, IntegrableOn (fun y => |min (h_seq j y) l - min (h y) l|) D volume)
    (hint_orig : ∀ j, IntegrableOn (fun y => |h_seq j y - h y|) D volume)
    (htend : Tendsto (fun j => ∫ y in D, |h_seq j y - h y| ∂volume) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y in D, |min (h_seq j y) l - min (h y) l| ∂volume) atTop (𝓝 0) := by
  refine squeeze_zero ?_ ?_ htend
  · intro j
    exact integral_nonneg (fun y => abs_nonneg _)
  · intro j
    exact trunc_L1_dist_le (hint_trunc j) (hint_orig j)

/-- Standard Ambrosio–Fusco–Pallara (AFP) BV truncation, coarea, and lower semicontinuity
interface on a domain `D ⊆ ℝ^d`. No global axioms are introduced; all properties are explicit
fields of this structure. -/
structure BVTheory (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Total variation seminorm `|Df|(A)` on a set `A ⊆ D`. -/
  tv : (EuclideanSpace ℝ (Fin d) → ℝ) → Set (EuclideanSpace ℝ (Fin d)) → ℝ
  /-- Total variation is nonnegative. -/
  tv_nonneg : ∀ f A, 0 ≤ tv f A
  /-- Finite subadditivity on a partition `D = G ∪ (D \ G)`. -/
  tv_split_le : ∀ f G, G ⊆ D → tv f D ≤ tv f G + tv f (D \ G)
  /-- Truncation is `1`-Lipschitz so `|D(min(f, l))|(A) ≤ |Df|(A)`. -/
  tv_trunc_le : ∀ f l A, tv (fun y => min (f y) l) A ≤ tv f A
  /-- Lower semicontinuity of total variation under `L^1(D)` convergence. -/
  tv_lsc : ∀ (v_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ),
    Tendsto (fun j => ∫ y in D, |v_seq j y - v y| ∂volume) atTop (𝓝 0) →
    ∀ M : ℝ, (∀ᶠ j in atTop, tv (v_seq j) D ≤ M) → tv v D ≤ M
  /-- Constancy criterion: a function with `|Dv|(D) = 0` on the connected domain `D` is constant a.e. -/
  ae_const_of_tv_zero : ∀ v, tv v D = 0 → ∃ c : ℝ, v =ᵐ[volume.restrict D] fun _ => c

/-- **Section 2 Truncation-to-Constancy Lemma**:
If `h_j → h` in `L^1(D)`, `G_j ⊆ D`, `|Dh_j|(D \ G_j) → 0`, and by coarea
`|D(min(h_j, l))|(G_j) = 0` for all sufficiently large `j`, then `|D(min(h, l))|(D) = 0`
and consequently `min(h, l)` is constant a.e. on `D`. -/
theorem truncation_constancy {D : Set (EuclideanSpace ℝ (Fin d))}
    (bv : BVTheory d D) (l : ℝ)
    (h_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (G_seq : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (hG_sub : ∀ j, G_seq j ⊆ D)
    (hint_trunc : ∀ j, IntegrableOn (fun y => |min (h_seq j y) l - min (h y) l|) D volume)
    (hint_orig : ∀ j, IntegrableOn (fun y => |h_seq j y - h y| ) D volume)
    (hL1 : Tendsto (fun j => ∫ y in D, |h_seq j y - h y| ∂volume) atTop (𝓝 0))
    (hcoarea : ∀ᶠ j in atTop, bv.tv (fun y => min (h_seq j y) l) (G_seq j) = 0)
    (hcomp : Tendsto (fun j => bv.tv (h_seq j) (D \ G_seq j)) atTop (𝓝 0)) :
    bv.tv (fun y => min (h y) l) D = 0 ∧
      ∃ c : ℝ, (fun y => min (h y) l) =ᵐ[volume.restrict D] fun _ => c := by
  have htrunc_L1 :
      Tendsto (fun j => ∫ y in D, |min (h_seq j y) l - min (h y) l| ∂volume) atTop (𝓝 0) :=
    trunc_tendsto_L1 hint_trunc hint_orig hL1
  have htv_le_comp : ∀ᶠ j in atTop,
      bv.tv (fun y => min (h_seq j y) l) D ≤ bv.tv (h_seq j) (D \ G_seq j) := by
    filter_upwards [hcoarea] with j hj
    calc bv.tv (fun y => min (h_seq j y) l) D
        ≤ bv.tv (fun y => min (h_seq j y) l) (G_seq j) +
            bv.tv (fun y => min (h_seq j y) l) (D \ G_seq j) :=
          bv.tv_split_le _ (G_seq j) (hG_sub j)
      _ = bv.tv (fun y => min (h_seq j y) l) (D \ G_seq j) := by rw [hj, zero_add]
      _ ≤ bv.tv (h_seq j) (D \ G_seq j) := bv.tv_trunc_le (h_seq j) l (D \ G_seq j)
  have htv_le_eps : ∀ ε > 0, bv.tv (fun y => min (h y) l) D ≤ ε := by
    intro ε hε
    have hcomp_ev : ∀ᶠ j in atTop, bv.tv (h_seq j) (D \ G_seq j) ≤ ε :=
      hcomp.eventually (Iic_mem_nhds hε)
    refine bv.tv_lsc (fun j y => min (h_seq j y) l) (fun y => min (h y) l) htrunc_L1 ε ?_
    filter_upwards [htv_le_comp, hcomp_ev] with j hj1 hj2
    exact hj1.trans hj2
  have htv_zero : bv.tv (fun y => min (h y) l) D = 0 := by
    refine le_antisymm ?_ (bv.tv_nonneg _ _)
    exact le_of_forall_pos_le_add fun ε hε => by simpa using htv_le_eps ε hε
  exact ⟨htv_zero, bv.ae_const_of_tv_zero _ htv_zero⟩

end R136
