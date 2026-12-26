import R256.ActualDyadicMesh

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

noncomputable def blockZ (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) : ℝ :=
    (∑ j ∈ dyadBlock J i k, x j) / Real.sqrt ((2:ℝ)^k)
noncomputable def siblingZ (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) : ℝ :=
    (∑ j ∈ siblingBlock J i k, x j) / Real.sqrt ((2:ℝ)^k)

theorem tree_gaussian_identity (J : ℕ) (i : Fin (2^J)) (k : ℕ) (x : GSpace (2^J)) :
    siblingZ J i k x = Real.sqrt 2 * blockZ J i (k+1) x - blockZ J i k x := by
  have hsplit := Finset.sum_sdiff (f := x) (dyad_mono J i (Nat.le_succ k))
  change (∑ j ∈ siblingBlock J i k, x j) + (∑ j ∈ dyadBlock J i k, x j) =
    ∑ j ∈ dyadBlock J i (k+1), x j at hsplit
  unfold blockZ siblingZ
  have hpow : Real.sqrt ((2:ℝ)^(k+1)) = Real.sqrt ((2:ℝ)^k) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  rw [hpow]
  rw [← hsplit]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < (2:ℝ)^k by positivity))] <;> ring

theorem siblingZ_law (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k+1 ≤ J) :
    (gMeasure (2^J) 1).map (siblingZ J i k) = gaussianReal 0 1 := by
  have h := g_block_normalized_law (2^J) 1 (siblingBlock J i k) (by
    rw [sibling_card J i hk]
    simp)
  rw [sibling_card J i hk] at h
  simpa only [NNReal.coe_one,mul_one,Nat.cast_pow,Nat.cast_ofNat,siblingZ] using h

theorem gauss_tree_bad (J : ℕ) (i : Fin (2^J)) (u : ℝ) (hu : 0 ≤ u) :
    gMeasure (2^J) 1 {x | ∀ k ≤ J, |blockZ J i k x| ≤ u} ≤
      (gaussianReal 0 1 (Icc (-((1+Real.sqrt 2)*u)) ((1+Real.sqrt 2)*u))) ^ J := by
  let a : ℝ := (1+Real.sqrt 2)*u
  let E : ℕ → Set (GSpace (2^J)) := fun k => {x | |siblingZ J i k x| ≤ a}
  let S := Finset.range J
  let B : ℕ → Set (Fin (2^J)) := fun k => siblingBlock J i k
  have hsubset : {x | ∀ k ≤ J, |blockZ J i k x| ≤ u} ⊆ ⋂ k ∈ S, E k := by
    intro x hx
    apply mem_iInter₂.mpr
    intro k hk
    have hkn : k< J := Finset.mem_range.mp hk
    change |siblingZ J i k x| ≤ a
    rw [tree_gaussian_identity]
    calc |Real.sqrt 2 * blockZ J i (k+1) x - blockZ J i k x|
        ≤ |Real.sqrt 2 * blockZ J i (k+1) x| + |blockZ J i k x| := abs_sub _ _
      _ ≤ a := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h1 := hx (k+1) (Nat.succ_le_of_lt hkn)
        have h2 := hx k hkn.le
        unfold a
        nlinarith [Real.sqrt_nonneg (2:ℝ)]
  refine (measure_mono hsubset).trans ?_
  have hB : (↑S : Set ℕ).PairwiseDisjoint B := by
    intro k hk l hl hkl
    exact Finset.disjoint_coe.mpr (siblings_disjoint J i hkl)
  have hE (k : ℕ) (hk : k ∈ S) : MeasurableSet[gSigma (2^J) (B k)] (E k) := by
    have hm : Measurable[gSigma (2^J) (B k)] (siblingZ J i k) :=
      (gBlockSum_measurable (2^J) (siblingBlock J i k)).div_const _
    letI : MeasurableSpace (GSpace (2^J)) := gSigma (2^J) (B k)
    exact measurableSet_le hm.abs measurable_const
  rw [g_blocks_event_product _ _ B E S hB hE]
  have hval (k : ℕ) (hk : k ∈ S) :
      gMeasure (2^J) 1 (E k) = gaussianReal 0 1 (Icc (-a) a) := by
    have heq : E k = siblingZ J i k ⁻¹' Icc (-a) a := by
      ext x
      change |siblingZ J i k x| ≤ a ↔ -a ≤ siblingZ J i k x ∧ siblingZ J i k x ≤ a
      exact abs_le
    rw [heq, ← Measure.map_apply (show Measurable (siblingZ J i k) from
      ((gBlockSum_measurable (2^J) (siblingBlock J i k)).div_const _).mono (gSigma_le (2^J) (↑(siblingBlock J i k))) le_rfl)
      measurableSet_Icc, siblingZ_law J i (Nat.succ_le_of_lt (Finset.mem_range.mp hk))]
  rw [Finset.prod_congr rfl hval,Finset.prod_const,Finset.card_range]

end R256.Actual
