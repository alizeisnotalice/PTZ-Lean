import R368.CoeffDomain
namespace R368
open scoped InnerProductSpace BigOperators ENNReal
noncomputable section

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- One and the same genuine construction realizes the manuscript's
Lemma 2.1, Theorem 1.1, and Proposition 5.1. The coefficient domain
is the actual subtype of vectors with bounded weighted inner products,
with its true supremum norm. -/
theorem paper_all_numbered (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    {A : ℝ} (hA : 0 < A) {η : ℕ → ℝ} (hη : ∀ n, 0 < η n) :
    Nonempty (TailAdaptedBasis (𝕜 := 𝕜) f) ∧
      ∃ D : WeightedReconData (𝕜 := 𝕜) f A η,
        letI : NormedAddCommGroup (CoeffDomain D) := NormedAddCommGroup.ofCore (CoeffDomain.core hA)
        letI : NormedSpace 𝕜 (CoeffDomain D) := NormedSpace.ofCore (CoeffDomain.core hA)
        CompleteSpace (CoeffDomain D) ∧
          ∃ ι : CoeffDomain D →L[𝕜] H,
            (∀ x, ι x = x.val) ∧ ‖ι‖ ≤ (Real.sqrt A)⁻¹ ∧ IsCompactOperator ι := by
  refine ⟨exists_tailAdaptedBasis f hcomplete, ?_⟩
  obtain ⟨D⟩ := exists_weightedReconData f hcomplete hA hη
  exact ⟨D, coeffDomain_banach_and_compact D hA⟩

/-- Exact extended supremum equals the finite real coefficient norm on D∞. -/
lemma coeffNorm_ofReal_eq_extended (f : ℕ → H) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (x : H) (hx : inCoeffDomain (𝕜 := 𝕜) f w x) :
    ENNReal.ofReal (coeffNorm (𝕜 := 𝕜) f w x) =
      ⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖) := by
  have hL : (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) ≤ ENNReal.ofReal (coeffNorm (𝕜 := 𝕜) f w x) :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (le_coeffNorm f w x hx n)
  have hf : (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) ≠ ⊤ :=
    ne_of_lt (hL.trans_lt ENNReal.ofReal_lt_top)
  refine le_antisymm ((ENNReal.ofReal_le_iff_le_toReal hf).mpr ?_) hL
  exact ciSup_le fun n =>
    (ENNReal.ofReal_le_iff_le_toReal hf).mp (le_iSup (fun m : ℕ => ENNReal.ofReal (w m * ‖⟪f m, x⟫_𝕜‖)) n)

lemma inCoeffDomain_iff_extended_finite (f : ℕ → H) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (x : H) : inCoeffDomain (𝕜 := 𝕜) f w x ↔
      (⨆ n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖)) < ⊤ := by
  constructor
  · intro hx
    rw [←coeffNorm_ofReal_eq_extended f w hw x hx]
    exact ENNReal.ofReal_lt_top
  · intro h
    by_contra hn
    rw [iSup_ennreal_eq_top_of_not_inCoeffDomain f w x hn] at h
    exact (lt_irrefl _ h)

/-- A lower extended ℓ^p estimate for any positive finite exponent forces
completeness, including when the sum is allowed to be infinite. -/
theorem complete_of_lp_lower_bound (f : ℕ → H) {A p : ℝ} (hA : 0 < A) (hp : 0 < p)
    {w : ℕ → ℝ}
    (hbound : ∀ x : H, ENNReal.ofReal (Real.sqrt A * ‖x‖) ≤
      (∑' n : ℕ, ENNReal.ofReal (w n * ‖⟪f n, x⟫_𝕜‖) ^ p) ^ p⁻¹) :
    (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤ := by
  rw [←Submodule.orthogonal_eq_bot_iff,eq_bot_iff]
  intro x hx
  have hzero (n : ℕ) : ⟪f n,x⟫_𝕜 = 0 :=
    hx (f n) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩))
  have h := hbound x
  simp only [hzero, norm_zero, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, tsum_zero,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] at h
  have h' := ENNReal.ofReal_eq_zero.mp (le_antisymm h (zero_le _))
  exact norm_eq_zero.mp (by nlinarith [Real.sqrt_pos.mpr hA,norm_nonneg x])

end
end R368
