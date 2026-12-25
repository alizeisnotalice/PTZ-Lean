import R493.MainComplete
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000
theorem actualChain_for_J (d : ℕ) (ν c C H delta r ε : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hC : 0 ≤ C) (hH : 0 < H) (hδ : 0 < delta)
    (hr : 0 < r) (he : 0 < ε) (hBF : BFLocalEstimate d ν c C H delta)
    (J : ℕ) (hJ : 0 < J) (hrJ : chainRadius (1+Real.sqrt d) (1+delta/2) J ≤ r) :
    ∃ m : ℕ,0 < m ∧
    ∀ (S : Set (DVec d)) (u : ℕ→ℕ),
      m ≤ u 0 → (∀ j,j+1 < J→u j+m ≤ u (j+1)) →
      (∀ j < J,LinePorous S ν ((2:ℝ)^(u j))) →
      ∀ g : ActualL2 d,FreqSupport g (bufferedSet S 1) → ∀ y : DVec d,
      regionNorm (Metric.ball y (1+Real.sqrt d)) g ≤ Real.exp (C*actualChainCost (1+Real.sqrt d) (1+delta/2) u J)*
          regionNorm (Metric.ball y r) g + ε*‖g‖ := by
  let r0 := 1+Real.sqrt (d:ℝ)
  let lam := 1+delta/2
  have hr0 : 0 < r0 := by dsimp [r0]; positivity
  have hlam : 1 < lam := by dsimp [lam]; linarith
  obtain ⟨m,hm,hD,hDC,hpow,hH0,hε⟩ := chainConstants_exists r0 lam ν c C H ε J hr0 hlam hν hc hC hH he hJ
  refine ⟨m,hm,?_⟩
  intro S u hu0 husep hPor g hg y
  let s := chainScale r0 lam u
  let F (j : ℕ) := regionNorm (Metric.ball y (chainRadius r0 lam j)) g
  let D := (2:ℝ)^m/lam
  have hs : ∀ j < J,0 ≤ s j := by
    intro j hj
    exact mul_nonneg (chainRadius_pos r0 lam (j+1) hr0 (by linarith)).le (by positivity)
  have hsg : ∀ j,j+1 < J→D*s j ≤ s (j+1) :=
    fun j hj=>chainScale_growth r0 lam u m j hr0 (by linarith) (husep j hj)
  have huall : ∀ j < J,m ≤ u j := by
    intro j hj
    induction j with
    | zero => exact hu0
    | succ j ih =>
      have hh := ih (by omega)
      have hh2 := husep j hj
      omega
  have hs0 : chainRadius r0 lam 1*(2:ℝ)^m ≤ s 0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hu0)
      (chainRadius_pos r0 lam 1 hr0 (by linarith)).le
  have hsH : ∀ j < J,H ≤ s j := fun j hj=>hH0.trans (hs0.trans (chainScale_lower s D J hD hs hsg j hj))
  have herr := chainError_bound s D c C ε J hD hc hC he hJ hs hsg hDC (hε.trans hs0)
  have hstep : ∀ j < J,Real.exp (C*chainPrefix s j)*F j ≤ Real.exp (C*chainPrefix s (j+1))*F (j+1)+(ε/J)*‖g‖ := by
    intro j hj
    have hR : 4/ν ≤ (2:ℝ)^(u j) := hpow.trans (pow_le_pow_right₀ (by norm_num) (huall j hj))
    have hrPos := chainRadius_pos r0 lam (j+1) hr0 (by linarith)
    have hlocal := hBF S ((2:ℝ)^(u j)) (chainRadius r0 lam (j+1)) hR (hsH j hj) hrPos
      (hPor j hj) g hg y
    have heqr : (1+delta/2)*chainRadius r0 lam (j+1)=chainRadius r0 lam j :=
      chainRadius_relation r0 lam j (by linarith)
    rw [heqr] at hlocal
    rw [mul_assoc C,mul_assoc (-c)] at hlocal
    change F j ≤ Real.exp (C*s j)*F (j+1)+Real.exp (-c*s j)*‖g‖ at hlocal
    calc
      _ ≤ Real.exp (C*chainPrefix s j)*(Real.exp (C*s j)*F (j+1)+Real.exp (-c*s j)*‖g‖) :=
        mul_le_mul_of_nonneg_left hlocal (Real.exp_nonneg _)
      _ = Real.exp (C*chainPrefix s (j+1))*F (j+1)+
          (Real.exp (C*chainPrefix s j)*Real.exp (-c*s j))*‖g‖ := by
        rw [chainPrefix_succ,mul_add,mul_add,Real.exp_add]
        ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (herr j hj) (norm_nonneg _)) _
  have ht := chainTelescoping s F C ε ‖g‖ J hJ hstep
  have hF0 : F 0=regionNorm (Metric.ball y r0) g := by simp [F,chainRadius]
  rw [hF0] at ht
  refine ht.trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact regionNorm_mono (Metric.ball_subset_ball hrJ) g


/-- Literal paper chain, every positive J whose terminal radius is small enough,
in particular the first positive one. The actual local BF input is proved. -/
theorem paper_chain_lemma (d : ℕ) (hd : 1 ≤ d) (ν r : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hr : 0 < r) :
    ∃ C delta : ℝ,0 < C ∧ 0 < delta ∧ delta < 1/16 ∧
    ∀ J : ℕ,0 < J → chainRadius (1+Real.sqrt d) (1+delta/2) J ≤ r →
      ∀ ε : ℝ,0 < ε → ε < 1 → ∃ m : ℕ,0 < m ∧
        ∀ (S : Set (DVec d)) (u : ℕ→ℕ),
          m ≤ u 0 → (∀ j,j+1 < J→u j+m ≤ u (j+1)) →
          (∀ j < J,LinePorous S ν ((2:ℝ)^(u j))) →
          ∀ g : ActualL2 d,FreqSupport g (bufferedSet S 1) →
          ∀ (k : LatticeIndex d) (z : DVec d),Metric.ball z r ⊆ latticeCell k →
          regionNorm (latticeCell k) g ≤ Real.exp (C*actualChainCost (1+Real.sqrt d) (1+delta/2) u J)*
            regionNorm (Metric.ball z r) g + ε*‖g‖ := by
  obtain ⟨c,C,H,δ,hc,hC,hH,hδ,hδ',hBF⟩ := BF_single_scale_proved d hd ν hν hν'
  refine ⟨C,δ,hC,hδ,hδ',?_⟩
  intro J hJ hrJ ε he he'
  obtain ⟨m,hm,Hchain⟩ := actualChain_for_J d ν c C H δ r ε hν hc hC.le hH hδ hr he hBF J hJ hrJ
  refine ⟨m,hm,?_⟩
  intro S u hu hsep hP g hg k z hz
  have hzC := hz (Metric.mem_ball_self hr)
  exact (regionNorm_mono (latticeCell_outerBall k z hzC) g).trans (Hchain S u hu hsep hP g hg z)

end
end R493
