import GridSqrt.ArrivalRanks
import GridSqrt.BinomialTail

/-! Actual compact-uniform ballot parameters and original numbered
Lemma 3.2. Draft only. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology

theorem halfWindow_ratio_tendsto :
    Tendsto (fun n : ℕ=>pAt n (halfWindow n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ=> (√(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun n=>pAt_nonneg _ _) ?_ hs
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hsq : 0<√(n:ℝ) := Real.sqrt_pos.2 hnr
  have hfl : (halfWindow n:ℝ)≤√(n:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  unfold pAt
  refine (div_le_div_of_nonneg_right hfl hnr.le).trans_eq ?_
  field_simp [hnr.ne',hsq.ne']
  nlinarith [Real.sq_sqrt hnr.le]

theorem gamma0_mono {p q : ℝ} (hpq : p≤q) :
    gamma0 p≤gamma0 q := by
  unfold gamma0
  linarith [mul_le_mul_of_nonneg_left hpq ell_pos.le]

theorem gamma0_lt_one {p : ℝ} (hp : p<1) : gamma0 p<1 := by
  unfold gamma0
  have h := mul_lt_mul_of_pos_left hp ell_pos
  linarith [ell_lt_one]

/-- A single sufficiently large dimension threshold works uniformly over
all j/n≤β<P_m. All hypotheses of the finite ballot theorem follow. -/
theorem uniform_ballot_parameters {m : ℕ} (hm : 4≤m)
    {β : ℝ} (hβ : β<P m) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, pAt n j≤β →
      0<n ∧ 0<halfWindow n ∧ j+halfWindow n≤lastScale n m ∧
      shortGamma n j (halfWindow n)<1 ∧
      (halfWindow n:ℝ)*(shortGamma n j (halfWindow n)/((n-j:ℕ):ℝ))≤1 := by
  have hβ1 := hβ.trans (P_lt_one hm)
  have hg := gamma0_lt_one hβ1
  let δ := min ((P m-β)/2) (min ((1-gamma0 β)/4) ((1-β)/2))
  have hδ : 0<δ := by unfold δ; positivity
  have he : ∀ᶠ n : ℕ in atTop,pAt n (halfWindow n)<δ :=
    (tendsto_order.1 halfWindow_ratio_tendsto).2 δ hδ
  have hH : ∀ᶠ n : ℕ in atTop,0<halfWindow n :=
    halfWindow_tendsto.eventually (eventually_gt_atTop 0)
  filter_upwards [he,hH,eventually_gt_atTop (0:ℕ)] with n hr hH hn j hj
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hδ1 : δ≤(P m-β)/2 := min_le_left _ _
  have hδ2 : δ≤(1-gamma0 β)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ≤(1-β)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hjH : j+halfWindow n≤lastScale n m := by
    unfold lastScale
    apply (Nat.le_floor_iff (mul_nonneg hnr.le (P_pos hm).le)).mpr
    have hs : pAt n (j+halfWindow n)≤P m := by
      rw [pAt_add]
      linarith
    simpa [pAt,mul_comm] using (div_le_iff₀ hnr).mp hs
  have hG : shortGamma n j (halfWindow n)<1 := by
    unfold shortGamma
    linarith [gamma0_mono hj]
  have hjnR : (j:ℝ)<n := by simpa only [one_mul] using (div_lt_iff₀ hnr).mp (by unfold pAt at hj; linarith : (j:ℝ)/n<1)
  have hjn : j<n := by exact_mod_cast hjnR
  have hdiff : ((n-j:ℕ):ℝ)=(n:ℝ)*(1-pAt n j) := by
    rw [Nat.cast_sub hjn.le]
    unfold pAt
    field_simp [hnr.ne'] <;> ring
  have hpos : 0<((n-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjn
  have hHb : (halfWindow n:ℝ)≤((n-j:ℕ):ℝ) := by
    rw [hdiff]
    have hb : pAt n (halfWindow n)≤1-pAt n j := by linarith
    simpa [pAt,mul_comm] using (div_le_iff₀ hnr).mp hb
  have hG0 : 0≤shortGamma n j (halfWindow n) := by
    unfold shortGamma gamma0
    positivity [ell_pos,pAt_nonneg n j,pAt_nonneg n (halfWindow n)]
  refine ⟨hn,hH,hjH,hG,?_⟩
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hpos).mpr
  rw [one_mul]
  exact (mul_le_of_le_one_right (by positivity) hG.le).trans hHb

/-- Public Lemma 3.2, uniform compact interval [α,β] in (0,P_m),
with an explicit universal choice C=2. -/
theorem paper_lemma_3_2 {m : ℕ} (hm : 4≤m) {α β : ℝ}
    (hα : 0<α) (hβ : β<P m) (hαβ : α≤β) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, pAt n j∈Set.Icc α β →
      ∀ D : Finset (Fin n),D.card=j →
      shortGamma n j (halfWindow n)<1 ∧
      1-shortGamma n j (halfWindow n)≤
        (conditionedLaw n m j D).real (shortEvent j (halfWindow n)) := by
  filter_upwards [uniform_ballot_parameters hm hβ] with n h j hj D hD
  obtain ⟨hn,hH,hjH,hG,haux⟩ := h j hj.2
  exact ⟨hG,short_range_finite hn hm hjH (hα.trans_le hj.1) hH hG haux D hD⟩

end GridSqrt
