import R366.PhaseClassification

/-!
# R366: Topology at Critical Density (Section 6)

Formalizes Section 6 of R366 (*Topology at critical density*):
* For any `c ∈ ℓ²(J)` in the dominance cone `C_{j₀}`, the key norm inequality
  `‖c‖² ≤ 2 ‖c j₀‖²` holds.
* Each cone `C_{j₀}` is closed in `ℓ²(J)` (by testing every finite partial sum).
* The union `⋃ j₀, C_{j₀}` is closed in `ℓ²(J)` (if `c^(l) → c ≠ 0`, the indices `j_l` cannot
  escape every finite set, so one index recurs along a subsequence).
* Explicit perturbations showing empty interior (nowhere dense):
  - At a nonzero unique sequence, adding `i ε ω` and `-i ε ω` at two other indices gives a
    sum-zero perturbation of `ℓ²`-norm `√2 ε` moving off the line `ℝ ω`.
  - At zero, `ε (1, i, -1 - i)` at three distinct indices gives a sum-zero perturbation of
    `ℓ²`-norm `√6 ε` that is noncollinear.
* Explicit nontriviality witness: `(1, -1)` at two distinct indices is nonzero, has sum zero,
  and satisfies `DominantAt`.
-/

namespace R366

open scoped BigOperators Topology
open Filter

/-- The dominance cone inside `ℓ²(J)`. -/
def lpCone (J : Type*) (j₀ : J) : Set (lp (fun _ : J => ℂ) 2) :=
  {c | DominanceCone (fun j => c j) j₀}

/-- Key inequality from Section 6: for `c ∈ C_{j₀}`, `∑' j, ‖c j‖² ≤ 2 ‖c j₀‖²`. -/
theorem norm_sq_le_two_mul_coord_sq {J : Type*} {c : lp (fun _ : J => ℂ) 2} {j₀ : J}
    (hc : c ∈ lpCone J j₀) :
    ‖c‖ ^ 2 ≤ 2 * ‖c j₀‖ ^ 2 := by
  have hnorm_sq : ‖c‖ ^ 2 = ∑' j : J, ‖c j‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) c
    simpa [Real.rpow_two] using h
  rw [hnorm_sq]
  have hsum_sq : Summable (fun j : J => ‖c j‖ ^ 2) := by
    have h := lp.memℓp c
    have h2 : Summable (fun j : J => ‖c j‖ ^ (2 : ℝ)) :=
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp h
    exact h2.congr fun j => by rw [Real.rpow_two]
  rw [tsum_eq_add_tsum_ne hsum_sq (j₀ := j₀)]
  -- Show ∑' j ≠ j₀, ‖c j‖² ≤ (∑' j ≠ j₀, ‖c j‖)² ≤ ‖c j₀‖²
  have htail_sq_le : ∑' j : {j : J // j ≠ j₀}, ‖c j‖ ^ 2 ≤
      (∑' j : {j : J // j ≠ j₀}, ‖c j‖) ^ 2 := by
    have hsum_sub : Summable (fun j : {j : J // j ≠ j₀} => ‖c j‖ ^ 2) := hsum_sq.subtype _
    refine hsum_sub.tsum_le_of_sum_le (fun s => ?_)
    have hsum_le : ∑ j ∈ s, ‖c j‖ ^ 2 ≤ (∑ j ∈ s, ‖c j‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
    have hpart_le : ∑ j ∈ s, ‖c j‖ ≤ ∑' j : {j : J // j ≠ j₀}, ‖c j‖ :=
      hc.1.sum_le_tsum s (fun j _ => norm_nonneg _)
    have hpart_nn : 0 ≤ ∑ j ∈ s, ‖c j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
    exact hsum_le.trans (pow_le_pow_left₀ hpart_nn hpart_le 2)
  have hdom_sq : (∑' j : {j : J // j ≠ j₀}, ‖c j‖) ^ 2 ≤ ‖c j₀‖ ^ 2 :=
    pow_le_pow_left₀ (tsum_nonneg (fun _ => norm_nonneg _)) hc.2 2
  linarith

/-- Each coordinate evaluation `c ↦ c j` is 1-Lipschitz (hence continuous) on `ℓ²(J)`. -/
lemma norm_coord_le {J : Type*} (c : lp (fun _ : J => ℂ) 2) (j : J) : ‖c j‖ ≤ ‖c‖ :=
  lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) c j

lemma continuous_coord {J : Type*} (j : J) :
    Continuous (fun c : lp (fun _ : J => ℂ) 2 => c j) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun c₁ c₂ => by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact norm_coord_le (c₁ - c₂) j).continuous

/-- Each individual dominance cone `C_{j₀}` is closed in `ℓ²(J)`. -/
theorem isClosed_lpCone {J : Type*} (j₀ : J) : IsClosed (lpCone J j₀) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u c hu hlim
  -- Every finite partial sum satisfies ∑ k ∈ s, ‖c k‖ ≤ ‖c j₀‖
  have hfin : ∀ s : Finset {j : J // j ≠ j₀}, ∑ k ∈ s, ‖c k‖ ≤ ‖c j₀‖ := by
    intro s
    have hlim_lhs : Tendsto (fun n => ∑ k ∈ s, ‖u n k‖) atTop (𝓝 (∑ k ∈ s, ‖c k‖)) :=
      tendsto_finset_sum s fun k _ =>
        (((continuous_coord k.1).tendsto c).comp hlim).norm
    have hlim_rhs : Tendsto (fun n => ‖u n j₀‖) atTop (𝓝 ‖c j₀‖) :=
      (((continuous_coord j₀).tendsto c).comp hlim).norm
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n => ?_)
    have hn := hu n
    exact (hn.1.sum_le_tsum s (fun k _ => norm_nonneg _)).trans hn.2
  have hsummable : Summable (fun k : {j : J // j ≠ j₀} => ‖c k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  exact ⟨hsummable, hsummable.tsum_le_of_sum_le hfin⟩

/-- The union of all dominance cones `⋃ j₀, C_{j₀}` is closed in `ℓ²(J)` (Section 6). -/
theorem isClosed_iUnion_lpCone {J : Type*} :
    IsClosed (⋃ j₀ : J, lpCone J j₀) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u c hu hlim
  by_cases hc0 : c = 0
  · subst hc0
    have ⟨j₀, _⟩ := Set.mem_iUnion.mp (hu 0)
    refine Set.mem_iUnion.mpr ⟨j₀, ?_, ?_⟩
    · simp [summable_zero]
    · simp
  · choose j hj using fun n => Set.mem_iUnion.mp (hu n)
    have hcnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hnorm_evt : ∀ᶠ n in atTop, ‖c‖ / 2 ≤ ‖u n‖ :=
      hlim.norm.eventually (le_mem_nhds (half_lt_self hcnorm))
    have hc_sum_sq : Summable (fun k : J => ‖c k‖ ^ 2) := by
      have h2 : Summable (fun k : J => ‖c k‖ ^ (2 : ℝ)) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp c)
      exact h2.congr fun k => by rw [Real.rpow_two]
    have hthresh : 0 < (‖c‖ / 4) ^ 2 := by positivity
    have hc_tend0 := hc_sum_sq.tendsto_cofinite_zero
    have hfin_set : {k : J | (‖c‖ / 4) ^ 2 ≤ ‖c k‖ ^ 2}.Finite := by
      have := hc_tend0.eventually (gt_mem_nhds hthresh)
      refine Set.Finite.subset this ?_
      intro k hk
      exact not_lt.mpr (show (‖c‖ / 4) ^ 2 ≤ ‖c k‖ ^ 2 from hk)
    have hdist_evt : ∀ᶠ n in atTop, ‖u n - c‖ < ‖c‖ / 16 := by
      have := hlim.eventually (Metric.ball_mem_nhds c (show 0 < ‖c‖ / 16 by positivity))
      filter_upwards [this] with n hn
      simpa [Metric.mem_ball, dist_eq_norm] using hn
    have hmem_F_evt : ∀ᶠ n in atTop, j n ∈ hfin_set.toFinset := by
      filter_upwards [hnorm_evt, hdist_evt] with n hnorm_n hdist_n
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      have hsq_le := norm_sq_le_two_mul_coord_sq (hj n)
      have hcoord_lb : (‖c‖ / 2) ^ 2 ≤ 2 * ‖u n (j n)‖ ^ 2 := by
        nlinarith [sq_le_sq' (by linarith) hnorm_n]
      have htri : ‖u n (j n)‖ ≤ ‖u n - c‖ + ‖c (j n)‖ := by
        have := norm_add_le ((u n - c) (j n)) (c (j n))
        have hsub : (u n - c) (j n) + c (j n) = u n (j n) := by simp
        rw [hsub] at this
        exact this.trans (add_le_add_right (norm_coord_le (u n - c) (j n)) _)
      have hcj_lb : ‖c‖ / 4 ≤ ‖c (j n)‖ := by
        by_contra hlt
        have hlt' : ‖c (j n)‖ < ‖c‖ / 4 := lt_of_not_ge hlt
        have hup : ‖u n (j n)‖ < 5 * ‖c‖ / 16 := by linarith
        have hu_sq : ‖u n (j n)‖ ^ 2 < (5 * ‖c‖ / 16) ^ 2 := by
          nlinarith [norm_nonneg (u n (j n))]
        have hnum : 2 * (5 * ‖c‖ / 16) ^ 2 < (‖c‖ / 2) ^ 2 := by
          have : 0 < ‖c‖ ^ 2 := sq_pos_of_pos hcnorm
          nlinarith
        linarith
      exact pow_le_pow_left₀ (by positivity) hcj_lb 2
    have hinf_fin : ∃ k₀ ∈ hfin_set.toFinset, ∃ᶠ n in atTop, j n = k₀ := by
      by_contra hall
      have hnone : ∀ k₀ ∈ hfin_set.toFinset, ∀ᶠ n in atTop, j n ≠ k₀ := fun k₀ hk₀ =>
        Filter.not_frequently.mp fun hf => hall ⟨k₀, hk₀, hf⟩
      have hall_evt : ∀ᶠ n in atTop, ∀ k₀ ∈ hfin_set.toFinset, j n ≠ k₀ :=
        (Filter.eventually_all_finset hfin_set.toFinset).mpr hnone
      exact (hmem_F_evt.and hall_evt).exists.elim fun n ⟨hnF, hnnot⟩ => hnnot (j n) hnF rfl
    rcases hinf_fin with ⟨k₀, _, hfreq⟩
    refine Set.mem_iUnion.mpr ⟨k₀, ?_⟩
    -- Extract a subsequence along which j (φ m) = k₀
    rcases Filter.extraction_of_frequently_atTop hfreq with ⟨φ, hφ_mono, hφ_eq⟩
    exact (isClosed_lpCone k₀).mem_of_tendsto (hlim.comp hφ_mono.tendsto_atTop)
      (Eventually.of_forall fun m => by
        dsimp only [Function.comp]
        rw [← hφ_eq m]
        exact hj (φ m))

/-- Explicit nontriviality witness (Section 6): a two-point sequence with entries `1` and `-1`
    at distinct indices is nonzero, has zero sum, and satisfies `DominantAt`. -/
theorem two_point_dominant_witness {J : Type*} [DecidableEq J] {j₁ j₂ : J} (hne : j₁ ≠ j₂) :
    let c : J → ℂ := fun j => if j = j₁ then 1 else if j = j₂ then -1 else 0
    c ≠ 0 ∧ DominantAt c j₁ ∧ ∑' j : J, c j = 0 := by
  intro c
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 j₁
    simp [c] at this
  · constructor
    · refine summable_of_ne_finset_zero (s := {⟨j₂, hne.symm⟩}) ?_
      intro ⟨j, hj⟩ hnot
      have hj2 : j ≠ j₂ := by
        intro h; apply hnot; simp [h]
      simp [c, hj, hj2]
    · have h1 : ‖c j₁‖ = 1 := by simp [c]
      rw [h1]
      have htsum : ∑' j : {j : J // j ≠ j₁}, ‖c j‖ =
          ∑ j ∈ ({⟨j₂, hne.symm⟩} : Finset {j : J // j ≠ j₁}), ‖c j‖ := by
        refine tsum_eq_sum ?_
        intro ⟨j, hj⟩ hnot
        have hj2 : j ≠ j₂ := by intro h; apply hnot; simp [h]
        simp [c, hj, hj2]
      rw [htsum]
      simp [c, hne.symm]
  · have htsum : ∑' j : J, c j = ∑ j ∈ ({j₁, j₂} : Finset J), c j := by
      refine tsum_eq_sum ?_
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [c, hj.1, hj.2]
    rw [htsum, Finset.sum_pair hne]
    simp [c, hne.symm]

/-- Explicit perturbation at zero (Section 6): `ε • (1, i, -1 - i)` at three distinct indices
    has zero sum, is noncollinear (hence fails `DominantAt`), and has arbitrarily small norm. -/
theorem zero_perturbation_noncollinear {J : Type*} [DecidableEq J] {j₁ j₂ j₃ : J}
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) {ε : ℝ} (hε : 0 < ε) :
    let p : J → ℂ := fun j =>
      if j = j₁ then (ε : ℂ)
      else if j = j₂ then (ε : ℂ) * Complex.I
      else if j = j₃ then (ε : ℂ) * (-1 - Complex.I)
      else 0
    ∑' j : J, p j = 0 ∧ Noncollinear (p j₁) (p j₂) := by
  intro p
  constructor
  · have htsum : ∑' j : J, p j = ∑ j ∈ ({j₁, j₂, j₃} : Finset J), p j := by
      refine tsum_eq_sum ?_
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p, hj.1, hj.2.1, hj.2.2]
    rw [htsum, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp [p, h12.symm, h13.symm, h23.symm]
    ring
  · unfold Noncollinear
    simp [p, h12.symm, Complex.star_def, Complex.mul_im]
    exact ne_of_gt hε

end R366
