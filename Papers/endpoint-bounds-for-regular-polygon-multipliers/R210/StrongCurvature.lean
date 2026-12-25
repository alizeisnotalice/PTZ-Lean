import R210.BoundaryLayer
namespace R210
noncomputable section
private lemma sq_lt_one_of_between {l x r : ℝ} (hl : l ^ 2 < 1) (hr : r ^ 2 < 1)
    (h1 : l ≤ x) (h2 : x ≤ r) : x ^ 2 < 1 := by
  rcases le_total x 0 with hn | hp
  · nlinarith [hl, h1, hn]
  · nlinarith [hr, h2, hp]
theorem arc_curvature_overlap_sq {s v v' ζ₂ C δ : ℝ}
    (hv : 0 ≤ v) (hv' : 0 ≤ v') (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hplus : (s + v) ^ 2 < 1) (hminus : (s - v) ^ 2 < 1)
    (hplus' : (s + v') ^ 2 < 1) (hminus' : (s - v') ^ 2 < 1)
    (h1 : |upperArc (s + v) + upperArc (s - v) - ζ₂| ≤ C * δ ^ 2)
    (h2 : |upperArc (s + v') + upperArc (s - v') - ζ₂| ≤ C * δ ^ 2) :
    |v^2-v'^2|≤2*C*δ^2:=by
  set g := fun t : ℝ => upperArc (s + t) + upperArc (s - t)
  have hg_diff : |g v - g v'| ≤ 2 * C * δ ^ 2 := by
    have htri : |g v - g v'| ≤ |g v - ζ₂| + |g v' - ζ₂| := by
      calc |g v - g v'| = |(g v - ζ₂) - (g v' - ζ₂)| := by ring_nf
        _ ≤ |g v - ζ₂| + |g v' - ζ₂| := abs_sub _ _
    linarith
  -- Show |v² - v'²| ≤ |g v - g v'| by applying MVT to h(t) = g(t) + t²
  have hsq_diff : |v ^ 2 - v' ^ 2| ≤ |g v - g v'| := by
    -- Helper: if 0 ≤ a ≤ b and (s ± a)², (s ± b)² < 1, then g(b) + b² ≤ g(a) + a²
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (s + a) ^ 2 < 1 → (s - a) ^ 2 < 1 → (s + b) ^ 2 < 1 → (s - b) ^ 2 < 1 →
        b ^ 2 - a ^ 2 ≤ g a - g b := by
      intro a b ha hab _ _ hpb hmb
      by_cases heq : a = b
      · subst heq; simp
      · have hlt : a < b := lt_of_le_of_ne hab heq
        set h := fun t : ℝ => g t + t ^ 2
        have hderiv_at : ∀ t ∈ Set.Icc a b,
            HasDerivAt h (deriv g t + 2 * t) t := by
          intro t ht
          have hpt : (s + t) ^ 2 < 1 :=
            sq_lt_one_of_between hmb hpb (by linarith [ha, ht.1, ht.2]) (by linarith [ht.2])
          have hmt : (s - t) ^ 2 < 1 :=
            sq_lt_one_of_between hmb hpb (by linarith [ht.2]) (by linarith [ha, ht.1, ht.2])
          have hg_hd : DifferentiableAt ℝ g t := by
            have hd1 := (hasDerivAt_upperArc hpt).comp t
              ((hasDerivAt_const t s).add (hasDerivAt_id t))
            have hd2 := (hasDerivAt_upperArc hmt).comp t
              ((hasDerivAt_const t s).sub (hasDerivAt_id t))
            exact (hd1.add hd2).differentiableAt
          have ht2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
            convert hasDerivAt_pow 2 t using 1; ring
          exact hg_hd.hasDerivAt.add ht2
        have hcont : ContinuousOn h (Set.Icc a b) :=
          fun t ht => (hderiv_at t ht).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ h (Set.Ioo a b) :=
          fun t ht => (hderiv_at t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h hlt hcont hdiff
        have hc_icc := Set.Ioo_subset_Icc_self hc
        have hc_nn : 0 ≤ c := le_trans ha hc_icc.1
        have hpc : (s + c) ^ 2 < 1 :=
          sq_lt_one_of_between hmb hpb (by linarith [ha, hc_icc.1, hc_icc.2]) (by linarith [hc_icc.2])
        have hmc : (s - c) ^ 2 < 1 :=
          sq_lt_one_of_between hmb hpb (by linarith [hc_icc.2]) (by linarith [ha, hc_icc.1, hc_icc.2])
        have hhc : deriv h c ≤ 0 := by
          rw [(hderiv_at c hc_icc).deriv]
          have := arc_sum_deriv_le_neg_two_mul hc_nn hpc hmc
          linarith
        have hslope_le : (h b - h a) / (b - a) ≤ 0 := by linarith
        have hba_pos : 0 < b - a := by linarith
        have hle0 : h b - h a ≤ 0 := (div_le_iff₀ hba_pos).mp hslope_le |>.trans_eq (by ring)
        dsimp [h] at hle0
        linarith
    rcases le_total v v' with hle | hge
    · have h := hmono v v' hv hle hplus hminus hplus' hminus'
      have hnonneg : 0 ≤ v' ^ 2 - v ^ 2 := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      exact h.trans (le_abs_self _)
    · have h := hmono v' v hv' hge hplus' hminus' hplus hminus
      have hnonneg : 0 ≤ v ^ 2 - v' ^ 2 := by nlinarith
      rw [abs_of_nonneg hnonneg]
      exact h.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  exact hsq_diff.trans hg_diff
end
end R210
