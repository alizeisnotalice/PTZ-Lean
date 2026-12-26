import AcuteSets.RectangleBudget
import AcuteSets.DensityBudget

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace
variable {n : ℕ}

/-- Actual strict density bound for a full-dimensional acute set in every
Euclidean dimension at least two. The whitening, area normalization,
radius law, finite certificate and both heat estimates are constructed. -/
theorem full_dimensional_strict {S : Finset (Point (n+1))} (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty) :
    (S.card:ℝ)<(1999/2000:ℝ)*(2:ℝ)^(n+1) := by
  by_contra! hbad
  have hρ : (1999/2000:ℝ)≤packingRho S := by
    unfold packingRho
    exact (le_div_iff₀ (by positivity)).mpr hbad
  obtain ⟨W,hW⟩ := exists_whitening (D_compact (S:=S)) (D_positive_of_hull_interior hfull)
  obtain ⟨lam,hlam,m,N,b,B,hne,hN,hB,hb,hp,hC,hpos,hA,hprob,hmean,hmom,_⟩ := exists_area_normalized_radius_literal W hfull
  let μ := radiusLaw N b hne B
  letI : IsProbabilityMeasure μ := hprob
  have hμ : ∀ᵐ r ∂μ,0≤r := (radiusLaw_positive_ae N b hN hne B).mono (fun _ h=>h.le)
  have hstop (v : ℝ) (hv : 0≤v) : 1-Real.exp (-v)≤∫ r,min r v ∂μ := (hmom v hv).1
  have hpos' : 0<volume.real (secondBody W lam S) := hC.symm ▸ hpos
  have ht : 0<paperT := by norm_num [paperT]
  have hh : 0<paperH := by norm_num [paperH]
  have hu := heat_upper_literal W hlam hS hfull N b B hN hb hp hB hC hpos' hA ht
  have hl := heat_lower_literal W hn hS hfull hW hρ hlam N b hN hC hne hpos' hb hp B hB hA ht hh
  have hG := combinedGain_paper_bound μ hμ hstop hρ
  have hD := densityPenalty_paper_bound
  change (135669931/100000000000:ℝ)≤combinedGain (radiusLaw N b hne B) (packingRho S) paperT paperH at hG
  norm_num [paperT,paperH] at hu hl hG hD
  linarith

/-- Exact original numbered Theorem 1.1: every finite acute set in
ordinary Euclidean space of dimension d≥2 has strictly fewer than
(1999/2000)·2^d points. No auxiliary premises. Degenerate affine spans,
empty sets and dimensions zero and one of the intrinsic span are covered. -/
theorem paper_main : MainClaim := by
  intro d hd S hS
  classical
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he,Finset.card_empty,Nat.cast_zero];positivity
  obtain ⟨k,R,hk,hcard,hR,hfull⟩ := reduce_to_full_span hS hne
  rw [←hcard]
  by_cases hk2 : 2≤k
  · have hmain : (R.card:ℝ)<(1999/2000:ℝ)*(2:ℝ)^k := by
      cases k with
      | zero => omega
      | succ n => exact full_dimensional_strict (by omega) hR hfull
    exact hmain.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by norm_num))
  · have hk1 : k≤1 := by omega
    have h1 := (packing_card_all hR).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk1)
    have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hd
    norm_num at h1 h2
    have h1' : (R.card:ℝ)≤2 := by exact_mod_cast h1
    linarith

/-- Direct literal surface statement for all d≥2, with explicit
quantification rather than only a proposition alias. -/
theorem acute_sets_strict_bound (d : ℕ) (hd : 2≤d) (S : Finset (Point d))
    (hS : IsAcute (S:Set (Point d))) : (S.card:ℝ)<(1999/2000:ℝ)*(2:ℝ)^d := paper_main d hd S hS

/-- The ordinary arbitrary-set formulation: no infinite acute set is
possible, and the genuine cardinality of every acute set has the strict
paper bound. This does not use the default ncard=0 convention for infinite sets. -/
theorem acute_set_finite_and_strict (d : ℕ) (hd : 2≤d) (S : Set (Point d))
    (hS : IsAcute S) : S.Finite ∧ (S.ncard:ℝ)<(1999/2000:ℝ)*(2:ℝ)^d := by
  classical
  have hfin : S.Finite := by
    by_contra hnot
    have hi : S.Infinite := hnot
    obtain ⟨R,hsub,hcard⟩ := hi.exists_subset_card_eq (2^d)
    have h := acute_sets_strict_bound d hd R (hS.mono hsub)
    rw [hcard] at h
    push_cast at h
    have hp : 0<(2:ℝ)^d := by positivity
    linarith
  refine ⟨hfin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact acute_sets_strict_bound d hd hfin.toFinset (by simpa using hS)

end AcuteSets
