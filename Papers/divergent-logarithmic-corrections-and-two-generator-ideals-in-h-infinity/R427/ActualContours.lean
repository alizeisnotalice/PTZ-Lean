import R427.AnalyticInterface

/-! R427 §4–5: actual circle integral and analytic annular cancellation.
This proves the analytic obstruction bridge from geometric nonvanishing and
actual large integrals, not the construction of the jointly glued witnesses. -/
namespace R427
open Set Metric Complex Finset
open scoped Interval

noncomputable def normalizedCircle (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral f 0 r

def closedAnnulus (a b : ℝ) : Set ℂ :=
  closedBall 0 b \ ball 0 a

lemma normalizedCircle_zero (f : ℂ → ℂ) : normalizedCircle 0 f = 0 := by
  simp [normalizedCircle, circleIntegral.integral_radius_zero]

lemma closedAnnulus_subset_disk {a b : ℝ} (hb : b < 1) :
    closedAnnulus a b ⊆ unitDisk := by
  intro z hz
  have hnorm : ‖z‖ ≤ b := by
    simpa [closedAnnulus, Metric.mem_closedBall, dist_zero_right] using hz.1
  exact (mem_unitDisk_iff z).2 (lt_of_le_of_lt hnorm hb)

lemma normalizedCircle_eq_on_annulus
    {f : ℂ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : ContinuousOn f (closedAnnulus a b))
    (hd : ∀ z ∈ closedAnnulus a b, DifferentiableAt ℂ f z) :
    normalizedCircle b f = normalizedCircle a f := by
  unfold normalizedCircle
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    ha hab (s := ∅) Set.countable_empty hc
  intro z hz
  apply hd z
  refine ⟨Metric.ball_subset_closedBall hz.1.1, ?_⟩
  exact fun h => hz.1.2 (Metric.ball_subset_closedBall h)

lemma normalizedCircle_eq_zero_disk
    {f : ℂ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn f (closedBall 0 b))
    (hd : ∀ z ∈ closedBall 0 b, DifferentiableAt ℂ f z) :
    normalizedCircle b f = 0 := by
  unfold normalizedCircle
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hb (s := ∅) Set.countable_empty hc (fun z hz => hd z (Metric.ball_subset_closedBall hz.1)),
    smul_zero]

lemma circle_ratio_eq_on_annulus
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (hg : DifferentiableOn ℂ g unitDisk)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hnz : ∀ z ∈ closedAnnulus a b, g z ≠ 0) :
    normalizedCircle b (fun z => f z / g z) =
      normalizedCircle a (fun z => f z / g z) := by
  have hsub := closedAnnulus_subset_disk (a := a) hb
  apply normalizedCircle_eq_on_annulus ha hab
  · exact (hf.continuousOn.mono hsub).div (hg.continuousOn.mono hsub) hnz
  · intro z hz
    exact (hf.differentiableAt (isOpen_unitDisk.mem_nhds (hsub hz))).div
      (hg.differentiableAt (isOpen_unitDisk.mem_nhds (hsub hz))) (hnz z hz)

lemma circle_ratio_zero_disk
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (hg : DifferentiableOn ℂ g unitDisk)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b < 1)
    (hnz : ∀ z ∈ closedBall 0 b, g z ≠ 0) :
    normalizedCircle b (fun z => f z / g z) = 0 := by
  have hsub : closedBall (0 : ℂ) b ⊆ unitDisk := by
    intro z hz
    exact (mem_unitDisk_iff z).2 (lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hb)
  apply normalizedCircle_eq_zero_disk hb0
  · exact (hf.continuousOn.mono hsub).div (hg.continuousOn.mono hsub) hnz
  · intro z hz
    exact (hf.differentiableAt (isOpen_unitDisk.mem_nhds (hsub hz))).div
      (hg.differentiableAt (isOpen_unitDisk.mem_nhds (hsub hz))) (hnz z hz)


lemma normalizedCircle_bezout_decomposition
    {f1 f2 g1 g2 tau : ℂ → ℂ}
    (hf1 : DifferentiableOn ℂ f1 unitDisk) (hf2 : DifferentiableOn ℂ f2 unitDisk)
    (hg1 : DifferentiableOn ℂ g1 unitDisk) (hg2 : DifferentiableOn ℂ g2 unitDisk)
    (hsol : ∀ z ∈ unitDisk, f1 z * g1 z + f2 z * g2 z = tau z)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnz1 : ∀ z ∈ sphere 0 r, f1 z ≠ 0)
    (hnz2 : ∀ z ∈ sphere 0 r, f2 z ≠ 0) :
    normalizedCircle r (fun z => tau z / (f1 z * f2 z)) =
      normalizedCircle r (fun z => g1 z / f2 z) +
      normalizedCircle r (fun z => g2 z / f1 z) := by
  have hsub : sphere (0 : ℂ) r ⊆ unitDisk := by
    intro z hz
    exact (mem_unitDisk_iff z).2 (by
      have hnr : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
      rw [hnr]; exact hr1)
  have hA : CircleIntegrable (fun z => g1 z / f2 z) 0 r :=
    ((hg1.continuousOn.mono hsub).div (hf2.continuousOn.mono hsub) hnz2).circleIntegrable hr0
  have hB : CircleIntegrable (fun z => g2 z / f1 z) 0 r :=
    ((hg2.continuousOn.mono hsub).div (hf1.continuousOn.mono hsub) hnz1).circleIntegrable hr0
  unfold normalizedCircle
  rw [← smul_add, ← circleIntegral.integral_add hA hB]
  congr 1
  apply circleIntegral.integral_congr hr0
  intro z hz
  change tau z / (f1 z * f2 z) = g1 z / f2 z + g2 z / f1 z
  rw [← hsol z (hsub hz)]
  field_simp [hnz1 z hz, hnz2 z hz] <;> ring

/-- Ordered rings r(2j+1),r(2j+2), with gaps containing no zero of f2.
All data refer to actual complex functions and Euclidean annuli. -/
structure RingGeometry (f1 f2 : ℂ → ℂ) where
  n : ℕ
  radius : ℕ → ℝ
  radius_zero : radius 0 = 0
  radius_mono : Monotone radius
  radius_pos : ∀ j : ℕ, 0 < j → j ≤ 2 * n + 1 → 0 < radius j
  outer_lt_one : radius (2 * n + 1) < 1
  f1_ring_nonzero : ∀ j < n, ∀ z ∈ closedAnnulus (radius (2*j+1)) (radius (2*j+2)),
    f1 z ≠ 0
  f2_gap_nonzero : ∀ j ≤ n, ∀ z ∈ closedAnnulus (radius (2*j)) (radius (2*j+1)),
    f2 z ≠ 0
  outer_lower : ∀ z ∈ sphere 0 (radius (2*n+1)), (1/3 : ℝ) ≤ ‖f2 z‖

noncomputable def RingGeometry.ringIntegral {f1 f2 : ℂ → ℂ}
    (G : RingGeometry f1 f2) (tau : ℂ → ℂ) : ℂ :=
  ∑ j ∈ range G.n,
    (normalizedCircle (G.radius (2*j+2)) (fun z => tau z / (f1 z * f2 z)) -
     normalizedCircle (G.radius (2*j+1)) (fun z => tau z / (f1 z * f2 z)))

lemma ring_telescoping {I : ℕ → ℂ} (h0 : I 0 = 0) (n : ℕ)
    (hgap : ∀ j ≤ n, I (2*j+1) = I (2*j)) :
    (∑ j ∈ range n, (I (2*j+2) - I (2*j+1))) = I (2*n+1) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add] at *
    exact (hgap 0 (by omega)).trans h0 |>.symm
  | succ n ih =>
    rw [sum_range_succ, ih (fun j hj => hgap j (by omega))]
    have hA : 2 * (n+1) = 2*n+2 := by omega
    have hB := hgap (n+1) (by omega)
    rw [hB, hA]
    abel

lemma RingGeometry.radius_nonneg {f1 f2 : ℂ → ℂ} (G : RingGeometry f1 f2) (j : ℕ) :
    0 ≤ G.radius j := by
  rw [← G.radius_zero]
  exact G.radius_mono (Nat.zero_le j)

lemma RingGeometry.radius_lt_one {f1 f2 : ℂ → ℂ} (G : RingGeometry f1 f2) {j : ℕ}
    (hj : j ≤ 2*G.n+1) : G.radius j < 1 :=
  lt_of_le_of_lt (G.radius_mono hj) G.outer_lt_one

lemma sphere_subset_closedAnnulus_left {a b : ℝ} (hab : a ≤ b) :
    sphere (0 : ℂ) a ⊆ closedAnnulus a b := by
  intro z hz
  have heq : dist z 0 = a := hz
  exact ⟨by simpa [mem_closedBall, heq] using hab,
    by simp [mem_ball, heq]⟩

lemma sphere_subset_closedAnnulus_right {a b : ℝ} (hab : a ≤ b) :
    sphere (0 : ℂ) b ⊆ closedAnnulus a b := by
  intro z hz
  have heq : dist z 0 = b := hz
  exact ⟨by simp [mem_closedBall, heq], by simpa [mem_ball, heq] using not_lt.mpr hab⟩

lemma RingGeometry.integral_eq_outer_of_analytic_solution {f1 f2 tau g1 g2 : ℂ → ℂ}
    (G : RingGeometry f1 f2)
    (hf1 : DifferentiableOn ℂ f1 unitDisk) (hf2 : DifferentiableOn ℂ f2 unitDisk)
    (hg1 : DifferentiableOn ℂ g1 unitDisk) (hg2 : DifferentiableOn ℂ g2 unitDisk)
    (hsol : ∀ z ∈ unitDisk, f1 z * g1 z + f2 z * g2 z = tau z) :
    G.ringIntegral tau = normalizedCircle (G.radius (2*G.n+1)) (fun z => g1 z / f2 z) := by
  let I : ℕ → ℂ := fun k => normalizedCircle (G.radius k) (fun z => g1 z / f2 z)
  have hI0 : I 0 = 0 := by
    simp [I, G.radius_zero, normalizedCircle_zero]
  have hgap : ∀ j ≤ G.n, I (2*j+1) = I (2*j) := by
    intro j hj
    by_cases hz : j = 0
    · subst j
      have hnz : ∀ z ∈ closedBall (0 : ℂ) (G.radius 1), f2 z ≠ 0 := by
        intro z h
        apply G.f2_gap_nonzero 0 (Nat.zero_le _)
        simp [closedAnnulus, G.radius_zero, h]
      have hz := circle_ratio_zero_disk hg1 hf2 (G.radius_nonneg 1)
        (G.radius_lt_one (by omega)) hnz
      simpa [I, G.radius_zero, normalizedCircle_zero] using hz
    · exact circle_ratio_eq_on_annulus hg1 hf2
        (G.radius_pos (2*j) (by omega) (by omega))
        (G.radius_mono (by omega)) (G.radius_lt_one (by omega))
        (G.f2_gap_nonzero j hj)
  unfold RingGeometry.ringIntegral
  change _ = I (2*G.n+1)
  rw [← ring_telescoping hI0 G.n hgap]
  apply sum_congr rfl
  intro j hj
  have hjn : j < G.n := mem_range.mp hj
  have h1in := G.f1_ring_nonzero j hjn
  have hf1i : ∀ z ∈ sphere (0 : ℂ) (G.radius (2*j+1)), f1 z ≠ 0 :=
    fun z hz => h1in z (sphere_subset_closedAnnulus_left (G.radius_mono (by omega)) hz)
  have hf1o : ∀ z ∈ sphere (0 : ℂ) (G.radius (2*j+2)), f1 z ≠ 0 :=
    fun z hz => h1in z (sphere_subset_closedAnnulus_right (G.radius_mono (by omega)) hz)
  have hf2i : ∀ z ∈ sphere (0 : ℂ) (G.radius (2*j+1)), f2 z ≠ 0 :=
    fun z hz => G.f2_gap_nonzero j (by omega) z
      (sphere_subset_closedAnnulus_right (G.radius_mono (by omega)) hz)
  have hf2o : ∀ z ∈ sphere (0 : ℂ) (G.radius (2*j+2)), f2 z ≠ 0 := by
    intro z hz
    apply G.f2_gap_nonzero (j+1) (by omega)
    have hi : 2*(j+1)=2*j+2 := by omega
    rw [hi]
    exact sphere_subset_closedAnnulus_left (G.radius_mono (by omega : 2*j+2 ≤ 2*(j+1)+1)) hz
  have E1 := normalizedCircle_bezout_decomposition hf1 hf2 hg1 hg2 hsol
    (G.radius_nonneg (2*j+1)) (G.radius_lt_one (by omega)) hf1i hf2i
  have E2 := normalizedCircle_bezout_decomposition hf1 hf2 hg1 hg2 hsol
    (G.radius_nonneg (2*j+2)) (G.radius_lt_one (by omega)) hf1o hf2o
  have E3 := circle_ratio_eq_on_annulus hg2 hf1
    (G.radius_pos (2*j+1) (by omega) (by omega))
    (G.radius_mono (by omega)) (G.radius_lt_one (by omega)) h1in
  rw [E1, E2, E3]
  unfold I
  abel

lemma RingGeometry.integral_norm_le_of_analytic_solution {f1 f2 tau g1 g2 : ℂ → ℂ}
    (G : RingGeometry f1 f2)
    (hf1 : DifferentiableOn ℂ f1 unitDisk) (hf2 : DifferentiableOn ℂ f2 unitDisk)
    (hg1 : DifferentiableOn ℂ g1 unitDisk) (hg2 : DifferentiableOn ℂ g2 unitDisk)
    (hsol : ∀ z ∈ unitDisk, f1 z * g1 z + f2 z * g2 z = tau z)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ z ∈ unitDisk, ‖g1 z‖ ≤ M) :
    ‖G.ringIntegral tau‖ ≤ 3*M := by
  rw [G.integral_eq_outer_of_analytic_solution hf1 hf2 hg1 hg2 hsol]
  unfold normalizedCircle
  have hR := G.radius_nonneg (2*G.n+1)
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c := 0) (R := G.radius (2*G.n+1)) (C := 3*M)
    (f := fun z => g1 z / f2 z) hR ?_
  · exact h.trans (mul_le_of_le_one_left (by positivity) (le_of_lt G.outer_lt_one))
  · intro z hz
    have hn : ‖z‖ = G.radius (2*G.n+1) := by
      simpa [mem_sphere, dist_zero_right] using hz
    have hzD : z ∈ unitDisk := (mem_unitDisk_iff z).2 (hn ▸ G.outer_lt_one)
    have hf := G.outer_lower z hz
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖f2 z‖)]
    calc ‖g1 z‖ ≤ M := hbdd z hzD
      _ ≤ 3*M*‖f2 z‖ := by nlinarith [mul_nonneg hM (show 0 ≤ ‖f2 z‖ - 1/3 by linarith)]


/-- Actual pullback functions and ring-integral growth. This is a geometric /
analytic witness to be constructed by R427 §§2–5. It is not a residue-obstruction
field: the obstruction is proved below from Cauchy-Goursat. -/
structure ActualRingWitness (f1 f2 tau : ℂ → ℂ) where
  pullback : ℕ → ℂ → ℂ
  pullback_analytic : ∀ k, DifferentiableOn ℂ (pullback k) unitDisk
  pullback_maps : ∀ k, MapsTo (pullback k) unitDisk unitDisk
  geometry : ∀ k, RingGeometry (f1 ∘ pullback k) (f2 ∘ pullback k)
  integral_growth : ∀ k : ℕ,
    100 * (k : ℝ) - 2 ≤ ‖(geometry k).ringIntegral (tau ∘ pullback k)‖

theorem no_analyticBezout_of_actual_ring_witness
    {f1 f2 tau : ℂ → ℂ}
    (hf1 : DifferentiableOn ℂ f1 unitDisk)
    (hf2 : DifferentiableOn ℂ f2 unitDisk)
    (W : ActualRingWitness f1 f2 tau) :
    ¬ AnalyticBezout f1 f2 tau := by
  rintro ⟨g1, g2, h1, h2, hsol⟩
  obtain ⟨M, hM⟩ := h1.2
  let M0 : ℝ := max M 0
  obtain ⟨k, hk⟩ := exists_nat_gt ((3*M0+2)/100)
  have hf1k : DifferentiableOn ℂ (f1 ∘ W.pullback k) unitDisk :=
    hf1.comp (W.pullback_analytic k) (W.pullback_maps k)
  have hf2k : DifferentiableOn ℂ (f2 ∘ W.pullback k) unitDisk :=
    hf2.comp (W.pullback_analytic k) (W.pullback_maps k)
  have hg1k : DifferentiableOn ℂ (g1 ∘ W.pullback k) unitDisk :=
    h1.1.comp (W.pullback_analytic k) (W.pullback_maps k)
  have hg2k : DifferentiableOn ℂ (g2 ∘ W.pullback k) unitDisk :=
    h2.1.comp (W.pullback_analytic k) (W.pullback_maps k)
  have hsolk : ∀ z ∈ unitDisk,
      (f1 ∘ W.pullback k) z * (g1 ∘ W.pullback k) z +
      (f2 ∘ W.pullback k) z * (g2 ∘ W.pullback k) z =
        (tau ∘ W.pullback k) z := by
    intro z hz
    exact hsol _ (W.pullback_maps k hz)
  have hbddk : ∀ z ∈ unitDisk, ‖(g1 ∘ W.pullback k) z‖ ≤ M0 := by
    intro z hz
    exact (hM _ (W.pullback_maps k hz)).trans (le_max_left M 0)
  have hb := (W.geometry k).integral_norm_le_of_analytic_solution
    hf1k hf2k hg1k hg2k hsolk (le_max_right M 0) hbddk
  linarith [W.integral_growth k]

end R427
