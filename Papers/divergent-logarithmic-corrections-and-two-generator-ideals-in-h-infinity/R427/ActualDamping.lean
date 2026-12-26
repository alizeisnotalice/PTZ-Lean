import R427.ActualGluing

/-! Damping bridge from analytic finite disk templates to the complete real
half-plane gluing theorem. The actual finite template construction is separate. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators
noncomputable section

lemma norm_cayleyToDisk_sub_one {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖cayleyToDisk z-1‖ = 2/‖z+Complex.I‖ := by
  have hd := cayleyToDisk_denom_ne_zero hz.le
  unfold cayleyToDisk
  rw [show (z-Complex.I)/(z+Complex.I)-1 =
      -2*Complex.I/(z+Complex.I) by field_simp [hd] <;> ring,
    norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num

lemma norm_cayleyToDisk_sub_one_le {z : ℂ} (hz : z ∈ upperHalfPlane)
    (h : 1 < ‖z‖) : ‖cayleyToDisk z-1‖ ≤ 2/(‖z‖-1) := by
  rw [norm_cayleyToDisk_sub_one hz]
  have hh := norm_sub_norm_le z (-Complex.I)
  simp only [norm_neg, norm_I, sub_neg_eq_add] at hh
  exact div_le_div₀ (by norm_num) le_rfl (by linarith) hh

lemma damp_denom_nonzero {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    (B:ℂ)-Complex.I*z ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  rw [dampH_denom_re,Complex.zero_re] at h'
  linarith [show 0 < z.im from hz]

lemma dampH_diff {B : ℝ} (hB : 0 < B) : DifferentiableOn ℂ (dampH B) upperHalfPlane :=
  (differentiableOn_const (B:ℂ)).div ((differentiableOn_const (B:ℂ)).sub
    ((differentiableOn_const Complex.I).mul differentiableOn_id)) (fun _ hz => damp_denom_nonzero hB hz)

lemma damp_denom_norm_ge_B {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    B ≤ ‖(B:ℂ)-Complex.I*z‖ := by
  have h := Complex.re_le_norm ((B:ℂ)-Complex.I*z)
  rw [dampH_denom_re] at h
  linarith [show 0 < z.im from hz]

lemma damp_denom_norm_ge_z {B : ℝ} (hB : 0 ≤ B) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖z‖ ≤ ‖(B:ℂ)-Complex.I*z‖ := by
  have h : 0 ≤ z.im := hz.le
  have hsq : ‖z‖^2 ≤ ‖(B:ℂ)-Complex.I*z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, dampH_denom_re,dampH_denom_im]
    nlinarith [mul_nonneg hB h]
  nlinarith [norm_nonneg z,norm_nonneg ((B:ℂ)-Complex.I*z)]

lemma dampH_far_bound {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : z ∈ upperHalfPlane) (hnz : 0 < ‖z‖) :
    ‖dampH B z‖ ≤ B/‖z‖ := by
  unfold dampH
  rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
  exact div_le_div₀ hB.le le_rfl hnz (damp_denom_norm_ge_z hB.le hz)

lemma dampH_sub_one_bound {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖dampH B z-1‖ ≤ ‖z‖/B := by
  have h := damp_denom_nonzero hB hz
  rw [show dampH B z-1 = Complex.I*z/((B:ℂ)-Complex.I*z) by
    unfold dampH; field_simp [h] <;> ring,norm_div,norm_mul,Complex.norm_I,one_mul]
  exact div_le_div₀ (norm_nonneg _) le_rfl hB (damp_denom_norm_ge_B hB.le hz)

/-- Genuine local disk data (continuous up to the boundary, analytic inside)
before damping or gluing. Their existence is the remaining finite-template
problem, not an assumed global obstruction. -/
structure DiskTemplate (ψ : MonotoneWeight) where
  p : Fin 2 → ℂ → ℂ
  u : ℂ → ℂ
  μ : ℝ
  μ_pos : 0 < μ
  μ_le_one : μ ≤ 1
  diff_p : ∀ a, DifferentiableOn ℂ (p a) unitDisk
  cont_p : ∀ a, ContinuousOn (p a) (closedBall 0 1)
  p_at_one : ∀ a, p a 1 = 1
  diff_u : DifferentiableOn ℂ u unitDisk
  p_bound : ∀ a w, w ∈ unitDisk → ‖p a w‖ ≤ 1
  row_floor : ∀ w ∈ unitDisk, μ ≤
    rowNorm (fun z => p 0 z/(Real.sqrt 2:ℂ)) (fun z => p 1 z/(Real.sqrt 2:ℂ)) w
  target_gate : ∀ w ∈ unitDisk, ‖u w‖ ≤ (1/4:ℝ)*Phi ψ (
    rowNorm (fun z => p 0 z/(Real.sqrt 2:ℂ)) (fun z => p 1 z/(Real.sqrt 2:ℂ)) w/2)

def DiskTemplate.gen {ψ : MonotoneWeight} (D : DiskTemplate ψ) (a : Fin 2) (w : ℂ) : ℂ :=
  D.p a w/(Real.sqrt 2:ℂ)

lemma DiskTemplate.gen_diff {ψ : MonotoneWeight} (D : DiskTemplate ψ) (a : Fin 2) :
    DifferentiableOn ℂ (D.gen a) unitDisk := (D.diff_p a).div_const _

lemma DiskTemplate.gen_bound {ψ : MonotoneWeight} (D : DiskTemplate ψ) (a : Fin 2)
    {w : ℂ} (hw : w ∈ unitDisk) : ‖D.gen a w‖ ≤ 1 := by
  have hrow := scaled_pair_row_le_one (D.p 0) (D.p 1) w (D.p_bound 0 w hw) (D.p_bound 1 w hw)
  have hh : a = 0 ∨ a = 1 := by have h := a.isLt; omega
  rcases hh with h|h
  · rw [h]; exact (rowNorm_ge_first _ _ _).trans hrow
  · rw [h]; exact (rowNorm_ge_second _ _ _).trans hrow

lemma DiskTemplate.target_bound {ψ : MonotoneWeight} (D : DiskTemplate ψ)
    {w : ℂ} (hw : w ∈ unitDisk) : ‖D.u w‖ ≤ Phi ψ 1 := by
  let r := rowNorm (D.gen 0) (D.gen 1) w
  have hr0 := rowNorm_nonneg (D.gen 0) (D.gen 1) w
  have hr1 : r ≤ 1 := scaled_pair_row_le_one _ _ _ (D.p_bound 0 w hw) (D.p_bound 1 w hw)
  have hgate : ‖D.u w‖ ≤ (1/4:ℝ)*Phi ψ (r/2) := D.target_gate w hw
  have h := Phi_mono ψ (s:=r/2) (t:=1) (by linarith) (by linarith) (by norm_num)
  linarith [Phi_nonneg ψ (s:=1) (by norm_num) (by norm_num)]

lemma DiskTemplate.generators_tend_to_one {ψ : MonotoneWeight} (D : DiskTemplate ψ)
    (a : Fin 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ upperHalfPlane, R ≤ ‖z‖ → ‖D.p a (cayleyToDisk z)-1‖ ≤ ε := by
  have hone : (1:ℂ) ∈ closedBall 0 1 := by simp [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.mp ((D.cont_p a).continuousWithinAt hone) ε hε
  refine ⟨2+2/δ,by positivity,?_⟩
  intro z hz hr
  have hnorm : 1 < ‖z‖ := by have hh := div_pos (by norm_num : (0:ℝ)<2) hδ; linarith
  have hdist : dist (cayleyToDisk z) 1 < δ := by
    rw [dist_eq_norm]
    refine (norm_cayleyToDisk_sub_one_le hz hnorm).trans_lt ?_
    apply (div_lt_iff₀ (by linarith)).2
    have hh := (div_le_iff₀ hδ).mp (show 2/δ ≤ ‖z‖-2 by linarith)
    nlinarith
  have hmem : cayleyToDisk z ∈ closedBall (0:ℂ) 1 := by
    simpa [Metric.mem_closedBall,dist_zero_right] using (cayleyToDisk_norm_lt_one hz).le
  have hw := hc hmem hdist
  rw [dist_eq_norm,D.p_at_one] at hw
  exact hw.le

/-- The actual polynomial/cayley/damping composition. -/
def DiskTemplate.toHalfPlane {ψ : MonotoneWeight} (D : DiskTemplate ψ) {B : ℝ} (hB : 0 < B) :
    HalfPlaneTemplate ψ where
  p := fun a => D.p a ∘ cayleyToDisk
  u := fun z => D.u (cayleyToDisk z)*dampH B z
  μ := D.μ
  μ_pos := D.μ_pos
  μ_le_one := D.μ_le_one
  diff_p := fun a => (D.diff_p a).comp cayleyToDisk_diff cayleyToDisk_maps
  diff_u := (D.diff_u.comp cayleyToDisk_diff cayleyToDisk_maps).mul (dampH_diff hB)
  p_bound := fun a z hz => D.p_bound a _ (cayleyToDisk_maps hz)
  row_floor := fun z hz => D.row_floor _ (cayleyToDisk_maps hz)
  target_gate := by
    intro z hz
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dampH_le_one hB hz.le)).trans
      (D.target_gate _ (cayleyToDisk_maps hz))
  far := by
    intro ε hε
    obtain ⟨r0,hr0,h0⟩ := D.generators_tend_to_one 0 hε
    obtain ⟨r1,hr1,h1⟩ := D.generators_tend_to_one 1 hε
    let K := Phi ψ 1
    have hK : 0 ≤ K := Phi_nonneg ψ (by norm_num) (by norm_num)
    let R := max (max r0 r1) (1+K*B/ε)
    have hR0 : 0 ≤ R := hr0.trans ((le_max_left r0 r1).trans (le_max_left _ _))
    refine ⟨R,hR0,?_⟩
    intro z hz hr
    have h1r : 1+K*B/ε ≤ ‖z‖ := (le_max_right _ _).trans hr
    have hnr : 0 < ‖z‖ := by have := div_nonneg (mul_nonneg hK hB.le) hε.le; linarith
    refine ⟨?_,?_⟩
    · intro a
      have hh : a = 0 ∨ a = 1 := by have h := a.isLt; omega
      rcases hh with rfl|rfl
      · exact h0 z hz (((le_max_left r0 r1).trans (le_max_left _ _)).trans hr)
      · exact h1 z hz (((le_max_right r0 r1).trans (le_max_left _ _)).trans hr)
    · rw [norm_mul]
      have hb := mul_le_mul (D.target_bound (cayleyToDisk_maps hz)) (dampH_far_bound hB hz hnr)
        (norm_nonneg _) hK
      apply hb.trans
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hnr).2
      have hh := (div_le_iff₀ hε).mp (show K*B/ε ≤ ‖z‖ by linarith [h1r])
      simpa [mul_comm] using hh

lemma DiskTemplate.toHalfPlane_gen_eq {ψ : MonotoneWeight} (D : DiskTemplate ψ)
    {B : ℝ} (hB : 0 < B) (a : Fin 2) {w : ℂ} (hw : w ∈ unitDisk) :
    (D.toHalfPlane hB).localGen a w = D.gen a w := by
  unfold HalfPlaneTemplate.localGen DiskTemplate.toHalfPlane DiskTemplate.gen
  simp [cayleyToDisk_cayleyToUHP ((mem_unitDisk_iff w).mp hw)]

lemma DiskTemplate.toHalfPlane_target_eq {ψ : MonotoneWeight} (D : DiskTemplate ψ)
    {B : ℝ} (hB : 0 < B) {w : ℂ} (hw : w ∈ unitDisk) :
    (D.toHalfPlane hB).localTarget w = D.u w*dampH B (cayleyToUHP w) := by
  unfold HalfPlaneTemplate.localTarget DiskTemplate.toHalfPlane
  simp [cayleyToDisk_cayleyToUHP ((mem_unitDisk_iff w).mp hw)]

lemma DiskTemplate.damped_target_error {ψ : MonotoneWeight} (D : DiskTemplate ψ)
    {B r : ℝ} (hB : 0 < B) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖(D.toHalfPlane hB).localTarget w-D.u w‖ ≤
      Phi ψ 1 * ((1+r)/(1-r)) / B := by
  have hwd : w ∈ unitDisk := (mem_unitDisk_iff w).2 (lt_of_le_of_lt hw hr1)
  have hz : cayleyToUHP w ∈ upperHalfPlane := cayleyToUHP_im_pos ((mem_unitDisk_iff w).mp hwd)
  rw [D.toHalfPlane_target_eq hB hwd, ← mul_sub_one,norm_mul]
  have h1 := mul_le_mul (D.target_bound hwd) (dampH_sub_one_bound hB hz)
    (norm_nonneg _) (Phi_nonneg ψ (by norm_num) (by norm_num))
  refine h1.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (cayleyToUHP_norm_bound hr0 hr1 hw) hB.le)
    (Phi_nonneg ψ (by norm_num) (by norm_num))

/-- For any sequence of genuine finite disk templates with the actual local
gate and actual ring-functional growth, damping and global gluing construct
the original analytic witness. This discharges the entire manuscript §5,
including the damping choice, with §§2–4 local construction remaining. -/
theorem analytic_counterexample_of_disk_templates {ψ : MonotoneWeight}
    (hdiv : ψ.HasDivergentIntegral) (D : ℕ → DiskTemplate ψ)
    (G : ∀ j, RingGeometry ((D j).gen 0) ((D j).gen 1))
    (hout : ∀ j w, w ∈ sphere 0 ((G j).radius (2*(G j).n+1)) →
      (1/2:ℝ) ≤ ‖(D j).gen 1 w‖)
    (hlarge : ∀ j : ℕ, 100*(j:ℝ) ≤ ‖(G j).ringIntegral (D j).u‖) :
    ∃ f1 f2 tau : ℂ → ℂ, AnalyticCounterexample ψ f1 f2 tau := by
  classical
  choose m hm hmf using fun j => (G j).exists_contour_floor
    ((D j).gen_diff 0) ((D j).gen_diff 1)
  let K := Phi ψ 1
  have hK : 0 ≤ K := Phi_nonneg ψ (by norm_num) (by norm_num)
  let C := fun j => 2*((G j).n:ℝ)*(2/m j+4*K/(m j)^2)
  have hC : ∀ j, 0 ≤ C j := by intro j; dsimp [C]; have := hm j; positivity
  let r := fun j => (G j).radius (2*(G j).n+1)
  have hr0 : ∀ j, 0 ≤ r j := fun j => (G j).radius_nonneg _
  have hr1 : ∀ j, r j < 1 := fun j => (G j).outer_lt_one
  let ε := fun j => min (1/100:ℝ) (1/(C j+1))
  have hε : ∀ j, 0 < ε j := by intro j; dsimp [ε]; have := hC j; positivity
  have hε1 : ∀ j, ε j ≤ 1/100 := fun j => min_le_left _ _
  have hsmall : ∀ j, C j*ε j ≤ 1 := by
    intro j
    have h := min_le_right (1/100:ℝ) (1/(C j+1))
    change ε j ≤ _ at h
    have hh := (le_div_iff₀ (show 0 < C j+1 by linarith [hC j])).mp h
    nlinarith [hε j]
  let B := fun j => 1+K*((1+r j)/(1-r j))/ε j
  have hB : ∀ j, 0 < B j := by
    intro j
    have hnum : 0 ≤ 1+r j := by linarith [hr0 j]
    have hden : 0 < 1-r j := by linarith [hr1 j]
    have hh := div_nonneg (mul_nonneg hK (div_nonneg hnum hden.le)) (hε j).le
    dsimp [B]
    linarith
  let F := fun j => (D j).toHalfPlane (hB j)
  have hsub : ∀ j, closedBall (0:ℂ) (r j) ⊆ unitDisk := by
    intro j w hw
    exact (mem_unitDisk_iff w).mpr (lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hw) (hr1 j))
  have hrel : ∀ j (a : Fin 2) w, w ∈ closedBall 0 (r j) →
      ‖(F j).localGen a w-(D j).gen a w‖ ≤ ε j*‖(D j).gen a w‖ := by
    intro j a w hw
    rw [show (F j).localGen a w=(D j).gen a w from
      (D j).toHalfPlane_gen_eq (hB j) a (hsub j hw),sub_self,norm_zero]
    exact mul_nonneg (hε j).le (norm_nonneg _)
  have habs : ∀ j w, w ∈ closedBall 0 (r j) →
      ‖(F j).localTarget w-(D j).u w‖ ≤ ε j := by
    intro j w hw
    refine ((D j).damped_target_error (hB j) (hr0 j) (hr1 j)
      (show ‖w‖ ≤ r j by simpa [Metric.mem_closedBall,dist_zero_right] using hw)).trans ?_
    change K*((1+r j)/(1-r j))/B j ≤ ε j
    apply (div_le_iff₀ (hB j)).2
    have hh : K*((1+r j)/(1-r j)) ≤ B j * ε j := by
      dsimp [B]
      rw [add_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt (hε j))]
      linarith [hε j]
    simpa [mul_comm] using hh
  let H := fun j => (G j).transfer (hε1 j) (hrel j 0) (hrel j 1) (hout j)
  have hout' : ∀ j w, w ∈ sphere 0 ((H j).radius (2*(H j).n+1)) →
      (1/2:ℝ) ≤ ‖(F j).localGen 1 w‖ := by
    intro j w hw
    have hW : w ∈ unitDisk := hsub j (sphere_subset_closedBall hw)
    rw [show (F j).localGen 1 w=(D j).gen 1 w from (D j).toHalfPlane_gen_eq (hB j) 1 hW]
    exact hout j w hw
  have hlarge' : ∀ j : ℕ, 100*(j:ℝ)-1 ≤ ‖(H j).ringIntegral (F j).localTarget‖ := by
    intro j
    have hi := (G j).transfer_integral_bound (hε j).le (hε1 j) (hm j) hK
      (hrel j 0) (hrel j 1) (habs j) (hout j)
      ((D j).gen_diff 0) ((D j).gen_diff 1) ((F j).localGen_diff 0) ((F j).localGen_diff 1)
      ((D j).diff_u) ((F j).localTarget_diff)
      (fun z hz => (D j).gen_bound 0 hz) (fun z hz => (D j).gen_bound 1 hz)
      (fun z hz => (F j).localGen_bound 0 hz) (fun z hz => (F j).localGen_bound 1 hz)
      (fun z hz => (D j).target_bound hz) (hmf j)
    change ‖(H j).ringIntegral (F j).localTarget-(G j).ringIntegral (D j).u‖ ≤ C j*ε j at hi
    have hh := norm_sub_norm_le ((G j).ringIntegral (D j).u) ((H j).ringIntegral (F j).localTarget)
    rw [norm_sub_rev] at hh
    linarith [hlarge j,hi.trans (hsmall j)]
  exact analytic_counterexample_of_local_templates hdiv F H hout' hlarge'

end
end R427
