import R427.GlobalGluing
import Mathlib.Analysis.NormedSpace.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual upper-half-plane translations and locally uniform analytic gluing.
All functions and geometric disks are genuine; no global gluing conclusions
are included as structure hypotheses. -/
namespace R427
open Set Filter Complex Finset Topology
open scoped BigOperators

noncomputable section

def upperHalfPlane : Set ℂ := {z | 0 < z.im}
lemma isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_im

def translatedHalfDisk (M T : ℝ) : Set ℂ :=
  upperHalfPlane ∩ Metric.closedBall (T:ℂ) M

/-- Explicit inductive centers. Each increment charges every previous disk,
both directions of the requested error radii, and the new escape radius. -/
def gluingCenter (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => M 0 + 1
  | n+1 => gluingCenter M B n + M (n+1) + ((n+1:ℕ):ℝ) + 1 +
    ∑ i ∈ range (n+1), (M i + B i (n+1) + B (n+1) i)

lemma gluingCenter_mono (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j) :
    Monotone (gluingCenter M B) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [gluingCenter]
  have hsum : 0 ≤ ∑ i ∈ range (n+1), (M i+B i (n+1)+B (n+1) i) :=
    sum_nonneg (fun i hi => add_nonneg (add_nonneg (hM i) (hB i _)) (hB _ i))
  linarith [hM (n+1), (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ (n+1:ℕ))]

lemma gluingCenter_escapes (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) :
    M k + (k:ℝ) + 1 ≤ gluingCenter M B k := by
  induction k with
  | zero => simp [gluingCenter]
  | succ k ih =>
    rw [gluingCenter]
    have hsum : 0 ≤ ∑ i ∈ range (k+1), (M i+B i (k+1)+B (k+1) i) :=
      sum_nonneg (fun i hi => add_nonneg (add_nonneg (hM i) (hB i _)) (hB _ i))
    linarith [hM k,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma gluingCenter_gap (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    {i j : ℕ} (hij : i < j) :
    M i + M j + B i j + B j i + 1 ≤ gluingCenter M B j - gluingCenter M B i := by
  cases j with
  | zero => omega
  | succ j =>
    have hmono := gluingCenter_mono M B hM hB (Nat.le_of_lt_succ hij)
    have hsum : M i+B i (j+1)+B (j+1) i ≤
        ∑ l ∈ range (j+1), (M l+B l (j+1)+B (j+1) l) :=
      single_le_sum (f := fun l => M l+B l (j+1)+B (j+1) l) (fun l hl => add_nonneg (add_nonneg (hM l) (hB l _)) (hB _ l)) (mem_range.mpr hij)
    rw [gluingCenter]
    linarith [(Nat.cast_nonneg (j+1) : (0:ℝ) ≤ (j+1:ℕ))]

lemma gluingCenter_abs_gap (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    {i j : ℕ} (hij : i ≠ j) :
    M i + M j + B i j + B j i + 1 ≤ |gluingCenter M B j-gluingCenter M B i| := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hgap := gluingCenter_gap M B hM hB h
    have hn : 0 ≤ gluingCenter M B j-gluingCenter M B i := by linarith [hM i,hM j,hB i j,hB j i]
    rwa [abs_of_nonneg hn]
  · have hgap := gluingCenter_gap M B hM hB h
    have hn : gluingCenter M B j-gluingCenter M B i ≤ 0 := by linarith [hM i,hM j,hB i j,hB j i]
    rw [abs_of_nonpos hn]
    linarith

/-- The two-way inequalities are genuine norm distances, for every point of
every translated disk, not just distinguished sample points. -/
theorem gluing_foreign_distance (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    {i j : ℕ} (hij : i ≠ j) {z : ℂ}
    (hz : z ∈ translatedHalfDisk (M j) (gluingCenter M B j)) :
    B i j ≤ ‖z-(gluingCenter M B i : ℂ)‖ := by
  have hgap := gluingCenter_abs_gap M B hM hB hij
  have hrad : ‖z-(gluingCenter M B j : ℂ)‖ ≤ M j := by
    simpa [dist_eq_norm] using hz.2
  have htri : ‖(gluingCenter M B j:ℂ)-(gluingCenter M B i:ℂ)‖ ≤
      ‖z-(gluingCenter M B j:ℂ)‖+‖z-(gluingCenter M B i:ℂ)‖ := by
    calc ‖(gluingCenter M B j:ℂ)-(gluingCenter M B i:ℂ)‖ =
        ‖-(z-(gluingCenter M B j:ℂ))+(z-(gluingCenter M B i:ℂ))‖ := by ring_nf
      _ ≤ _ := by rw [← norm_neg (z-(gluingCenter M B j:ℂ))]; exact norm_add_le _ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith [hM i,hB j i]

lemma gluing_disks_disjoint (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (translatedHalfDisk (M i) (gluingCenter M B i))
      (translatedHalfDisk (M j) (gluingCenter M B j)) := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  have hgap := gluingCenter_abs_gap M B hM hB hij
  have h1 : ‖z-(gluingCenter M B i:ℂ)‖ ≤ M i := by simpa [dist_eq_norm] using hi.2
  have h2 : ‖z-(gluingCenter M B j:ℂ)‖ ≤ M j := by simpa [dist_eq_norm] using hj.2
  have htri : ‖(gluingCenter M B j:ℂ)-(gluingCenter M B i:ℂ)‖ ≤
      ‖z-(gluingCenter M B j:ℂ)‖+‖z-(gluingCenter M B i:ℂ)‖ := by
    calc ‖(gluingCenter M B j:ℂ)-(gluingCenter M B i:ℂ)‖ =
        ‖-(z-(gluingCenter M B j:ℂ))+(z-(gluingCenter M B i:ℂ))‖ := by ring_nf
      _ ≤ _ := by rw [← norm_neg (z-(gluingCenter M B j:ℂ))]; exact norm_add_le _ _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at htri
  linarith [hB i j,hB j i]

lemma gluing_disk_escape_norm (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j) {j : ℕ} {z : ℂ}
    (hz : z ∈ translatedHalfDisk (M j) (gluingCenter M B j)) :
    (j:ℝ)+1 ≤ ‖z‖ := by
  have hescape := gluingCenter_escapes M B hM hB j
  have hrad : ‖z-(gluingCenter M B j:ℂ)‖ ≤ M j := by simpa [dist_eq_norm] using hz.2
  have htri : ‖(gluingCenter M B j:ℂ)‖ ≤ ‖z-(gluingCenter M B j:ℂ)‖ + ‖z‖ := by
    calc ‖(gluingCenter M B j:ℂ)‖ = ‖-(z-(gluingCenter M B j:ℂ))+z‖ := by ring_nf
      _ ≤ _ := by rw [← norm_neg (z-(gluingCenter M B j:ℂ))]; exact norm_add_le _ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hM j,(Nat.cast_nonneg j : (0:ℝ) ≤ j)])] at htri
  linarith

lemma tailTol_pos (k : ℕ) : 0 < tailTol k := by
  unfold tailTol
  positivity

lemma tailTol_geometric (k : ℕ) : tailTol k = (1/1024:ℝ)*(1/2:ℝ)^k := by
  unfold tailTol
  rw [show (-(k + 10 : ℤ)) = (-10 : ℤ) + (-(k : ℤ)) by ring,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg, zpow_natCast]
  norm_num
  rw [one_div_pow, one_div]

lemma tailTol_summable : Summable tailTol := by
  simp only [funext tailTol_geometric]
  exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left _

lemma sum_tailTol_lt (S : Finset ℕ) : ∑ k ∈ S, tailTol k < 0.01 := by
  have h : (∑' k, tailTol k) = 1/512 := by
    simp only [funext tailTol_geometric, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)]
    norm_num
  have hh := tailTol_summable.sum_le_tsum S (fun k _ => tailTol_nonneg k)
  linarith

/-- Uniform finite contractive products need only their total displacement
from identity; no nonvanishing hypothesis is imposed on local factors. -/
lemma prod_contraction_error (S : Finset ℕ) (p : ℕ → ℂ)
    (hp : ∀ k ∈ S, ‖p k‖ ≤ 1) :
    ‖(∏ k ∈ S, p k)-1‖ ≤ ∑ k ∈ S, ‖p k-1‖ := by
  induction S using Finset.induction with
  | empty => simp
  | @insert k S hk ih =>
    rw [prod_insert hk, sum_insert hk]
    have hpk := hp k (mem_insert_self _ _)
    have hS := ih (fun j hj => hp j (mem_insert_of_mem hj))
    rw [show p k * (∏ j ∈ S, p j) - 1 =
      p k * ((∏ j ∈ S, p j)-1) + (p k-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have hmul : ‖p k‖*‖(∏ j ∈ S, p j)-1‖ ≤ ∑ j ∈ S, ‖p j-1‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hpk).trans hS
    linarith

/-- Actual local analytic templates, on the original untranslated half-plane.
Only local hypotheses are present; the global analytic and pointwise properties
will be derived. -/
structure HalfPlaneTemplate (ψ : MonotoneWeight) where
  p : Fin 2 → ℂ → ℂ
  u : ℂ → ℂ
  μ : ℝ
  μ_pos : 0 < μ
  μ_le_one : μ ≤ 1
  diff_p : ∀ a, DifferentiableOn ℂ (p a) upperHalfPlane
  diff_u : DifferentiableOn ℂ u upperHalfPlane
  p_bound : ∀ a z, z ∈ upperHalfPlane → ‖p a z‖ ≤ 1
  row_floor : ∀ z ∈ upperHalfPlane, μ ≤
    rowNorm (fun w => p 0 w / (Real.sqrt 2:ℂ)) (fun w => p 1 w / (Real.sqrt 2:ℂ)) z
  target_gate : ∀ z ∈ upperHalfPlane, ‖u z‖ ≤ (1/4:ℝ)*Phi ψ (
    rowNorm (fun w => p 0 w / (Real.sqrt 2:ℂ)) (fun w => p 1 w / (Real.sqrt 2:ℂ)) z / 2)
  far : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ upperHalfPlane, R ≤ ‖z‖ →
    (∀ a, ‖p a z-1‖ ≤ ε) ∧ ‖u z‖ ≤ ε

def HalfPlaneTemplate.row {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ) (z : ℂ) : ℝ :=
  rowNorm (fun w => F.p 0 w / (Real.sqrt 2:ℂ)) (fun w => F.p 1 w / (Real.sqrt 2:ℂ)) z

lemma translated_mem_upper {z : ℂ} (hz : z ∈ upperHalfPlane) (T : ℝ) :
    z-(T:ℂ) ∈ upperHalfPlane := by
  simpa [upperHalfPlane,Complex.sub_im] using hz

def translatedP {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (k : ℕ) (z : ℂ) : ℂ :=
  (F k).p a (z-(T k:ℂ))

def translatedU {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (F k).u (z-(T k:ℂ))

lemma translatedP_diff {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (k : ℕ) :
    DifferentiableOn ℂ (translatedP F T a k) upperHalfPlane :=
  ((F k).diff_p a).comp (differentiableOn_id.sub_const _) (fun _ hz => translated_mem_upper hz _)

lemma translatedU_diff {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (k : ℕ) :
    DifferentiableOn ℂ (translatedU F T k) upperHalfPlane :=
  (F k).diff_u.comp (differentiableOn_id.sub_const _) (fun _ hz => translated_mem_upper hz _)

/-- These are actual infinite products and sums, not existential analytic
templates with their desired conclusions encoded as conditions. -/
def gluedProduct {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (z : ℂ) : ℂ :=
  ∏' k, translatedP F T a k z

def gluedTarget {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k, translatedU F T k z

def gluedGenerator {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (z : ℂ) : ℂ :=
  gluedProduct F T a z / (Real.sqrt 2:ℂ)

/-- Every compact meets only finitely many translated half-disks. -/
lemma compact_misses_late_disks (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ j : ℕ in atTop, ∀ z ∈ K, z ∉ translatedHalfDisk (M j) (gluingCenter M B j) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hK.isBounded
  obtain ⟨N,hN⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with j hj z hz hD
  have hh := gluing_disk_escape_norm M B hM hB hD
  have hRz : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall,dist_zero_right] using hR hz
  have hj' : (N:ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem gluedProduct_converges {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    (hfar : ∀ k z, z ∈ upperHalfPlane → M k ≤ ‖z‖ →
      ∀ a, ‖(F k).p a z-1‖ ≤ tailTol k)
    (a : Fin 2) :
    TendstoLocallyUniformlyOn
      (fun N z => ∏ k ∈ range N, translatedP F (gluingCenter M B) a k z)
      (gluedProduct F (gluingCenter M B) a) atTop upperHalfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
  intro K hKU hK
  have hlate : ∀ᶠ n : ℕ in atTop, ∀ z ∈ K,
      ‖translatedP F (gluingCenter M B) a n z-1‖ ≤ tailTol n := by
    filter_upwards [compact_misses_late_disks M B hM hB hK] with k hk z hz
    have hH := hKU hz
    have hr : M k ≤ ‖z-(gluingCenter M B k:ℂ)‖ := by
      by_contra! hh
      apply hk z hz
      exact ⟨hH, by simpa [Metric.mem_closedBall,dist_eq_norm] using hh.le⟩
    exact hfar k _ (translated_mem_upper hH _) hr a
  have hcts : ∀ n, ContinuousOn
      (fun z => translatedP F (gluingCenter M B) a n z-1) K :=
    fun n => ((translatedP_diff F (gluingCenter M B) a n).continuousOn.sub continuousOn_const).mono hKU
  have hh := (Summable.hasProdUniformlyOn_nat_one_add hK tailTol_summable hlate hcts
    ).tendstoUniformlyOn_finset_range (s := K) (by simp)
  simpa [gluedProduct] using hh

theorem gluedTarget_converges {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (M : ℕ → ℝ) (B : ℕ → ℕ → ℝ)
    (hM : ∀ k, 0 ≤ M k) (hB : ∀ i j, 0 ≤ B i j)
    (hfar : ∀ k z, z ∈ upperHalfPlane → M k ≤ ‖z‖ →
      ‖(F k).u z‖ ≤ tailTol k * Phi ψ (1/2)) :
    TendstoLocallyUniformlyOn
      (fun N z => ∑ k ∈ range N, translatedU F (gluingCenter M B) k z)
      (gluedTarget F (gluingCenter M B)) atTop upperHalfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlane]
  intro K hKU hK
  apply tendstoUniformlyOn_tsum_nat_eventually (tailTol_summable.mul_right _)
  filter_upwards [compact_misses_late_disks M B hM hB hK] with k hk z hz
  have hH := hKU hz
  have hr : M k ≤ ‖z-(gluingCenter M B k:ℂ)‖ := by
    by_contra! hh
    apply hk z hz
    exact ⟨hH, by simpa [Metric.mem_closedBall,dist_eq_norm] using hh.le⟩
  exact hfar k _ (translated_mem_upper hH _) hr

theorem gluedProduct_diff {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2)
    (h : TendstoLocallyUniformlyOn
      (fun N z => ∏ k ∈ range N, translatedP F T a k z)
      (gluedProduct F T a) atTop upperHalfPlane) :
    DifferentiableOn ℂ (gluedProduct F T a) upperHalfPlane :=
  h.differentiableOn (Eventually.of_forall (fun N => DifferentiableOn.finset_prod
      (fun k _ => translatedP_diff F T a k))) isOpen_upperHalfPlane

theorem gluedTarget_diff {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ)
    (h : TendstoLocallyUniformlyOn
      (fun N z => ∑ k ∈ range N, translatedU F T k z)
      (gluedTarget F T) atTop upperHalfPlane) :
    DifferentiableOn ℂ (gluedTarget F T) upperHalfPlane := by
  apply h.differentiableOn _ isOpen_upperHalfPlane
  exact Eventually.of_forall fun N => DifferentiableOn.sum (fun k _ => translatedU_diff F T k)

/-- The two-way separations can be made simultaneously for arbitrary positive
local error requirements. The auxiliary disk radii may also be prescribed from
below (for example by containing all of the original contour preimages). -/
theorem exists_gluing_geometry {ψ : MonotoneWeight} (hdiv : ψ.HasDivergentIntegral)
    (F : ℕ → HalfPlaneTemplate ψ) (η M₀ : ℕ → ℝ)
    (hη : ∀ k, 0 < η k) :
    ∃ M : ℕ → ℝ, ∃ B : ℕ → ℕ → ℝ,
      (∀ k, 0 ≤ M k) ∧ (∀ k, M₀ k ≤ M k) ∧ (∀ i j, 0 ≤ B i j) ∧
      (∀ k z, z ∈ upperHalfPlane → M k ≤ ‖z‖ →
        (∀ a, ‖(F k).p a z-1‖ ≤ tailTol k) ∧
          ‖(F k).u z‖ ≤ tailTol k * Phi ψ (1/2)) ∧
      (∀ i j, i ≠ j → ∀ z ∈ translatedHalfDisk (M j) (gluingCenter M B j),
        (∀ a, ‖translatedP F (gluingCenter M B) a i z-1‖ ≤ tailTol i * η j) ∧
        ‖translatedU F (gluingCenter M B) i z‖ ≤
          tailTol i * min (η j) (Phi ψ ((F j).μ/2))) := by
  have hhalf := Phi_pos ψ hdiv (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1)
  have hmu : ∀ j, 0 < Phi ψ ((F j).μ/2) :=
    fun j => Phi_pos ψ hdiv (by linarith [(F j).μ_pos]) (by linarith [(F j).μ_le_one])
  have hf : ∀ k, ∃ R, 0 ≤ R ∧ ∀ z ∈ upperHalfPlane, R ≤ ‖z‖ →
      (∀ a, ‖(F k).p a z-1‖ ≤ tailTol k) ∧
        ‖(F k).u z‖ ≤ tailTol k * Phi ψ (1/2) := by
    intro k
    obtain ⟨R,hR,hfar⟩ := (F k).far
      (tailTol k * min 1 (Phi ψ (1/2)))
      (mul_pos (tailTol_pos k) (lt_min (by norm_num) hhalf))
    refine ⟨R,hR,?_⟩
    intro z hz hr
    obtain ⟨hp,hu⟩ := hfar z hz hr
    refine ⟨fun a => (hp a).trans ?_, hu.trans ?_⟩
    · simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (Phi ψ (1/2))) (tailTol_nonneg k)
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (tailTol_nonneg k)
  choose R hR hRfar using hf
  have hb : ∀ i j, ∃ b, 0 ≤ b ∧ ∀ z ∈ upperHalfPlane, b ≤ ‖z‖ →
      (∀ a, ‖(F i).p a z-1‖ ≤ tailTol i * η j) ∧
      ‖(F i).u z‖ ≤ tailTol i * min (η j) (Phi ψ ((F j).μ/2)) := by
    intro i j
    obtain ⟨r,hr,hfar⟩ := (F i).far
      (tailTol i * min (η j) (Phi ψ ((F j).μ/2)))
      (mul_pos (tailTol_pos i) (lt_min (hη j) (hmu j)))
    refine ⟨r,hr,?_⟩
    intro z hz hzR
    obtain ⟨hp,hu⟩ := hfar z hz hzR
    exact ⟨fun a => (hp a).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (tailTol_nonneg i)),hu⟩
  choose B hB hBfar using hb
  let M := fun k => max (R k) (M₀ k)
  have hM : ∀ k, 0 ≤ M k := fun k => (hR k).trans (le_max_left _ _)
  refine ⟨M,B,hM,fun k => le_max_right _ _,hB,?_,?_⟩
  · exact fun k z hz h => hRfar k z hz ((le_max_left _ _).trans h)
  · intro i j hij z hz
    have hr := gluing_foreign_distance M B hM hB hij hz
    exact hBfar i j _ (translated_mem_upper hz.1 _) hr

/-- Real normalized row lengths for two contractive coefficients. -/
lemma scaled_pair_row_sq (f g : ℂ → ℂ) (z : ℂ) :
    rowNorm (fun w => f w/(Real.sqrt 2:ℂ))
      (fun w => g w/(Real.sqrt 2:ℂ)) z ^ 2 =
    (‖f z‖^2+‖g z‖^2)/2 := by
  rw [rowNorm_sq]
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg (2:ℝ)), div_pow, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

lemma scaled_pair_row_le_one (f g : ℂ → ℂ) (z : ℂ)
    (hf : ‖f z‖ ≤ 1) (hg : ‖g z‖ ≤ 1) :
    rowNorm (fun w => f w/(Real.sqrt 2:ℂ))
      (fun w => g w/(Real.sqrt 2:ℂ)) z ≤ 1 := by
  have hsq := scaled_pair_row_sq f g z
  nlinarith [norm_nonneg (f z),norm_nonneg (g z),
    rowNorm_nonneg (fun w => f w/(Real.sqrt 2:ℂ)) (fun w => g w/(Real.sqrt 2:ℂ)) z]

lemma scaled_pair_row_ge (f g F G : ℂ → ℂ) (z : ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hf : c * ‖F z‖ ≤ ‖f z‖) (hg : c * ‖G z‖ ≤ ‖g z‖) :
    c * rowNorm (fun w => F w/(Real.sqrt 2:ℂ))
      (fun w => G w/(Real.sqrt 2:ℂ)) z ≤
    rowNorm (fun w => f w/(Real.sqrt 2:ℂ))
      (fun w => g w/(Real.sqrt 2:ℂ)) z := by
  have hf0 := mul_nonneg hc (norm_nonneg (F z))
  have hg0 := mul_nonneg hc (norm_nonneg (G z))
  have hf2 : (c * ‖F z‖)^2 ≤ ‖f z‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (add_nonneg hf0 (norm_nonneg (f z)))]
  have hg2 : (c * ‖G z‖)^2 ≤ ‖g z‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (add_nonneg hg0 (norm_nonneg (g z)))]
  have h1 := scaled_pair_row_sq f g z
  have h2 := scaled_pair_row_sq F G z
  have h := mul_le_mul_of_nonneg_left (le_of_eq h2) (sq_nonneg c)
  have h' : (c * rowNorm (fun w => F w/(Real.sqrt 2:ℂ))
      (fun w => G w/(Real.sqrt 2:ℂ)) z)^2 ≤
      rowNorm (fun w => f w/(Real.sqrt 2:ℂ))
        (fun w => g w/(Real.sqrt 2:ℂ)) z ^ 2 := by
    calc _ = c^2 * ((‖F z‖^2+‖G z‖^2)/2) := by rw [mul_pow,h2]
      _ ≤ (‖f z‖^2+‖g z‖^2)/2 := by nlinarith only [hf2,hg2]
      _ = _ := h1.symm
  have hn := rowNorm_nonneg (fun w => f w/(Real.sqrt 2:ℂ)) (fun w => g w/(Real.sqrt 2:ℂ)) z
  have hnn := mul_nonneg hc (rowNorm_nonneg (fun w => F w/(Real.sqrt 2:ℂ)) (fun w => G w/(Real.sqrt 2:ℂ)) z)
  nlinarith [mul_nonneg hn hnn]

/-- Absolute values of all full product generators are at most one, including
possible zeros of finitely many local factors. -/
lemma gluedProduct_bound {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (z : ℂ) (hz : z ∈ upperHalfPlane)
    (h : Tendsto (fun N : ℕ => ∏ k ∈ range N, translatedP F T a k z)
      atTop (𝓝 (gluedProduct F T a z))) :
    ‖gluedProduct F T a z‖ ≤ 1 := by
  apply le_of_tendsto h.norm
  exact Eventually.of_forall fun N => by
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => (F k).p_bound a _ (translated_mem_upper hz _))

/-- Global product and target errors outside all bad disks. -/
theorem glued_outside_estimates {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ) (hz : z ∈ upperHalfPlane)
    (hp : ∀ a k, ‖translatedP F T a k z-1‖ ≤ tailTol k)
    (hu : ∀ k, ‖translatedU F T k z‖ ≤ tailTol k * Phi ψ (1/2))
    (hlimP : ∀ a, Tendsto (fun N : ℕ => ∏ k ∈ range N, translatedP F T a k z)
      atTop (𝓝 (gluedProduct F T a z)))
    (hlimU : Tendsto (fun N : ℕ => ∑ k ∈ range N, translatedU F T k z)
      atTop (𝓝 (gluedTarget F T z))) :
    (∀ a, ‖gluedProduct F T a z-1‖ ≤ 0.01) ∧
    ‖gluedTarget F T z‖ ≤ 0.01 * Phi ψ (1/2) := by
  constructor
  · intro a
    apply le_of_tendsto ((hlimP a).sub tendsto_const_nhds).norm
    exact Eventually.of_forall fun N =>
      (prod_contraction_error (range N) (fun k => translatedP F T a k z)
        (fun k _ => (F k).p_bound a _ (translated_mem_upper hz _))).trans
          ((sum_le_sum (fun k _ => hp a k)).trans (le_of_lt (sum_tailTol_lt _)))
  · apply le_of_tendsto hlimU.norm
    exact Eventually.of_forall fun N => by
      refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => hu k)).trans ?_)
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt (sum_tailTol_lt _))
        (Phi_nonneg ψ (by norm_num) (by norm_num))

/-- Inside a specified disk, compare the full analytic product and sum with
their actual local factors through finite erasure and genuine pointwise limits. -/
theorem glued_inside_estimates {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ) (hz : z ∈ upperHalfPlane) (j : ℕ) (η : ℝ)
    (hη : 0 ≤ η)
    (hp : ∀ a k, k ≠ j → ‖translatedP F T a k z-1‖ ≤ tailTol k * η)
    (hu : ∀ k, k ≠ j → ‖translatedU F T k z‖ ≤
      tailTol k * min η (Phi ψ ((F j).μ/2)))
    (hlimP : ∀ a, Tendsto (fun N : ℕ => ∏ k ∈ range N, translatedP F T a k z)
      atTop (𝓝 (gluedProduct F T a z)))
    (hlimU : Tendsto (fun N : ℕ => ∑ k ∈ range N, translatedU F T k z)
      atTop (𝓝 (gluedTarget F T z))) :
    (∀ a, ‖gluedProduct F T a z - translatedP F T a j z‖ ≤
      ‖translatedP F T a j z‖ * (0.01 * η)) ∧
    ‖gluedTarget F T z-translatedU F T j z‖ ≤
      0.01 * min η (Phi ψ ((F j).μ/2)) := by
  constructor
  · intro a
    apply le_of_tendsto ((hlimP a).sub tendsto_const_nhds).norm
    filter_upwards [eventually_gt_atTop j] with N hN
    let p := fun k => translatedP F T a k z
    have hj : j ∈ range N := mem_range.mpr hN
    have h1 : ‖(∏ k ∈ (range N).erase j, p k)-1‖ ≤ 0.01*η := by
      refine (prod_contraction_error _ p
        (fun k _ => (F k).p_bound a _ (translated_mem_upper hz _))).trans ?_
      refine (sum_le_sum (fun k hk => hp a k (ne_of_mem_erase hk))).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (le_of_lt (sum_tailTol_lt _)) hη
    change ‖(∏ k ∈ range N,p k)-p j‖ ≤ _
    rw [← mul_prod_erase (range N) p hj, ← mul_sub_one, norm_mul]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · apply le_of_tendsto (hlimU.sub tendsto_const_nhds).norm
    filter_upwards [eventually_gt_atTop j] with N hN
    let u := fun k => translatedU F T k z
    have hj : j ∈ range N := mem_range.mpr hN
    change ‖(∑ k ∈ range N, u k)-u j‖ ≤ _
    rw [← sum_erase_add (range N) u hj,add_sub_cancel_right]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun k hk => hu k (ne_of_mem_erase hk))).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (le_of_lt (sum_tailTol_lt _)) (le_min hη
      (Phi_nonneg ψ (by linarith [(F j).μ_pos]) (by linarith [(F j).μ_le_one])))

lemma translatedP_bound {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (j : ℕ) {z : ℂ} (hz : z ∈ upperHalfPlane) :
    ‖translatedP F T a j z‖ ≤ 1 :=
  (F j).p_bound a _ (translated_mem_upper hz _)

lemma gluedGenerator_diff {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (a : Fin 2) (h : DifferentiableOn ℂ (gluedProduct F T a) upperHalfPlane) :
    DifferentiableOn ℂ (gluedGenerator F T a) upperHalfPlane :=
  h.div_const _

lemma glued_row_norm_le_one {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ) (h : ∀ a, ‖gluedProduct F T a z‖ ≤ 1) :
    rowNorm (gluedGenerator F T 0) (gluedGenerator F T 1) z ≤ 1 :=
  scaled_pair_row_le_one _ _ _ (h 0) (h 1)

lemma translated_local_row {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (j : ℕ) (z : ℂ) :
    rowNorm (fun w => translatedP F T 0 j w/(Real.sqrt 2:ℂ))
      (fun w => translatedP F T 1 j w/(Real.sqrt 2:ℂ)) z =
    (F j).row (z-(T j:ℂ)) := rfl

lemma glued_outside_row_floor {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ)
    (h : ∀ a, ‖gluedProduct F T a z-1‖ ≤ 0.01) :
    0.99 ≤ rowNorm (gluedGenerator F T 0) (gluedGenerator F T 1) z := by
  have hh : ∀ a, (0.99:ℝ) ≤ ‖gluedProduct F T a z‖ := fun a => by
    have ht : (1:ℝ) ≤ ‖gluedProduct F T a z‖ + ‖gluedProduct F T a z-1‖ := by
      calc (1:ℝ) = ‖(gluedProduct F T a z)-(gluedProduct F T a z-1)‖ := by ring_nf; simp
        _ ≤ _ := norm_sub_le _ _
    linarith [h a]
  have hs := scaled_pair_row_sq (gluedProduct F T 0) (gluedProduct F T 1) z
  have hp0 := hh 0
  have hp1 := hh 1
  have hrow0 := rowNorm_nonneg (gluedGenerator F T 0) (gluedGenerator F T 1) z
  change rowNorm (gluedGenerator F T 0) (gluedGenerator F T 1) z ^ 2 =
    _ at hs
  nlinarith [norm_nonneg (gluedProduct F T 0 z), norm_nonneg (gluedProduct F T 1 z)]

lemma glued_inside_row_floor {ψ : MonotoneWeight} (F : ℕ → HalfPlaneTemplate ψ)
    (T : ℕ → ℝ) (z : ℂ) (j : ℕ) (η : ℝ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (h : ∀ a, ‖gluedProduct F T a z-translatedP F T a j z‖ ≤
      ‖translatedP F T a j z‖ * (0.01 * η)) :
    (0.99:ℝ) * (F j).row (z-(T j:ℂ)) ≤
      rowNorm (gluedGenerator F T 0) (gluedGenerator F T 1) z := by
  rw [← translated_local_row F T j z]
  have hh : ∀ a, (0.99:ℝ) * ‖translatedP F T a j z‖ ≤ ‖gluedProduct F T a z‖ := by
    intro a
    have htri : ‖translatedP F T a j z‖ ≤ ‖gluedProduct F T a z‖ +
        ‖gluedProduct F T a z-translatedP F T a j z‖ := by
      calc ‖translatedP F T a j z‖ =
        ‖gluedProduct F T a z-(gluedProduct F T a z-translatedP F T a j z)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hmul : ‖translatedP F T a j z‖*(0.01*η) ≤
        ‖translatedP F T a j z‖*0.01 :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    linarith [h a]
  exact scaled_pair_row_ge _ _ _ _ _ _ (by norm_num) (hh 0) (hh 1)

/-- Actual half-plane construction: local analytic templates give one
globally analytic row with the full pointwise gate, no common zero, and
local contour-compatible uniform errors on each disk. No global analytic
gate nor local-to-global estimates are supplied as hypotheses. -/
theorem actual_upper_half_plane_gluing {ψ : MonotoneWeight} (hdiv : ψ.HasDivergentIntegral)
    (F : ℕ → HalfPlaneTemplate ψ) (η M₀ : ℕ → ℝ)
    (hη : ∀ j, 0 < η j) (hη1 : ∀ j, η j ≤ 1) :
    ∃ M : ℕ → ℝ, ∃ B : ℕ → ℕ → ℝ,
      (∀ j, 0 ≤ M j) ∧ (∀ j, M₀ j ≤ M j) ∧ (∀ i j, 0 ≤ B i j) ∧
      (∀ a, DifferentiableOn ℂ (gluedGenerator F (gluingCenter M B) a) upperHalfPlane) ∧
      DifferentiableOn ℂ (gluedTarget F (gluingCenter M B)) upperHalfPlane ∧
      (∀ z ∈ upperHalfPlane,
        let r := rowNorm (gluedGenerator F (gluingCenter M B) 0)
          (gluedGenerator F (gluingCenter M B) 1) z
        0 < r ∧ r ≤ 1 ∧ ‖gluedTarget F (gluingCenter M B) z‖ ≤ Phi ψ r) ∧
      (∀ j z, z ∈ translatedHalfDisk (M j) (gluingCenter M B j) →
        (∀ a, ‖gluedProduct F (gluingCenter M B) a z -
            translatedP F (gluingCenter M B) a j z‖ ≤
          ‖translatedP F (gluingCenter M B) a j z‖*(0.01*η j)) ∧
        ‖gluedTarget F (gluingCenter M B) z -
            translatedU F (gluingCenter M B) j z‖ ≤
          0.01 * min (η j) (Phi ψ ((F j).μ/2))) := by
  obtain ⟨M,B,hM,hM₀,hB,hfar,hforeign⟩ := exists_gluing_geometry hdiv F η M₀ hη
  let T := gluingCenter M B
  have hlimP := fun a => gluedProduct_converges F M B hM hB
    (fun k z hz hr => (hfar k z hz hr).1) a
  have hlimU := gluedTarget_converges F M B hM hB (fun k z hz hr => (hfar k z hz hr).2)
  -- Actual uniform local error, obtained before the size gate.
  have herr : ∀ j z, z ∈ translatedHalfDisk (M j) (T j) →
      (∀ a, ‖gluedProduct F T a z-translatedP F T a j z‖ ≤
        ‖translatedP F T a j z‖*(0.01*η j)) ∧
      ‖gluedTarget F T z-translatedU F T j z‖ ≤
        0.01*min (η j) (Phi ψ ((F j).μ/2)) := by
    intro j z hz
    exact glued_inside_estimates F T z hz.1 j (η j) (hη j).le
      (fun a k hk => (hforeign k j hk z hz).1 a)
      (fun k hk => (hforeign k j hk z hz).2)
      (fun a => (hlimP a).tendsto_at hz.1) (hlimU.tendsto_at hz.1)
  refine ⟨M,B,hM,hM₀,hB,fun a => gluedGenerator_diff F T a
    (gluedProduct_diff F T a (hlimP a)),gluedTarget_diff F T hlimU,?_,herr⟩
  intro z hz
  let r := rowNorm (gluedGenerator F T 0) (gluedGenerator F T 1) z
  have hr1 : r ≤ 1 := glued_row_norm_le_one F T z
    (fun a => gluedProduct_bound F T a z hz ((hlimP a).tendsto_at hz))
  by_cases hi : ∃ j, z ∈ translatedHalfDisk (M j) (T j)
  · obtain ⟨j,hj⟩ := hi
    have he := herr j z hj
    let s := (F j).row (z-(T j:ℂ))
    have hsμ : (F j).μ ≤ s := (F j).row_floor _ (translated_mem_upper hz _)
    have hs1 : s ≤ 1 :=
      scaled_pair_row_le_one _ _ _
        ((F j).p_bound 0 _ (translated_mem_upper hz _))
        ((F j).p_bound 1 _ (translated_mem_upper hz _))
    have hr0 : 0.99 * s ≤ r := glued_inside_row_floor F T z j (η j) (hη j).le (hη1 j) he.1
    have hrp : 0 < r := by nlinarith [(F j).μ_pos]
    have hloc : ‖translatedU F T j z‖ ≤ (1/4:ℝ)*Phi ψ (s/2) :=
      (F j).target_gate _ (translated_mem_upper hz _)
    have hf : ‖gluedTarget F T z - translatedU F T j z‖ ≤
        (1/4:ℝ)*Phi ψ ((F j).μ/2) := by
      have hPhi0 := Phi_nonneg ψ (show 0 ≤ (F j).μ/2 by linarith [(F j).μ_pos])
        (show (F j).μ/2 ≤ 1 by linarith [(F j).μ_le_one])
      have hmin := min_le_right (η j) (Phi ψ ((F j).μ/2))
      linarith [he.2]
    have hnorm : ‖gluedTarget F T z‖ ≤ ‖translatedU F T j z‖ +
        ‖gluedTarget F T z-translatedU F T j z‖ := by
      calc ‖gluedTarget F T z‖ =
        ‖translatedU F T j z+(gluedTarget F T z-translatedU F T j z)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    exact ⟨hrp,hr1,hnorm.trans (global_pointwise_inside ψ
      (F j).μ_pos.le hsμ hs1 hr0 hr1 hloc hf)⟩
  · have ho := fun k => not_exists.mp hi k
    have hr : ∀ k, M k ≤ ‖z-(T k:ℂ)‖ := by
      intro k
      by_contra! hh
      exact ho k ⟨hz,by simpa [Metric.mem_closedBall,dist_eq_norm] using hh.le⟩
    have he := glued_outside_estimates F T z hz
      (fun a k => (hfar k _ (translated_mem_upper hz _) (hr k)).1 a)
      (fun k => (hfar k _ (translated_mem_upper hz _) (hr k)).2)
      (fun a => (hlimP a).tendsto_at hz) (hlimU.tendsto_at hz)
    have hr0 : 0.99 ≤ r := glued_outside_row_floor F T z he.1
    exact ⟨by linarith, hr1, global_pointwise_outside ψ hr0 hr1 he.2⟩

lemma cayleyToDisk_diff : DifferentiableOn ℂ cayleyToDisk upperHalfPlane := by
  exact (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _)
    (fun z hz => cayleyToDisk_denom_ne_zero hz.le)

lemma cayleyToUHP_diff : DifferentiableOn ℂ cayleyToUHP unitDisk := by
  exact ((differentiableOn_const Complex.I).mul (differentiableOn_id.const_add _)).div
    ((differentiableOn_const (1:ℂ)).sub differentiableOn_id)
    (fun z hz => cayleyToUHP_denom_ne_zero ((mem_unitDisk_iff z).mp hz))

lemma translated_cayley_maps (T : ℝ) :
    MapsTo (fun w => (T:ℂ)+cayleyToUHP w) unitDisk upperHalfPlane := by
  intro w hw
  have h := cayleyToUHP_im_pos ((mem_unitDisk_iff w).mp hw)
  simpa [upperHalfPlane] using h

lemma translated_cayley_diff (T : ℝ) :
    DifferentiableOn ℂ (fun w => (T:ℂ)+cayleyToUHP w) unitDisk :=
  cayleyToUHP_diff.const_add _

lemma cayleyToDisk_maps : MapsTo cayleyToDisk upperHalfPlane unitDisk :=
  fun z hz => (mem_unitDisk_iff _).mpr (cayleyToDisk_norm_lt_one hz)

lemma cayleyToUHP_norm_bound {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖cayleyToUHP z‖ ≤ (1+r)/(1-r) := by
  have hden : 1-r ≤ ‖1-z‖ := by
    have hh := norm_sub_norm_le (1:ℂ) z
    simp only [norm_one] at hh
    linarith
  have hnum : ‖Complex.I * (1+z)‖ ≤ 1+r := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans (by simp only [norm_one]; linarith)
  unfold cayleyToUHP
  rw [norm_div]
  apply div_le_div₀ (by positivity) hnum (by linarith) hden

/-- Two relative perturbations and one absolute target perturbation control the
actual quotient integrand, with a quantitative denominator floor. -/
lemma quotient_perturb_bound {a b t A B T : ℂ} {m K ε : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (he0 : 0 ≤ ε) (he1 : ε ≤ 1/100)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hab : m ≤ ‖a*b‖) (ht : ‖t‖ ≤ K)
    (hda : ‖A-a‖ ≤ ε * ‖a‖) (hdb : ‖B-b‖ ≤ ε * ‖b‖)
    (hdt : ‖T-t‖ ≤ ε) :
    ‖T/(A*B)-t/(a*b)‖ ≤ (2/m+4*K/m^2)*ε := by
  have hAl : (99/100:ℝ)*‖a‖ ≤ ‖A‖ := by
    have h := norm_sub_norm_le a A
    rw [norm_sub_rev a A] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (norm_nonneg a)]
  have hBl : (99/100:ℝ)*‖b‖ ≤ ‖B‖ := by
    have h := norm_sub_norm_le b B
    rw [norm_sub_rev b B] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (norm_nonneg b)]
  have hAb : m/2 ≤ ‖A*B‖ := by
    rw [norm_mul] at *
    have hmul := mul_le_mul hAl hBl (by positivity) (norm_nonneg A)
    nlinarith only [hmul,hab,mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have hAN : A*B ≠ 0 := by
    apply norm_pos_iff.mp
    linarith
  have han : a*b ≠ 0 := by
    apply norm_pos_iff.mp
    linarith
  have hdprod : ‖A*B-a*b‖ ≤ 2*ε := by
    rw [show A*B-a*b=(A-a)*B+a*(B-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h1 := mul_le_mul_of_nonneg_right hda (norm_nonneg B)
    have h2 := mul_le_mul_of_nonneg_left hdb (norm_nonneg a)
    have h3 := mul_le_mul ha hB (norm_nonneg B) (by norm_num)
    have h4 := mul_le_mul ha hb (norm_nonneg b) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left h3 he0
    have h6 := mul_le_mul_of_nonneg_left h4 he0
    nlinarith only [h1,h2,h5,h6]
  have heq : T/(A*B)-t/(a*b) = (T-t)/(A*B)+(t*(a*b-A*B))/(A*B*(a*b)) := by
    field_simp [hAN,han] <;> ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul t _,norm_mul (A*B) _,norm_sub_rev (a*b) (A*B)]
  have h1 : ‖T-t‖/‖A*B‖ ≤ ε/(m/2) :=
    div_le_div₀ he0 hdt (by positivity) hAb
  have hden : m/2*m ≤ ‖A*B‖*‖a*b‖ :=
    mul_le_mul hAb hab hm.le (norm_nonneg _)
  have hnum : ‖t‖*‖A*B-a*b‖ ≤ K*(2*ε) :=
    mul_le_mul ht hdprod (norm_nonneg _) hK
  have h2 := div_le_div₀ (mul_nonneg hK (by positivity)) hnum
    (show 0 < m/2*m by positivity) hden
  calc _ ≤ ε/(m/2) + K*(2*ε)/(m/2*m) := add_le_add h1 h2
    _ = _ := by ring

lemma relative_nonzero {a A : ℂ} {ε : ℝ} (he : ε < 1)
    (ha : a ≠ 0) (h : ‖A-a‖ ≤ ε * ‖a‖) : A ≠ 0 := by
  intro hA
  rw [hA,zero_sub,norm_neg] at h
  nlinarith [mul_pos (sub_pos.mpr he) (norm_pos_iff.mpr ha)]

lemma relative_norm_lower {a A : ℂ} {ε : ℝ}
    (h : ‖A-a‖ ≤ ε*‖a‖) : (1-ε)*‖a‖ ≤ ‖A‖ := by
  have h' := norm_sub_norm_le a A
  rw [norm_sub_rev a A] at h'
  linarith

/-- Geometry is stable under relative errors on the entire closed original
contour disk; no zero multiplicity assertion or approximate sample condition. -/
def RingGeometry.transfer {f1 f2 F1 F2 : ℂ → ℂ}
    (G : RingGeometry f1 f2) {ε : ℝ} (hε : ε ≤ 1/100)
    (h1 : ∀ z ∈ Metric.closedBall (0:ℂ) (G.radius (2*G.n+1)),
      ‖F1 z-f1 z‖ ≤ ε*‖f1 z‖)
    (h2 : ∀ z ∈ Metric.closedBall (0:ℂ) (G.radius (2*G.n+1)),
      ‖F2 z-f2 z‖ ≤ ε*‖f2 z‖)
    (hout : ∀ z ∈ Metric.sphere 0 (G.radius (2*G.n+1)), (1/2:ℝ) ≤ ‖f2 z‖) :
    RingGeometry F1 F2 where
  n := G.n
  radius := G.radius
  radius_zero := G.radius_zero
  radius_mono := G.radius_mono
  radius_pos := G.radius_pos
  outer_lt_one := G.outer_lt_one
  f1_ring_nonzero := by
    intro j hj z hz
    apply relative_nonzero (by linarith : ε < 1) (G.f1_ring_nonzero j hj z hz)
    apply h1
    exact Metric.closedBall_subset_closedBall (G.radius_mono (by omega)) hz.1
  f2_gap_nonzero := by
    intro j hj z hz
    apply relative_nonzero (by linarith : ε < 1) (G.f2_gap_nonzero j hj z hz)
    apply h2
    exact Metric.closedBall_subset_closedBall (G.radius_mono (by omega)) hz.1
  outer_lower := by
    intro z hz
    have h := relative_norm_lower (h2 z (Metric.sphere_subset_closedBall hz))
    have h' := hout z hz
    nlinarith [mul_nonneg (sub_nonneg.mpr hε) (norm_nonneg (f2 z))]

lemma RingGeometry.ring_contour_nonzero {f1 f2 : ℂ → ℂ}
    (G : RingGeometry f1 f2) (j : ℕ) (hj : j < G.n) (b : Bool)
    {z : ℂ} (hz : z ∈ Metric.sphere 0 (G.radius (2*j+if b then 2 else 1))) :
    f1 z*f2 z ≠ 0 := by
  cases b
  · have hz' : z ∈ Metric.sphere 0 (G.radius (2*j+1)) := hz
    exact mul_ne_zero
      (G.f1_ring_nonzero j hj z (sphere_subset_closedAnnulus_left (G.radius_mono (by omega)) hz'))
      (G.f2_gap_nonzero j (by omega) z (sphere_subset_closedAnnulus_right (G.radius_mono (by omega)) hz'))
  · have hz' : z ∈ Metric.sphere 0 (G.radius (2*j+2)) := hz
    apply mul_ne_zero
      (G.f1_ring_nonzero j hj z (sphere_subset_closedAnnulus_right (G.radius_mono (by omega)) hz'))
    apply G.f2_gap_nonzero (j+1) (by omega) z
    rw [show 2*(j+1)=2*j+2 by omega]
    exact sphere_subset_closedAnnulus_left (G.radius_mono (by omega)) hz'

lemma RingGeometry.exists_contour_floor {f1 f2 : ℂ → ℂ}
    (G : RingGeometry f1 f2) (h1 : DifferentiableOn ℂ f1 unitDisk)
    (h2 : DifferentiableOn ℂ f2 unitDisk) :
    ∃ m : ℝ, 0 < m ∧ ∀ j < G.n, ∀ b : Bool,
      ∀ z ∈ Metric.sphere 0 (G.radius (2*j+if b then 2 else 1)), m ≤ ‖f1 z*f2 z‖ := by
  have hc : ∀ j : Fin G.n, ∀ b : Bool, ∃ m : ℝ, 0 < m ∧
      ∀ z ∈ Metric.sphere 0 (G.radius (2*(j:ℕ)+if b then 2 else 1)), m ≤ ‖f1 z*f2 z‖ := by
    intro j b
    let k := 2*(j:ℕ)+if b then 2 else 1
    have hk : k ≤ 2*G.n+1 := by cases b <;> dsimp [k] <;> omega
    have hs : Metric.sphere (0:ℂ) (G.radius k) ⊆ unitDisk := by
      intro z hz
      apply (mem_unitDisk_iff z).2
      have hnorm : ‖z‖ = G.radius k := by simpa [Metric.mem_sphere,dist_zero_right] using hz
      rw [hnorm]
      exact G.radius_lt_one hk
    have hne : (Metric.sphere (0:ℂ) (G.radius k)).Nonempty := by
      refine ⟨(G.radius k:ℂ),?_⟩
      simp [Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (G.radius_nonneg k)]
    obtain ⟨x,hx,hxmin⟩ := (isCompact_sphere (0:ℂ) (G.radius k)).exists_isMinOn hne
      ((h1.continuousOn.mul h2.continuousOn).norm.mono hs)
    exact ⟨‖f1 x*f2 x‖,norm_pos_iff.mpr (G.ring_contour_nonzero j j.isLt b hx),fun z hz => hxmin hz⟩
  choose m hm hfloor using hc
  let v : Fin G.n × Bool → ℝ := fun x => m x.1 x.2
  let S : Finset ℝ := insert 1 (univ.image v)
  have hS : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  let d := S.min' hS
  have hd : 0 < d := by
    have hmem := Finset.min'_mem S hS
    rcases mem_insert.mp hmem with h | h
    · change d = 1 at h
      linarith
    · obtain ⟨x,_,he⟩ := mem_image.mp h
      change v x = d at he
      rw [← he]
      exact hm x.1 x.2
  refine ⟨d,hd,?_⟩
  intro j hj b z hz
  let x : Fin G.n × Bool := (⟨j,hj⟩,b)
  have hx : v x ∈ S := mem_insert_of_mem (mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  exact (Finset.min'_le S _ hx).trans (hfloor x.1 x.2 z hz)

lemma normalizedCircle_diff_bound {f g : ℂ → ℂ} {r C : ℝ}
    (hr : 0 ≤ r)
    (hf : ContinuousOn f (Metric.sphere 0 r))
    (hg : ContinuousOn g (Metric.sphere 0 r))
    (h : ∀ z ∈ Metric.sphere 0 r, ‖f z-g z‖ ≤ C) :
    ‖normalizedCircle r f-normalizedCircle r g‖ ≤ r*C := by
  unfold normalizedCircle
  rw [← smul_sub, ← circleIntegral.integral_sub (hf.circleIntegrable hr) (hg.circleIntegrable hr)]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr h

/-- Actual finite contour functional changes by at most its number of rings
times the two circle errors, under the stated relative perturbations. -/
theorem RingGeometry.transfer_integral_bound {f1 f2 F1 F2 tau Tau : ℂ → ℂ}
    (G : RingGeometry f1 f2) {ε m K : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/100) (hm : 0 < m) (hK : 0 ≤ K)
    (h1 : ∀ z ∈ Metric.closedBall (0:ℂ) (G.radius (2*G.n+1)),
      ‖F1 z-f1 z‖ ≤ ε*‖f1 z‖)
    (h2 : ∀ z ∈ Metric.closedBall (0:ℂ) (G.radius (2*G.n+1)),
      ‖F2 z-f2 z‖ ≤ ε*‖f2 z‖)
    (ht : ∀ z ∈ Metric.closedBall (0:ℂ) (G.radius (2*G.n+1)), ‖Tau z-tau z‖ ≤ ε)
    (hout : ∀ z ∈ Metric.sphere 0 (G.radius (2*G.n+1)), (1/2:ℝ) ≤ ‖f2 z‖)
    (hd1 : DifferentiableOn ℂ f1 unitDisk) (hd2 : DifferentiableOn ℂ f2 unitDisk)
    (hD1 : DifferentiableOn ℂ F1 unitDisk) (hD2 : DifferentiableOn ℂ F2 unitDisk)
    (hdt : DifferentiableOn ℂ tau unitDisk) (hDt : DifferentiableOn ℂ Tau unitDisk)
    (hf1 : ∀ z ∈ unitDisk, ‖f1 z‖ ≤ 1) (hf2 : ∀ z ∈ unitDisk, ‖f2 z‖ ≤ 1)
    (hF1 : ∀ z ∈ unitDisk, ‖F1 z‖ ≤ 1) (hF2 : ∀ z ∈ unitDisk, ‖F2 z‖ ≤ 1)
    (htau : ∀ z ∈ unitDisk, ‖tau z‖ ≤ K)
    (hfloor : ∀ j < G.n, ∀ b : Bool,
      ∀ z ∈ Metric.sphere 0 (G.radius (2*j+if b then 2 else 1)), m ≤ ‖f1 z*f2 z‖) :
    ‖(G.transfer hε h1 h2 hout).ringIntegral Tau - G.ringIntegral tau‖ ≤
      2*(G.n:ℝ)*(2/m+4*K/m^2)*ε := by
  let C := (2/m+4*K/m^2)*ε
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : ∀ j < G.n, ∀ b : Bool,
      ‖normalizedCircle (G.radius (2*j+if b then 2 else 1)) (fun z => Tau z/(F1 z*F2 z)) -
        normalizedCircle (G.radius (2*j+if b then 2 else 1)) (fun z => tau z/(f1 z*f2 z))‖ ≤ C := by
    intro j hj b
    let k := 2*j+if b then 2 else 1
    have hk : k ≤ 2*G.n+1 := by cases b <;> dsimp [k] <;> omega
    have hs : Metric.sphere (0:ℂ) (G.radius k) ⊆
        Metric.closedBall 0 (G.radius (2*G.n+1)) :=
      Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (G.radius_mono hk))
    have hD : Metric.sphere (0:ℂ) (G.radius k) ⊆ unitDisk := by
      intro z hz
      apply (mem_unitDisk_iff z).2
      have hnorm : ‖z‖ = G.radius k := by simpa [Metric.mem_sphere,dist_zero_right] using hz
      rw [hnorm]; exact G.radius_lt_one hk
    have hnz : ∀ z ∈ Metric.sphere 0 (G.radius k), f1 z*f2 z ≠ 0 :=
      fun z hz => G.ring_contour_nonzero j hj b hz
    have hNz : ∀ z ∈ Metric.sphere 0 (G.radius k), F1 z*F2 z ≠ 0 :=
      fun z hz => (G.transfer hε h1 h2 hout).ring_contour_nonzero j hj b hz
    have hcont1 := (hDt.continuousOn.mono hD).div
      ((hD1.continuousOn.mul hD2.continuousOn).mono hD) hNz
    have hcont2 := (hdt.continuousOn.mono hD).div
      ((hd1.continuousOn.mul hd2.continuousOn).mono hD) hnz
    exact (normalizedCircle_diff_bound (G.radius_nonneg k) hcont1 hcont2
      (fun z hz => quotient_perturb_bound hm hK hε0 hε
        (hf1 z (hD hz)) (hf2 z (hD hz)) (hF1 z (hD hz)) (hF2 z (hD hz))
        (hfloor j hj b z hz) (htau z (hD hz)) (h1 z (hs hz)) (h2 z (hs hz)) (ht z (hs hz))
      )).trans (mul_le_of_le_one_left hC (G.radius_lt_one hk).le)
  unfold RingGeometry.ringIntegral
  simp only [RingGeometry.transfer]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range G.n, (2*C) := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro j hj
      have hleft := hc j (mem_range.mp hj) false
      have hright := hc j (mem_range.mp hj) true
      simp only [Bool.false_eq_true, if_false] at hleft
      simp only [if_true] at hright
      rw [show (normalizedCircle (G.radius (2*j+2)) (fun z => Tau z/(F1 z*F2 z)) -
            normalizedCircle (G.radius (2*j+1)) (fun z => Tau z/(F1 z*F2 z))) -
          (normalizedCircle (G.radius (2*j+2)) (fun z => tau z/(f1 z*f2 z)) -
            normalizedCircle (G.radius (2*j+1)) (fun z => tau z/(f1 z*f2 z))) =
          (normalizedCircle (G.radius (2*j+2)) (fun z => Tau z/(F1 z*F2 z)) -
            normalizedCircle (G.radius (2*j+2)) (fun z => tau z/(f1 z*f2 z))) -
          (normalizedCircle (G.radius (2*j+1)) (fun z => Tau z/(F1 z*F2 z)) -
            normalizedCircle (G.radius (2*j+1)) (fun z => tau z/(f1 z*f2 z))) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    _ = _ := by simp [C]; ring

def HalfPlaneTemplate.localGen {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ)
    (a : Fin 2) (w : ℂ) : ℂ := F.p a (cayleyToUHP w)/(Real.sqrt 2:ℂ)

def HalfPlaneTemplate.localTarget {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ)
    (w : ℂ) : ℂ := F.u (cayleyToUHP w)

lemma HalfPlaneTemplate.localGen_diff {ψ : MonotoneWeight}
    (F : HalfPlaneTemplate ψ) (a : Fin 2) : DifferentiableOn ℂ (F.localGen a) unitDisk :=
  ((F.diff_p a).comp cayleyToUHP_diff (fun z hz =>
    cayleyToUHP_im_pos ((mem_unitDisk_iff z).mp hz))).div_const _

lemma HalfPlaneTemplate.localTarget_diff {ψ : MonotoneWeight}
    (F : HalfPlaneTemplate ψ) : DifferentiableOn ℂ F.localTarget unitDisk :=
  F.diff_u.comp cayleyToUHP_diff (fun z hz =>
    cayleyToUHP_im_pos ((mem_unitDisk_iff z).mp hz))

lemma HalfPlaneTemplate.row_le_one {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ)
    {z : ℂ} (hz : z ∈ upperHalfPlane) : F.row z ≤ 1 :=
  scaled_pair_row_le_one _ _ z (F.p_bound 0 z hz) (F.p_bound 1 z hz)

lemma HalfPlaneTemplate.localGen_bound {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ)
    (a : Fin 2) {w : ℂ} (hw : w ∈ unitDisk) : ‖F.localGen a w‖ ≤ 1 := by
  have hz : cayleyToUHP w ∈ upperHalfPlane := cayleyToUHP_im_pos ((mem_unitDisk_iff w).mp hw)
  have hh : a = 0 ∨ a = 1 := by
    have ha := a.isLt
    omega
  rcases hh with rfl | rfl
  · exact (rowNorm_ge_first (fun z => F.p 0 z/(Real.sqrt 2:ℂ))
      (fun z => F.p 1 z/(Real.sqrt 2:ℂ)) _).trans (F.row_le_one hz)
  · exact (rowNorm_ge_second (fun z => F.p 0 z/(Real.sqrt 2:ℂ))
      (fun z => F.p 1 z/(Real.sqrt 2:ℂ)) _).trans (F.row_le_one hz)

lemma HalfPlaneTemplate.localTarget_bound {ψ : MonotoneWeight} (F : HalfPlaneTemplate ψ)
    {w : ℂ} (hw : w ∈ unitDisk) : ‖F.localTarget w‖ ≤ Phi ψ 1 := by
  have hz : cayleyToUHP w ∈ upperHalfPlane := cayleyToUHP_im_pos ((mem_unitDisk_iff w).mp hw)
  have h := F.target_gate _ hz
  have hr := F.row_le_one hz
  have h0 : F.μ ≤ F.row (cayleyToUHP w) := F.row_floor _ hz
  change ‖F.localTarget w‖ ≤ (1/4:ℝ)*Phi ψ (F.row (cayleyToUHP w)/2) at h
  have hφ := Phi_mono ψ (s := F.row (cayleyToUHP w)/2) (t:=1)
    (by linarith [F.μ_pos]) (by linarith) (by norm_num)
  have hnon := Phi_nonneg ψ (s:=1) (by norm_num) (by norm_num)
  change ‖F.localTarget w‖ ≤ _ 
  linarith

/-- Actual disk pullback obstruction: the analytic half-plane templates and
their local geometric integrals suffice for the original analytic counterexample.
No global witness, no global H∞ obstruction, and no global gate are assumed.
The remaining proof obligation is exactly the local template construction. -/
theorem analytic_counterexample_of_local_templates {ψ : MonotoneWeight}
    (hdiv : ψ.HasDivergentIntegral) (F : ℕ → HalfPlaneTemplate ψ)
    (G : ∀ j, RingGeometry ((F j).localGen 0) ((F j).localGen 1))
    (hout : ∀ j w, w ∈ Metric.sphere 0 ((G j).radius (2*(G j).n+1)) →
      (1/2:ℝ) ≤ ‖(F j).localGen 1 w‖)
    (hlarge : ∀ j : ℕ, 100*(j:ℝ)-1 ≤ ‖(G j).ringIntegral (F j).localTarget‖) :
    ∃ f1 f2 tau : ℂ → ℂ, AnalyticCounterexample ψ f1 f2 tau := by
  classical
  -- Choose a positive denominator floor on finitely many genuine circles.
  choose m hm hmf using fun j => (G j).exists_contour_floor
    ((F j).localGen_diff 0) ((F j).localGen_diff 1)
  let K := Phi ψ 1
  have hK : 0 ≤ K := Phi_nonneg ψ (by norm_num) (by norm_num)
  let C := fun j => 2*((G j).n:ℝ)*(2/m j+4*K/(m j)^2)
  have hC : ∀ j, 0 ≤ C j := by
    intro j; dsimp [C]; have := hm j; positivity
  let η := fun j => min 1 (1/(C j+1))
  have hη : ∀ j, 0 < η j := by
    intro j; dsimp [η]; have := hC j; positivity
  have hη1 : ∀ j, η j ≤ 1 := fun j => min_le_left _ _
  have hsmall : ∀ j, C j*(0.01*η j) ≤ 1 := by
    intro j
    have h := min_le_right (1:ℝ) (1/(C j+1))
    change η j ≤ _ at h
    have hpos : 0 < C j+1 := by linarith [hC j]
    have h' := (le_div_iff₀ hpos).mp h
    nlinarith [hη j, hC j, mul_nonneg (hC j) (hη j).le]
  let r := fun j => (G j).radius (2*(G j).n+1)
  let M₀ := fun j => (1+r j)/(1-r j)
  obtain ⟨M,B,hM,hM₀,hB,hGa,hTa,hsize,herror⟩ :=
    actual_upper_half_plane_gluing hdiv F η M₀ hη hη1
  let T := gluingCenter M B
  let A := fun a => gluedGenerator F T a
  let U := gluedTarget F T
  let f := fun a => (A a) ∘ cayleyToUHP
  let tau := U ∘ cayleyToUHP
  let pull := fun j w => cayleyToDisk ((T j:ℂ)+cayleyToUHP w)
  have hpullmap : ∀ j, MapsTo (pull j) unitDisk unitDisk :=
    fun j => cayleyToDisk_maps.comp (translated_cayley_maps (T j))
  have hpulldiff : ∀ j, DifferentiableOn ℂ (pull j) unitDisk :=
    fun j => cayleyToDisk_diff.comp (translated_cayley_diff (T j)) (translated_cayley_maps (T j))
  have hcmap : MapsTo cayleyToUHP unitDisk upperHalfPlane :=
    fun z hz => cayleyToUHP_im_pos ((mem_unitDisk_iff z).mp hz)
  have hfdiff : ∀ a, DifferentiableOn ℂ (f a) unitDisk :=
    fun a => (hGa a).comp cayleyToUHP_diff hcmap
  have htaudiff : DifferentiableOn ℂ tau unitDisk :=
    hTa.comp cayleyToUHP_diff hcmap
  have hfs : ∀ z ∈ unitDisk, 0 < rowNorm (f 0) (f 1) z ∧
      rowNorm (f 0) (f 1) z ≤ 1 ∧ ‖tau z‖ ≤ Phi ψ (rowNorm (f 0) (f 1) z) :=
    fun z hz => hsize _ (hcmap hz)
  have hfb : ∀ a z, z ∈ unitDisk → ‖f a z‖ ≤ 1 := by
    intro a z hz
    fin_cases a
    · exact (rowNorm_ge_first _ _ _).trans (hfs z hz).2.1
    · exact (rowNorm_ge_second _ _ _).trans (hfs z hz).2.1
  have htb : ∀ z ∈ unitDisk, ‖tau z‖ ≤ K := fun z hz =>
    ((hfs z hz).2.2).trans (Phi_mono ψ (hfs z hz).1.le (hfs z hz).2.1 (by norm_num))
  have closed_sub : ∀ j, Metric.closedBall (0:ℂ) (r j) ⊆ unitDisk := by
    intro j w hw
    apply (mem_unitDisk_iff w).2
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall,dist_zero_right] using hw) (G j).outer_lt_one
  have hD : ∀ j w, w ∈ Metric.closedBall (0:ℂ) (r j) →
      (T j:ℂ)+cayleyToUHP w ∈ translatedHalfDisk (M j) (T j) := by
    intro j w hw
    refine ⟨translated_cayley_maps (T j) (closed_sub j hw),?_⟩
    have hh : ‖w‖ ≤ r j := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
    have hb := cayleyToUHP_norm_bound ((G j).radius_nonneg _) (G j).outer_lt_one hh
    have hrad : ‖(T j:ℂ)+cayleyToUHP w-(T j:ℂ)‖ ≤ M j := by
      rw [add_comm (T j:ℂ),add_sub_cancel_right]
      exact hb.trans (hM₀ j)
    simpa [Metric.mem_closedBall,dist_eq_norm] using hrad
  have hc : ∀ j w, w ∈ unitDisk →
      cayleyToUHP (pull j w) = (T j:ℂ)+cayleyToUHP w :=
    fun j w hw => cayleyToUHP_cayleyToDisk ((translated_cayley_maps (T j) hw).le)
  have hrel : ∀ j (a : Fin 2) w, w ∈ Metric.closedBall 0 (r j) →
      ‖(f a ∘ pull j) w-(F j).localGen a w‖ ≤ (0.01*η j)*‖(F j).localGen a w‖ := by
    intro j a w hw
    have he := (herror j ((T j:ℂ)+cayleyToUHP w) (hD j w hw)).1 a
    change ‖gluedProduct F T a ((T j:ℂ)+cayleyToUHP w) -
      (F j).p a ((T j:ℂ)+cayleyToUHP w-(T j:ℂ))‖ ≤
      ‖(F j).p a ((T j:ℂ)+cayleyToUHP w-(T j:ℂ))‖*(0.01*η j) at he
    rw [add_comm (T j:ℂ),add_sub_cancel_right] at he
    rw [add_comm (cayleyToUHP w)] at he
    change ‖gluedProduct F T a (cayleyToUHP (pull j w))/(Real.sqrt 2:ℂ) -
      (F j).p a (cayleyToUHP w)/(Real.sqrt 2:ℂ)‖ ≤
      (0.01*η j)*‖(F j).p a (cayleyToUHP w)/(Real.sqrt 2:ℂ)‖
    rw [hc j w (closed_sub j hw), ← sub_div, norm_div,norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using he) (norm_nonneg _)
  have habs : ∀ j w, w ∈ Metric.closedBall 0 (r j) →
      ‖(tau ∘ pull j) w-(F j).localTarget w‖ ≤ 0.01*η j := by
    intro j w hw
    have he := (herror j ((T j:ℂ)+cayleyToUHP w) (hD j w hw)).2
    change ‖gluedTarget F T (cayleyToUHP (pull j w))-(F j).u (cayleyToUHP w)‖ ≤ _
    rw [hc j w (closed_sub j hw)]
    change ‖gluedTarget F T ((T j:ℂ)+cayleyToUHP w)-(F j).u
      ((T j:ℂ)+cayleyToUHP w-(T j:ℂ))‖ ≤
        0.01*min (η j) (Phi ψ ((F j).μ/2)) at he
    rw [add_comm (T j:ℂ),add_sub_cancel_right] at he
    rw [add_comm (cayleyToUHP w)] at he
    exact he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have hε0 : ∀ j, 0 ≤ (0.01:ℝ)*η j := fun j => mul_nonneg (by norm_num) (hη j).le
  have hε1 : ∀ j, (0.01:ℝ)*η j ≤ 1/100 := fun j => by linarith [hη1 j]
  let W : ActualRingWitness (f 0) (f 1) tau := {
    pullback := pull
    pullback_analytic := hpulldiff
    pullback_maps := hpullmap
    geometry := fun j => (G j).transfer (hε1 j) (hrel j 0) (hrel j 1) (hout j)
    integral_growth := by
      intro j
      have hi := (G j).transfer_integral_bound (hε0 j) (hε1 j) (hm j) hK
        (hrel j 0) (hrel j 1) (habs j) (hout j)
        ((F j).localGen_diff 0) ((F j).localGen_diff 1)
        ((hfdiff 0).comp (hpulldiff j) (hpullmap j))
        ((hfdiff 1).comp (hpulldiff j) (hpullmap j))
        ((F j).localTarget_diff)
        (htaudiff.comp (hpulldiff j) (hpullmap j))
        (fun z hz => (F j).localGen_bound 0 hz)
        (fun z hz => (F j).localGen_bound 1 hz)
        (fun z hz => hfb 0 _ (hpullmap j hz))
        (fun z hz => hfb 1 _ (hpullmap j hz))
        (fun z hz => (F j).localTarget_bound hz)
        (hmf j)
      have h := norm_sub_norm_le ((G j).ringIntegral (F j).localTarget)
        (((G j).transfer (hε1 j) (hrel j 0) (hrel j 1) (hout j)).ringIntegral (tau ∘ pull j))
      rw [norm_sub_rev] at h
      have hsmall' := hsmall j
      change C j * (0.01*η j) ≤ 1 at hsmall'
      change ‖((G j).transfer (hε1 j) (hrel j 0) (hrel j 1) (hout j)).ringIntegral
        (tau ∘ pull j) - (G j).ringIntegral (F j).localTarget‖ ≤ C j*(0.01*η j) at hi
      linarith [hlarge j,hi.trans hsmall']
  }
  refine ⟨f 0,f 1,tau,assemble_analytic_counterexample_of_actual_ring_witness ψ
    ⟨hfdiff 0,1,hfb 0⟩ ⟨hfdiff 1,1,hfb 1⟩ ⟨htaudiff,K,htb⟩
    (fun z hz => (hfs z hz).2.1) (fun z hz => (hfs z hz).2.2) ?_ W⟩
  intro z hz
  by_contra! hh
  have hr := (hfs z hz).1
  simp [rowNorm,hh.1,hh.2] at hr

end
end R427
