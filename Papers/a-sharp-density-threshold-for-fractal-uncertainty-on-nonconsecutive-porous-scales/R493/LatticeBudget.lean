import R493.LatticeGeometry
import R493.FrequencyLocalization
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

lemma distanceWeight_ratio {d : ℕ} (F : Set (DVec d)) (x y : DVec d) :
    distanceWeight F 1 y ≤ (1+dist x y)*distanceWeight F 1 x := by
  have h := Metric.infDist_le_infDist_add_dist (s:=F) (x:=x) (y:=y)
  have hx := Metric.infDist_nonneg (x:=x) (s:=F)
  have hy := Metric.infDist_nonneg (x:=y) (s:=F)
  have hd := dist_nonneg (x:=x) (y:=y)
  unfold distanceWeight
  simp only [div_one,inv_eq_one_div]
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg hd hy]

def latticeDecay {d : ℕ} (x : DVec d) : ℝ := ((1+‖x‖)^(d+1))⁻¹

lemma latticeDecay_nonneg {d : ℕ} (x : DVec d) : 0 ≤ latticeDecay x := by unfold latticeDecay; positivity

lemma latticeDecay_integrable (d : ℕ) : Integrable (latticeDecay (d:=d)) volume := by
  have h := integrable_one_add_norm (E:=DVec d) (μ:=volume)
    (r:=(d:ℝ)+1) (by simp [finrank_euclideanSpace])
  convert h using 1
  funext x
  unfold latticeDecay
  rw [Real.rpow_neg (by positivity),←Nat.cast_succ,Real.rpow_natCast]

lemma latticeDecay_cell_bound {d : ℕ} (k : LatticeIndex d) (x y : DVec d) (hy : y ∈ latticeCell k) :
    latticeDecay (x-latticePoint k) ≤ (1+Real.sqrt d/2)^(d+1)*latticeDecay (x-y) := by
  have htri : ‖x-y‖ ≤ ‖x-latticePoint k‖+‖y-latticePoint k‖ := by
    have hh := norm_sub_le (x-latticePoint k) (y-latticePoint k)
    convert hh using 1 <;> abel
  have hdist := latticeCell_norm_bound k y hy
  have hprod : 1+‖x-y‖ ≤ (1+Real.sqrt d/2)*(1+‖x-latticePoint k‖) := by
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (d:ℝ)/2 by positivity) (norm_nonneg (x-latticePoint k))]
  have hp := pow_le_pow_left₀ (show 0 ≤ 1+‖x-y‖ by positivity) hprod (d+1)
  unfold latticeDecay
  rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc,mul_one]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa [one_mul,mul_pow] using hp)

lemma latticeDecay_translate_integrable {d : ℕ} (x : DVec d) :
    Integrable (fun y=>latticeDecay (x-y)) volume := by
  have h := (latticeDecay_integrable d).comp_sub_right x
  have hn : (fun y : DVec d=>latticeDecay (x-y))=fun y=>latticeDecay (y-x) := by
    funext y
    unfold latticeDecay
    rw [norm_sub_rev]
  rw [hn]
  exact h

lemma finite_cell_integral_le {d : ℕ} (u : DVec d→ℝ) (hu : Integrable u volume)
    (hn : ∀ x,0 ≤ u x) (K : Finset (LatticeIndex d)) :
    (∑ k ∈ K,∫ y in latticeCell k,u y) ≤ ∫ y,u y := by
  have hInt : ∀ k ∈ K,Integrable ((latticeCell k).indicator u) volume :=
    fun k _=>hu.indicator (latticeCell_measurable k)
  simp_rw [←integral_indicator (latticeCell_measurable _)]
  rw [←integral_finset_sum K hInt]
  apply integral_mono (integrable_finset_sum K hInt) hu
  intro x
  change (∑ k∈K,(latticeCell k).indicator u x) ≤ u x
  by_cases h : ∃ k ∈ K,x ∈ latticeCell k
  · obtain ⟨k,hk,hx⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [hx]
    · intro l hl hne
      have hnmem : x ∉ latticeCell l := fun hy=>Set.disjoint_left.mp (latticeCell_pairwise hne) hy hx
      simp [hnmem]
    · intro hnot
      exact False.elim (hnot hk)
  · have h0 : ∀ k ∈ K,((latticeCell k).indicator u) x=0 := by
      intro k hk
      exact Set.indicator_of_notMem (fun hh=>h ⟨k,hk,hh⟩) _
    have he : (∑ k ∈ K,(latticeCell k).indicator u x)=0 := Finset.sum_eq_zero h0
    change (∑ k ∈ K,(latticeCell k).indicator u x) ≤ u x
    rw [he]
    exact hn x

/-- True lattice summation uniformly in the center, via disjoint volume-one
cells and integrable Japanese bracket, not a postulated overlap constant. -/
theorem latticeDecay_sum_bound (d : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x : DVec d, ∀ K : Finset (LatticeIndex d),
      (∑ k ∈ K,latticeDecay (x-latticePoint k)) ≤ C := by
  let A := (1+Real.sqrt (d:ℝ)/2)^(d+1)
  let C := A*(∫ y : DVec d,latticeDecay y)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := mul_nonneg hA (integral_nonneg latticeDecay_nonneg)
  refine ⟨C,hC,?_⟩
  intro x K
  have hI := latticeDecay_translate_integrable x
  have per : ∀ k ∈ K,latticeDecay (x-latticePoint k) ≤ A*(∫ y in latticeCell k,latticeDecay (x-y)) := by
    intro k hk
    have hvol : volume (latticeCell k)=1 := latticeCell_volume k
    have he : (∫ y in latticeCell k,latticeDecay (x-latticePoint k))=latticeDecay (x-latticePoint k) := by
      rw [setIntegral_const,Measure.real,hvol]
      simp
    rw [←he,←integral_const_mul]
    apply setIntegral_mono_on (integrableOn_const (by simp [hvol])) ((hI.const_mul A).restrict) (latticeCell_measurable k)
    exact latticeDecay_cell_bound k x
  calc
    _ ≤ ∑ k ∈ K,A*(∫ y in latticeCell k,latticeDecay (x-y)) := Finset.sum_le_sum per
    _ = A*(∑ k ∈ K,∫ y in latticeCell k,latticeDecay (x-y)) := by rw [Finset.mul_sum]
    _ ≤ A*(∫ y,latticeDecay (x-y)) := mul_le_mul_of_nonneg_left (finite_cell_integral_le _ hI (fun _=>latticeDecay_nonneg _) K) hA
    _ = C := by
      dsimp [C]
      congr 1
      have hn : (fun y : DVec d=>latticeDecay (x-y))=fun y=>latticeDecay (y-x) := by
        funext y
        unfold latticeDecay
        rw [norm_sub_rev]
      rw [hn,integral_sub_right_eq_self]

lemma schwartz_decay_product {d : ℕ} (φ : 𝓢(DVec d,ℂ)) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ x : DVec d,(1+‖x‖)*‖φ x‖^2≤C*latticeDecay x := by
  let C0 := SchwartzMap.seminorm ℝ 0 0 φ
  let C1 : ℝ := 2^(d+2)*(Finset.Iic (d+2,0)).sup (fun m=>SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  refine ⟨C0*C1,mul_nonneg hC0 hC1,?_⟩
  intro x
  have h0 : ‖φ x‖ ≤ C0 := SchwartzMap.norm_le_seminorm ℝ φ x
  have h1 : (1+‖x‖)^(d+2)*‖φ x‖ ≤ C1 := by
    simpa [C1] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(d+2,0)) (k:=d+2) (n:=0) le_rfl le_rfl φ x
  have hh := mul_le_mul h0 h1 (by positivity) hC0
  unfold latticeDecay
  rw [←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [show d+2=d+1+1 by omega,pow_succ] at hh
  nlinarith

/-- Uniform bound on every finite set of translated weighted Schwartz
cutoffs. The constant is independent of the selected cells and F. -/
theorem weightedLattice_bound {d : ℕ} (φ : 𝓢(DVec d,ℂ)) :
    ∃ C : ℝ,1 ≤ C ∧ ∀ (F : Set (DVec d)) (x : DVec d) (K : Finset (LatticeIndex d)),
      (∑ k ∈ K,distanceWeight F 1 (latticePoint k)*‖φ (x-latticePoint k)‖^2) ≤
        C*distanceWeight F 1 x := by
  obtain ⟨C1,hC1,h1⟩ := schwartz_decay_product φ
  obtain ⟨C2,hC2,h2⟩ := latticeDecay_sum_bound d
  refine ⟨max 1 (C1*C2),le_max_left _ _,?_⟩
  intro F x K
  have hw := (distanceWeight_pos F (by norm_num : 0 < (1:ℝ)) x).le
  calc
    _ ≤ ∑ k ∈ K,C1*latticeDecay (x-latticePoint k)*distanceWeight F 1 x := by
      apply Finset.sum_le_sum
      intro k hk
      have hratio := distanceWeight_ratio F x (latticePoint k)
      rw [dist_eq_norm] at hratio
      have hh := mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖φ (x-latticePoint k)‖)
      exact hh.trans (by
        have h := mul_le_mul_of_nonneg_right (h1 (x-latticePoint k)) hw
        nlinarith)
    _ = C1*(∑ k ∈ K,latticeDecay (x-latticePoint k))*distanceWeight F 1 x := by rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ C1*C2*distanceWeight F 1 x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 x K) hC1) hw
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hw

end
end R493
