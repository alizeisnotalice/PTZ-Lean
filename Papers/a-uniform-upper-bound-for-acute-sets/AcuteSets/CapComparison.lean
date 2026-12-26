import AcuteSets.PackingVolume

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal
variable {d : ℕ} {S : Finset (Point d)}

/-- Half the difference of any two genuine subfamilies of the packing
body is in D, even when the subfamilies are merely measurable. -/
theorem halfDifference_subset_D {A G : Set (Point d)}
    (hA : A⊆outerBody S) (hG : G⊆outerBody S) :
    (1/2:ℝ) • A+(1/2:ℝ) • (-G)⊆differenceBody S := by
  rw [←smul_add,←sub_eq_add_neg]
  have h : A-G⊆outerBody S-outerBody S := by
    rintro _ ⟨a,ha,g,hg,rfl⟩
    exact sub_mem_sub (hA ha) (hG hg)
  have h' : (1/2:ℝ) • (A-G)⊆(1/2:ℝ) • (outerBody S-outerBody S) := by
    rintro _ ⟨z,hz,rfl⟩
    exact smul_mem_smul_set (h hz)
  rw [B_difference,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at h'
  exact h'

/-- The equal-volume half-difference estimate used repeatedly on
actual subsets. The equal-volume hypothesis here concerns the actual
Euclidean Haar measure, and the target is an actual measurable set.
The lower bound remains valid even if the common measure is zero. -/
theorem halfDifference_equalVolume {A G C : Set (Point d)}
    (hA : MeasurableSet A) (hG : MeasurableSet G) (hC : MeasurableSet C)
    (he : volume A=volume G)
    (hi : (1/2:ℝ) • A+(1/2:ℝ) • (-G)⊆C) : volume A≤volume C := by
  have h := BM_mul_euclidean hA hG.neg hC
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)+1/2=1) hi
  rw [volume_reflect,←he,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one] at h
  exact h

/-- The actual centered slab concentration domination from Lemma 2.3.
The set V may be any measurable subset of B, hence in particular
the finite union of H-cells. No quantile hypothesis is supplied. -/
theorem slab_mass_dominated {V : Set (Point d)} (hV : MeasurableSet V)
    (hVB : V⊆outerBody S) (e : Point d) (c a : ℝ) (ha : 0≤a) :
    volume (V∩{x | |⟪e,x⟫_ℝ-c/2|≤a}) ≤
      volume (differenceBody S∩{x | |⟪e,x⟫_ℝ|≤a}) := by
  let A := V∩{x | |⟪e,x⟫_ℝ-c/2|≤a}
  let G := differenceBody S∩{x | |⟪e,x⟫_ℝ|≤a}
  have hmA : MeasurableSet A := hV.inter
    (measurableSet_le ((continuous_const.inner continuous_id).sub continuous_const).abs.measurable measurable_const)
  have hmG : MeasurableSet G := (D_compact (S:=S)).measurableSet.inter
    (measurableSet_le (continuous_const.inner continuous_id).abs.measurable measurable_const)
  apply halfDifference_equalVolume hmA hmA hmG rfl
  intro x hx
  refine ⟨halfDifference_subset_D (inter_subset_left.trans hVB)
    (inter_subset_left.trans hVB) hx,?_⟩
  rcases hx with ⟨u,⟨p,hp,rfl⟩,v,⟨z,hz,rfl⟩,rfl⟩
  have hq : -z∈A := by simpa using hz
  have hpp : |⟪e,p⟫_ℝ-c/2|≤a := hp.2
  have hqq : |⟪e,-z⟫_ℝ-c/2|≤a := hq.2
  have hup := abs_le.mp hpp
  have huq := abs_le.mp hqq
  change |⟪e,(1/2:ℝ) • p+(1/2:ℝ) • z⟫_ℝ|≤a
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,show z=-(-z) by simp,
    inner_neg_right]
  exact abs_le.mpr ⟨by linarith [hup.1,huq.2],by linarith [hup.2,huq.1]⟩

/-- Actual top/bottom cap comparison from Lemma 2.2. Equal positive cap
volumes may later be selected using atomless height distribution.
This theorem does not suppose the desired quantile comparison. -/
theorem matching_cap_mass {A G : Set (Point d)} (hA : MeasurableSet A)
    (hG : MeasurableSet G) (hAB : A⊆outerBody S) (hGB : G⊆outerBody S)
    (he : volume A=volume G) (n : Point d) (a b : ℝ)
    (hUp : ∀ x∈A, a≤⟪n,x⟫_ℝ) (hDown : ∀ x∈G, ⟪n,x⟫_ℝ≤b) :
    volume A ≤ volume (differenceBody S∩{x | (a-b)/2≤⟪n,x⟫_ℝ}) := by
  apply halfDifference_equalVolume hA hG
    ((D_compact (S:=S)).measurableSet.inter
      (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)) he
  intro x hx
  refine ⟨halfDifference_subset_D hAB hGB hx,?_⟩
  rcases hx with ⟨u,⟨p,hp,rfl⟩,v,⟨z,hz,rfl⟩,rfl⟩
  have hq : -z∈G := by simpa using hz
  change (a-b)/2≤⟪n,(1/2:ℝ) • p+(1/2:ℝ) • z⟫_ℝ
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    show z=-(-z) by simp,inner_neg_right]
  linarith [hUp p hp,hDown (-z) hq]

end AcuteSets
