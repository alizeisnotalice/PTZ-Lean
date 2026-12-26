import AcuteSets.PackingCore

noncomputable section
namespace AcuteSets
open MeasureTheory Set Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {d : ℕ} {S : Finset (Point d)}

/-- The supporting hyperplane bisects the two translates, and strictness in
the actual interiors excludes overlap. No disjointness premise. -/
theorem parentCell_interiors_disjoint (hS : IsAcute (S : Set (Point d)))
    {p q : Point d} (hp : p∈S) (hq : q∈S) (hpq : p≠q) :
    Disjoint (interior (parentCell S p)) (interior (parentCell S q)) := by
  have hw : q-p≠0 := sub_ne_zero.mpr hpq.symm
  have hs := (D_support hS hp hq hpq).1
  have hP : ∀ x∈parentCell S p,
      ⟪q-p,x⟫_ℝ ≤ (⟪q-p,p⟫_ℝ+‖q-p‖^2/2)/2 := by
    rintro x ⟨v,⟨a,ha,b,hb,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha
    subst a
    rw [real_inner_smul_right,inner_add_right]
    linarith [hs b hb]
  have hQ : ∀ x∈parentCell S q,
      (⟪q-p,p⟫_ℝ+‖q-p‖^2/2)/2 ≤ ⟪q-p,x⟫_ℝ := by
    rintro x ⟨v,⟨a,ha,b,hb,rfl⟩,rfl⟩
    have he := mem_singleton_iff.mp ha
    subst a
    have hh := hs (-b) (D_neg hb)
    rw [inner_neg_right] at hh
    have eq : ‖q-p‖^2=⟪q-p,q⟫_ℝ-⟪q-p,p⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_right]
    rw [real_inner_smul_right,inner_add_right]
    linarith
  rw [Set.disjoint_left]
  intro x hx hy
  exact not_lt_of_ge (hQ x (interior_subset hy)) (strict_inside_upper hw hP hx)

/-- Actual volume of the reflection of a set. -/
theorem volume_reflect (A : Set (Point d)) : volume (-A)=volume A := by
  have he : -A=(-1:ℝ) • A := by
    ext x
    simp
  rw [he,Measure.addHaar_smul,abs_pow,abs_neg,abs_one,one_pow,ENNReal.ofReal_one,one_mul]

/-- The Brunn–Minkowski bound |B|≤|D| follows from the proved Minkowski
identity, actual measure preserving reflection, and the compact hypotheses. -/
theorem B_volume_le_D : volume (outerBody S)≤volume (differenceBody S) := by
  have he : (1/2:ℝ) • outerBody S+(1/2:ℝ) • (-outerBody S)=differenceBody S := by
    rw [←smul_add,←sub_eq_add_neg,B_difference,smul_smul]
    norm_num
  have hh := BM_mul_euclidean (B_compact (S:=S)).measurableSet
    (B_compact (S:=S)).neg.measurableSet (D_compact (S:=S)).measurableSet
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)+1/2=1) (by rw [he])
  rw [volume_reflect,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh

/-- Translation leaves the Euclidean volume exactly unchanged. -/
theorem volume_translate (p : Point d) (A : Set (Point d)) :
    volume (({p}:Set (Point d))+A)=volume A := by
  have he : ({p}:Set (Point d))+A=(fun x : Point d => x-p) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      have hp := mem_singleton_iff.mp ha
      subst a
      change p+b-p ∈ A
      rwa [add_comm,add_sub_cancel_right]
    · intro hx
      exact ⟨p,mem_singleton p,x-p,hx,by module⟩
  rw [he,show (fun x : Point d => x-p) = (fun x => x + -p) by rfl,
    measure_preimage_add_right]

theorem parentCell_volume (p : Point d) :
    volume.real (parentCell S p)=(1/2:ℝ)^d*volume.real (differenceBody S) := by
  rw [parentCell,measureReal_def,Measure.addHaar_smul_of_nonneg _ (by norm_num),
    finrank_euclideanSpace_fin,volume_translate,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),←measureReal_def]

/-- Compact convex boundaries have Haar measure zero. This proves equality
between an actual closed cell and its ordinary interior, rather than
 assuming disjointness of the closed cells. -/
theorem parentCell_interior_volume (p : Point d) :
    volume.real (interior (parentCell S p))=volume.real (parentCell S p) := by
  have hfront := (cell_convex (S:=S) p).addHaar_frontier volume
  rw [frontier,(cell_compact (S:=S) p).isClosed.closure_eq] at hfront
  have hae : parentCell S p =ᵐ[(volume : Measure (Point d))] interior (parentCell S p) :=
    ae_eq_set.mpr ⟨hfront,by rw [diff_eq_empty.mpr interior_subset,measure_empty]⟩
  exact measureReal_congr hae.symm

/-- The genuine all-cell packing inequality, prior to the strict improvement.
It is already meaningful in the zero-volume case. -/
theorem packing_volume (hS : IsAcute (S : Set (Point d))) :
    (S.card:ℝ)*(1/2:ℝ)^d*volume.real (differenceBody S) ≤ volume.real (outerBody S) := by
  classical
  let f (p : Point d) := interior (parentCell S p)
  have hd : PairwiseDisjoint (S : Set (Point d)) f := by
    intro p hp q hq hpq
    exact parentCell_interiors_disjoint hS hp hq hpq
  have hu : (⋃ p∈S,f p)⊆outerBody S := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    exact cell_subset_B hp (interior_subset hx)
  have h : volume.real (⋃ p∈S,f p)≤volume.real (outerBody S) :=
    measureReal_mono hu (B_compact (S:=S)).measure_ne_top
  rw [measureReal_biUnion_finset hd (fun _ _ => isOpen_interior.measurableSet)
    (fun p _ => measure_ne_top_of_subset interior_subset (cell_compact (S:=S) p).measure_ne_top)] at h
  dsimp [f] at h
  simp_rw [parentCell_interior_volume,parentCell_volume] at h
  simpa [Finset.sum_const,nsmul_eq_mul,mul_assoc] using h

/-- Full-dimensional acute sets satisfy the elementary packing cardinality
bound. This is a proved target of the manuscript setup, but not the
strict 1999/2000 improvement. -/
theorem packing_card_full (hS : IsAcute (S : Set (Point d)))
    (hD : 0<volume.real (differenceBody S)) : (S.card:ℝ)≤(2:ℝ)^d := by
  have hBD : volume.real (outerBody S)≤volume.real (differenceBody S) :=
    (ENNReal.toReal_le_toReal (B_compact (S:=S)).measure_ne_top
      (D_compact (S:=S)).measure_ne_top).mpr B_volume_le_D
  have hh := (packing_volume hS).trans hBD
  have hh' : (S.card:ℝ)*(1/2:ℝ)^d*volume.real (differenceBody S) ≤
      1*volume.real (differenceBody S) := by simpa only [one_mul] using hh
  have h := le_of_mul_le_mul_right hh' hD
  -- Re-express the scale as the reciprocal of the dyadic cardinality.
  have he : (1/2:ℝ)^d=((2:ℝ)^d)⁻¹ := by rw [one_div,inv_pow]
  rw [he,←div_eq_mul_inv] at h
  simpa only [one_mul] using (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^d)).mp h

/-- If the genuine convex hull is full-dimensional, the actual difference
body contains a ball about zero of positive radius. -/
theorem D_contains_ball (h : (interior (hull S)).Nonempty) :
    ∃ r : ℝ, 0<r ∧ ball (0 : Point d) r ⊆ differenceBody S := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  refine ⟨r,hr,?_⟩
  intro z hz
  have hz' : ‖z‖<r := by simpa [mem_ball,dist_zero_right] using hz
  have hp : c+z∈hull S := hball (by rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; exact hz')
  have hq : c-z∈hull S := hball (by
    rw [mem_ball,dist_eq_norm,show c-z-c= -z by abel,norm_neg]; exact hz')
  refine ⟨c+z-(c-z),sub_mem_sub hp hq,?_⟩
  module

theorem D_positive_of_hull_interior (h : (interior (hull S)).Nonempty) :
    0<volume.real (differenceBody S) := by
  obtain ⟨r,hr,hs⟩ := D_contains_ball h
  have hpos : 0 < volume (ball (0 : Point d) r) :=
    isOpen_ball.measure_pos volume ⟨0,mem_ball_self hr⟩
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono hs)).ne' (D_compact (S:=S)).measure_ne_top

theorem packing_card_of_full_hull (hS : IsAcute (S : Set (Point d)))
    (h : (interior (hull S)).Nonempty) : (S.card:ℝ)≤(2:ℝ)^d :=
  packing_card_full hS (D_positive_of_hull_interior h)

end AcuteSets
