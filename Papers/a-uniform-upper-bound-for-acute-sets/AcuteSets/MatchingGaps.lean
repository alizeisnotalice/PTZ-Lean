import AcuteSets.SecondMomentsLiteral
import AcuteSets.DualMetric

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

abbrev Edge (n : ℕ) := Point (n+1)×Point (n+1)

def edgeVec (W : Point (n+1) ≃L[ℝ] Point (n+1)) (e : Edge n) := W e.2-W e.1

def edgeB (W : Point (n+1) ≃L[ℝ] Point (n+1)) (e : Edge n) := edgeDual W e.1 e.2

def edgeGap (W : Point (n+1) ≃L[ℝ] Point (n+1)) (i k : Edge n) := 1-⟪edgeB W i,edgeVec W k⟫_ℝ

def edgeDeviation (W : Point (n+1) ≃L[ℝ] Point (n+1)) (i j : Edge n) (p : Point (n+1)) :=
    ⟪edgeB W i-edgeB W j,W p⟫_ℝ-(⟪edgeB W i,W i.1⟫_ℝ-⟪edgeB W j,W j.1⟫_ℝ)

def edgeDist (W : Point (n+1) ≃L[ℝ] Point (n+1)) (i j : Edge n) := ‖edgeB W i-edgeB W j‖

def L1 (f : ℝ) := max (max (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500)

theorem edgeB_normalized (W : Point (n+1) ≃L[ℝ] Point (n+1)) {e : Edge n} (he : e.1≠e.2) :
    ⟪edgeB W e,edgeVec W e⟫_ℝ=1 := by
  unfold edgeB edgeVec
  rw [←map_sub]
  exact edgeDual_normalized W he

/-- The true normalized dual functional attains its extrema at actual
matching endpoints, including every other vertex. -/
theorem edgeB_range (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hS : IsAcute (S:Set (Point (n+1))))
    {e : Edge n} (hp : e.1∈S) (hq : e.2∈S) (he : e.1≠e.2) {x : Point (n+1)} (hx : x∈S) :
    ⟪edgeB W e,W e.1⟫_ℝ≤⟪edgeB W e,W x⟫_ℝ ∧ ⟪edgeB W e,W x⟫_ℝ≤⟪edgeB W e,W e.2⟫_ℝ := by
  have hh := hull_range hS hp hq he (subset_convexHull ℝ _ hx)
  have hnonneg : 0≤(‖e.2-e.1‖^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  unfold edgeB
  rw [edgeDual_pair,edgeDual_pair,edgeDual_pair]
  exact ⟨mul_le_mul_of_nonneg_left hh.1 hnonneg,mul_le_mul_of_nonneg_left hh.2 hnonneg⟩

/-- The two nonnegative endpoint slacks give the exact gap. -/
theorem edgeGap_split (W : Point (n+1) ≃L[ℝ] Point (n+1)) {i k : Edge n} (hi : i.1≠i.2) :
    edgeGap W i k=(⟪edgeB W i,W k.1⟫_ℝ-⟪edgeB W i,W i.1⟫_ℝ)+
      (⟪edgeB W i,W i.2⟫_ℝ-⟪edgeB W i,W k.2⟫_ℝ) := by
  have h := edgeB_normalized W hi
  rw [edgeVec,inner_sub_right] at h
  rw [edgeGap,edgeVec,inner_sub_right]
  linarith

theorem edgeGap_nonneg (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hS : IsAcute (S:Set (Point (n+1))))
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) {i k : Edge n} (hi : i∈E) (hk : k∈E) :
    0≤edgeGap W i k := by
  obtain ⟨hip,hiq,hin⟩ := hE.1 i hi
  obtain ⟨hkp,hkq,hkn⟩ := hE.1 k hk
  have h1 := (edgeB_range W hS hip hiq hin hkp).1
  have h2 := (edgeB_range W hS hip hiq hin hkq).2
  rw [edgeGap_split W hin]
  linarith

/-- Strict inequality of true dual vectors for distinct edges, because
their target vertices are different. -/
theorem edgeDist_pos (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hS : IsAcute (S:Set (Point (n+1))))
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) {i j : Edge n} (hi : i∈E) (hj : j∈E) (hij : i≠j) :
    0<edgeDist W i j := by
  obtain ⟨hip,hiq,hin⟩ := hE.1 i hi
  obtain ⟨hjp,hjq,hjn⟩ := hE.1 j hj
  have hq : i.2≠j.2 := by
    intro he
    have hd := hE.2 (show i∈(E:Set _) from hi) (show j∈(E:Set _) from hj) hij
    exact Finset.disjoint_left.mp hd (show i.2∈({i.1,i.2}:Finset _) by simp) (show i.2∈({j.1,j.2}:Finset _) by simp [he])
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (edgeDual_distinct_targets W hS hip hiq hjp hjq hin hjn hq))

/-- Exact deviations for each matching edge and the interval constraint
used in the paper's two gap estimates. -/
theorem gap_deviation_interval (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hS : IsAcute (S:Set (Point (n+1))))
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) {i j k : Edge n} (hi : i∈E) (hj : j∈E) (hk : k∈E) :
    -edgeGap W j k≤edgeDeviation W i j k.1 ∧ edgeDeviation W i j k.1≤edgeGap W i k ∧
    edgeDeviation W i j k.2=edgeDeviation W i j k.1-edgeGap W i k+edgeGap W j k := by
  obtain ⟨hip,hiq,hin⟩ := hE.1 i hi
  obtain ⟨hjp,hjq,hjn⟩ := hE.1 j hj
  obtain ⟨hkp,hkq,hkn⟩ := hE.1 k hk
  have h1 := (edgeB_range W hS hip hiq hin hkp).1
  have h2 := (edgeB_range W hS hip hiq hin hkq).2
  have h3 := (edgeB_range W hS hjp hjq hjn hkp).1
  have h4 := (edgeB_range W hS hjp hjq hjn hkq).2
  have hi' := edgeGap_split W (k:=k) hin
  have hj' := edgeGap_split W (k:=k) hjn
  simp only [edgeDeviation,inner_sub_left]
  refine ⟨by linarith,by linarith,?_⟩
  rw [edgeGap,edgeGap,edgeVec,inner_sub_right,inner_sub_right]
  ring

/-- Exact scalar endpoint deviation bounds, for both absolute moment
orders. No division and no loss of the signed gap interval. -/
theorem scalar_gap_bounds {g h u : ℝ} (hg : 0≤g) (hh : 0≤h) (hu : -h≤u) (hu' : u≤g) :
    |u|+|u-g+h|≤g+h ∧ u^2+(u-g+h)^2≤g^2+h^2 := by
  constructor
  · by_cases h1 : 0≤u <;> by_cases h2 : 0≤u-g+h
    · rw [abs_of_nonneg h1,abs_of_nonneg h2]; linarith
    · rw [abs_of_nonneg h1,abs_of_nonpos (le_of_not_ge h2)]; linarith
    · rw [abs_of_nonpos (le_of_not_ge h1),abs_of_nonneg h2]; linarith
    · rw [abs_of_nonpos (le_of_not_ge h1),abs_of_nonpos (le_of_not_ge h2)]; linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0≤u+h by linarith)]

theorem actual_edge_gap_bounds (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hS : IsAcute (S:Set (Point (n+1))))
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) {i j k : Edge n} (hi : i∈E) (hj : j∈E) (hk : k∈E) :
    |edgeDeviation W i j k.1| + |edgeDeviation W i j k.2| ≤ edgeGap W i k+edgeGap W j k ∧
    (edgeDeviation W i j k.1)^2+(edgeDeviation W i j k.2)^2≤(edgeGap W i k)^2+(edgeGap W j k)^2 := by
  obtain ⟨h1,h2,h3⟩ := gap_deviation_interval W hS hE hi hj hk
  rw [h3]
  exact scalar_gap_bounds (edgeGap_nonneg W hS hE hi hk) (edgeGap_nonneg W hS hE hj hk) h1 h2

end AcuteSets
