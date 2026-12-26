import AcuteSets.MatchingGaps

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

def matchingEndpoints (E : Finset (Edge n)) : Finset (Point (n+1)) := E.image Prod.fst∪E.image Prod.snd

theorem matchingEndpoints_subset {E : Finset (Edge n)} (hE : IsDirectedMatching S E) : matchingEndpoints E⊆S := by
  obtain ⟨hP,hQ,_,_,_,_,_,_,_,_,_⟩ := directed_matching_partition hE
  exact Finset.union_subset hP hQ

theorem matchingEndpoints_card {E : Finset (Edge n)} (hE : IsDirectedMatching S E) :
    (matchingEndpoints E).card=2*E.card := by
  obtain ⟨_,_,_,hPQ,_,_,hPc,hQc,_,_,_⟩ := directed_matching_partition hE
  rw [matchingEndpoints,Finset.card_union_of_disjoint hPQ,hPc,hQc]
  omega

theorem matchingEndpoints_sum {E : Finset (Edge n)} (hE : IsDirectedMatching S E) (F : Point (n+1)→ℝ) :
    (∑ p∈matchingEndpoints E,F p)=∑ e∈E,(F e.1+F e.2) := by
  obtain ⟨_,_,_,hPQ,_,_,_,_,_,hPinj,hQinj⟩ := directed_matching_partition hE
  rw [matchingEndpoints,Finset.sum_union hPQ,Finset.sum_image (fun _ he _ hg heq=>hPinj he hg heq),Finset.sum_image (fun _ he _ hg heq=>hQinj he hg heq),Finset.sum_add_distrib]

/-- The two exact pairwise gap-moment inequalities of Proposition 3.1,
from the complete subset moment bounds in the true covariance system. -/
theorem matching_gap_moments (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) {i j : Edge n} (hi : i∈E) (hj : j∈E) :
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    L1 f*edgeDist W i j≤Real.sqrt 2*((1/2:ℝ)^(n+1))*(∑ k∈E,(edgeGap W i k+edgeGap W j k)) ∧
    L2 f*edgeDist W i j^2≤((1/2:ℝ)^(n+1))*(∑ k∈E,((edgeGap W i k)^2+(edgeGap W j k)^2)) := by
  let k := (1/2:ℝ)^(n+1)
  let f := k*(2*E.card)
  have hk : 0≤k := by dsimp [k]; positivity
  by_cases hij : i=j
  · subst j
    simp only [edgeDist,sub_self,norm_zero,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
    constructor
    · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hk) (Finset.sum_nonneg fun e he=>add_nonneg (edgeGap_nonneg W hS hE hi he) (edgeGap_nonneg W hS hE hi he))
    · exact mul_nonneg hk (Finset.sum_nonneg fun e _=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  let D := edgeDist W i j
  have hD : 0<D := edgeDist_pos W hS hE hi hj hij
  let a := D⁻¹ • (edgeB W i-edgeB W j)
  let c := D⁻¹*(⟪edgeB W i,W i.1⟫_ℝ-⟪edgeB W j,W j.1⟫_ℝ)
  have ha : ‖a‖=1 := by
    change ‖D⁻¹ • (edgeB W i-edgeB W j)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD)]
    change D⁻¹*D=1
    exact inv_mul_cancel₀ hD.ne'
  let H := matchingEndpoints E
  have hH : H⊆S := matchingEndpoints_subset hE
  have hcard : k*H.card=f := by
    change k*(matchingEndpoints E).card=k*(2*E.card)
    rw [matchingEndpoints_card hE,Nat.cast_mul,Nat.cast_ofNat]
  have hDev (p : Point (n+1)) : D*(⟪a,W p⟫_ℝ-c)=edgeDeviation W i j p := by
    change D*(⟪D⁻¹ • (edgeB W i-edgeB W j),W p⟫_ℝ-D⁻¹*(⟪edgeB W i,W i.1⟫_ℝ-⟪edgeB W j,W j.1⟫_ℝ))=_
    rw [real_inner_smul_left]
    unfold edgeDeviation
    field_simp [hD.ne'] <;> ring
  have hAbs (p : Point (n+1)) : D*|⟪a,W p⟫_ℝ-c|=|edgeDeviation W i j p| := by rw [←abs_of_pos hD,←abs_mul,hDev]
  have hSq (p : Point (n+1)) : D^2*(⟪a,W p⟫_ℝ-c)^2=(edgeDeviation W i j p)^2 := by rw [←mul_pow,hDev]
  have hsumAbs : D*(∑ p∈H,|⟪a,W p⟫_ℝ-c|)=∑ p∈H,|edgeDeviation W i j p| := by rw [Finset.mul_sum]; simp_rw [hAbs]
  have hsumSq : D^2*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)=∑ p∈H,(edgeDeviation W i j p)^2 := by rw [Finset.mul_sum]; simp_rw [hSq]
  have hGapAbs : (∑ p∈H,|edgeDeviation W i j p|)≤∑ e∈E,(edgeGap W i e+edgeGap W j e) := by
    rw [matchingEndpoints_sum hE]
    exact Finset.sum_le_sum fun e he=>(actual_edge_gap_bounds W hS hE hi hj he).1
  have hGapSq : (∑ p∈H,(edgeDeviation W i j p)^2)≤∑ e∈E,((edgeGap W i e)^2+(edgeGap W j e)^2) := by
    rw [matchingEndpoints_sum hE]
    exact Finset.sum_le_sum fun e he=>(actual_edge_gap_bounds W hS hE hi hj he).2
  have h1 := first_moment_spread W hS hfull hW H hH ha c
  change L1 (k*H.card)≤Real.sqrt 2*k*(∑ p∈H,|⟪a,W p⟫_ℝ-c|) at h1
  rw [hcard] at h1
  have hh1 := mul_le_mul_of_nonneg_right h1 hD.le
  have he1 : Real.sqrt 2*k*(∑ p∈H,|⟪a,W p⟫_ℝ-c|)*D=Real.sqrt 2*k*(∑ p∈H,|edgeDeviation W i j p|) := by rw [←hsumAbs]; ring
  rw [he1] at hh1
  have h2 := subset_second_spread W hS hfull hW H hH ha c
  change L2 (k*H.card)≤k*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2) at h2
  rw [hcard] at h2
  have hh2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg D)
  have he2 : k*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)*D^2=k*(∑ p∈H,(edgeDeviation W i j p)^2) := by rw [←hsumSq]; ring
  rw [he2] at hh2
  exact ⟨hh1.trans (mul_le_mul_of_nonneg_left hGapAbs (mul_nonneg (Real.sqrt_nonneg _) hk)),hh2.trans (mul_le_mul_of_nonneg_left hGapSq hk)⟩

end AcuteSets
