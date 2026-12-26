import AcuteSets.CentralSecond

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Actual centered second moment of a parent cell. The 1/4 factor is
from the literal affine map (p+x)/2 and the exact covariance identity. -/
theorem halfCell_centered_second {D : Set (Point (n+1))} (hD : IsCompact D)
    (hpos : 0<volume.real D) (p a : Point (n+1)) (c : ℝ)
    (hmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0) (hvar : directionalMoment D a=1) :
    (∫ x in halfCell D p,(⟪a,x⟫_ℝ-c/2)^2)=
      ((1/2:ℝ)^(n+1))*volume.real D/4*((⟪a,p⟫_ℝ-c)^2+1) := by
  letI := normalizedBody_probability hD hpos
  let b := ⟪a,p⟫_ℝ-c
  have h1 : Integrable (fun x : Point (n+1)=>⟪a,x⟫_ℝ) (normalizedBody D) := compact_normalized_integrable hD hpos _ (continuous_const.inner continuous_id)
  have h2 : Integrable (fun x : Point (n+1)=>⟪a,x⟫_ℝ^2) (normalizedBody D) := compact_normalized_integrable hD hpos _ ((continuous_const.inner continuous_id).pow 2)
  have hmap : Measurable (fun x : Point (n+1)=>(1/2:ℝ) • (p+x)) := ((continuous_const_smul _).comp (continuous_const.add continuous_id)).measurable
  have hstrong : StronglyMeasurable (fun x : Point (n+1)=>(⟪a,x⟫_ℝ-c/2)^2) := ((continuous_const.inner continuous_id).sub continuous_const).pow 2 |>.stronglyMeasurable
  have hnorm : (∫ x,(⟪a,x⟫_ℝ-c/2)^2 ∂normalizedBody (halfCell D p))=(b^2+1)/4 := by
    rw [←normalizedBody_halfCell,integral_map_of_stronglyMeasurable hmap hstrong]
    have he : (fun x : Point (n+1)=>(⟪a,(1/2:ℝ) • (p+x)⟫_ℝ-c/2)^2)=
        fun x=>(1/4:ℝ)*((b^2+2*b*⟪a,x⟫_ℝ)+⟪a,x⟫_ℝ^2) := by
      funext x; rw [real_inner_smul_right,inner_add_right]; dsimp [b]; ring
    have hi : Integrable (fun x : Point (n+1)=>b^2+2*b*⟪a,x⟫_ℝ) (normalizedBody D) := (integrable_const (b^2)).add (h1.const_mul (2*b))
    rw [he,integral_const_mul,integral_add hi h2,
      integral_add (integrable_const (b^2)) (h1.const_mul (2*b)),integral_const,integral_const_mul,hmean,
      normalizedBody_secondMoment,hvar]
    simp
    ring
  rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,halfCell_volume] at hnorm
  have hv : 0<(1/2:ℝ)^(n+1)*volume.real D := mul_pos (by positivity) hpos
  have hh := (inv_mul_eq_iff_eq_mul₀ hv.ne').mp hnorm
  rw [hh]
  dsimp [b]
  ring

/-- Actual total centered second moment for a true arbitrary subset's
union of parent cells, with pairwise-null intersections accounted for. -/
theorem cellFamily_centered_second (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (H : Finset (Point (n+1))) (hH : H⊆S) {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) :
    let D := W '' differenceBody S
    (∫ x in cellFamily W D H,(⟪a,x⟫_ℝ-c/2)^2)=
      ((1/2:ℝ)^(n+1))*volume.real D/4*((∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)+H.card) := by
  let D := W '' differenceBody S
  have hD : IsCompact D := D_compact.image W.continuous
  have hpos : 0<volume.real D := imageD_positive W hfull
  have hmean := normalizedBody_mean_zero (imageD_symmetric (S:=S) W) a
  have hvar : directionalMoment D a=1 := by rw [hW,ha]; norm_num
  change (∫ x in cellFamily W D H,(⟪a,x⟫_ℝ-c/2)^2)=_
  rw [cellFamily_integral W hS hD (Subset.rfl) hH (fun x : Point (n+1)=>(⟪a,x⟫_ℝ-c/2)^2) (((continuous_const.inner continuous_id).sub continuous_const).pow 2)]
  simp_rw [halfCell_centered_second hD hpos _ _ _ hmean hvar]
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]

/-- Literal central Laplace correction of the paper, with f=1 included
by true Lebesgue integration over the open probability interval. -/
def L2 (f : ℝ) : ℝ := 4*(∫ u in Ioo 0 f,laplaceQuantileSq u)-f

/-- First assertion of Lemma 2.3, on the original arbitrary finite
subset with true covariance coordinates and all real centers. -/
theorem subset_second_spread (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (H : Finset (Point (n+1))) (hH : H⊆S) {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) :
    L2 (((1/2:ℝ)^(n+1))*H.card)≤((1/2:ℝ)^(n+1))*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2) := by
  classical
  by_cases hH0 : H=∅
  · simp [L2,hH0]
  let D := W '' differenceBody S
  let B := W '' outerBody S
  let V := cellFamily W D H
  let k := (1/2:ℝ)^(n+1)
  let f := k*H.card
  have hD : IsCompact D := D_compact.image W.continuous
  have hDv : Convex ℝ D := D_convex.linear_image W.toLinearMap
  have hV : IsCompact V := cellFamily_compact W hD H
  have hpos : 0<volume.real D := imageD_positive W hfull
  have hk : 0<k := by dsimp [k]; positivity
  have hv : volume.real V=k*H.card*volume.real D := cellFamily_volume W hS hD (Subset.rfl) hH
  have hcard : 0<H.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hH0)
  have hVpos : 0<volume.real V := by rw [hv]; positivity
  have hVB : V⊆B := cellFamily_subset_outer W (Subset.rfl) hH
  have hVD : volume.real V≤volume.real D := (measureReal_mono hVB ((B_compact (S:=S)).image W.continuous).measure_ne_top).trans (transformed_outer_volume_le W)
  have hvar : directionalMoment D a=1 := by rw [hW,ha]; norm_num
  have h := central_body_second_lower hV hD hDv hVpos hpos hVD hVB (transformed_outer_diff W)
    (imageD_symmetric W) ha hvar (c/2)
  have hf : volume.real V/volume.real D=f := by rw [hv]; dsimp [f]; field_simp [hpos.ne']
  rw [hf] at h
  have hs := cellFamily_centered_second W hS hfull hW H hH ha c
  change (∫ x in V,(⟪a,x⟫_ℝ-c/2)^2)=k*volume.real D/4*((∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)+H.card) at hs
  rw [hs] at h
  have hh : (1/volume.real D)*(k*volume.real D/4*((∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)+H.card))=
      (k*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)+f)/4 := by dsimp [f]; field_simp [hpos.ne'] <;> ring
  rw [hh] at h
  change L2 f≤k*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)
  unfold L2
  linarith

end AcuteSets
