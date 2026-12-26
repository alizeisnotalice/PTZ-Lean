import AcuteSets.PackingVolume
import Mathlib.Analysis.InnerProductSpace.Projection

noncomputable section
namespace AcuteSets
open Set
open scoped InnerProductSpace Pointwise
variable {d : ℕ}

/-- Real affine-span reduction for arbitrary finite acute sets. We
translate by an actual vertex, restrict to the span, and identify that
span isometrically with Euclidean space of its intrinsic dimension. -/
theorem reduce_to_full_span {S : Finset (Point d)} (hS : IsAcute (S : Set (Point d)))
    (hne : S.Nonempty) : ∃ (k : ℕ) (R : Finset (Point k)), k≤d ∧
      R.card=S.card ∧ IsAcute (R : Set (Point k)) ∧ (interior (hull R)).Nonempty := by
  classical
  obtain ⟨p,hp⟩ := hne
  let U := S.image fun x => x-p
  have hU0 : (0:Point d)∈U := Finset.mem_image.mpr ⟨p,hp,sub_self p⟩
  have hUcard : U.card=S.card := Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)
  have hUacute : IsAcute (U : Set (Point d)) := by
    rw [show (U:Set (Point d))=(fun x => x+ -p) '' (S : Set (Point d)) by
      simp [U,Finset.coe_image,sub_eq_add_neg]]
    exact hS.translate (-p)
  let V := Submodule.span ℝ (U : Set (Point d))
  let k := Module.finrank ℝ V
  let e : V ≃ₗᵢ[ℝ] Point k := (stdOrthonormalBasis ℝ V).repr
  let W : Point d →ₗ[ℝ] Point k := e.toLinearMap.comp V.orthogonalProjection.toLinearMap
  have hV (x : Point d) (hx : x∈U) : x∈V := Submodule.subset_span hx
  have hW (x : Point d) (hx : x∈V) : W x=e ⟨x,hx⟩ := by
    change e (V.orthogonalProjection x)=e ⟨x,hx⟩
    rw [show V.orthogonalProjection x=⟨x,hx⟩ from V.orthogonalProjection_mem_subspace_eq_self ⟨x,hx⟩]
  let R := U.image W
  have hWinj : Set.InjOn W (U : Set (Point d)) := by
    intro x hx y hy he
    rw [hW x (hV x hx),hW y (hV y hy)] at he
    exact congrArg Subtype.val (e.injective he)
  have hRcard : R.card=S.card := (Finset.card_image_of_injOn hWinj).trans hUcard
  have hRacute : IsAcute (R : Set (Point k)) := by
    rintro a ha b hb c hc hab hac hbc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    have hn1 : x≠y := fun h => hab (congrArg W h)
    have hn2 : x≠z := fun h => hac (congrArg W h)
    have hn3 : y≠z := fun h => hbc (congrArg W h)
    rw [hW x (hV x hx),hW y (hV y hy),hW z (hV z hz),←map_sub e,←map_sub e,e.inner_map_map]
    exact hUacute x hx y hy z hz hn1 hn2 hn3
  have hR0 : (0:Point k)∈R := Finset.mem_image.mpr ⟨0,hU0,map_zero W⟩
  have hRspan : Submodule.span ℝ (R : Set (Point k))=⊤ := by
    have heq : (R : Set (Point k))=W '' (U : Set (Point d)) := Finset.coe_image
    rw [heq,←LinearMap.map_span]
    apply Submodule.eq_top_iff'.mpr
    intro y
    let x := e.symm y
    refine ⟨x,x.property,?_⟩
    rw [hW _ x.property]
    exact e.apply_symm_apply y
  have hAff : affineSpan ℝ (R : Set (Point k))=⊤ := by
    have h := affineSpan_singleton_union_vadd_eq_top_of_span_eq_top
      (k:=ℝ) (s:=(R:Set (Point k))) (0:Point k) (by simpa using hRspan)
    have heq : {(0:Point k)} ∪ (fun v : Point k => v +ᵥ (0:Point k)) '' (R:Set (Point k)) =
        (R:Set (Point k)) := by
      simp only [vadd_eq_add,add_zero,Set.image_id']
      exact Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr hR0)
    rwa [heq] at h
  have hInt : (interior (hull R)).Nonempty := by
    apply (hull_convex (S:=R)).interior_nonempty_iff_affineSpan_eq_top.mpr
    simpa [hull,affineSpan_convexHull] using hAff
  exact ⟨k,R,by dsimp [k]; simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le V,
    hRcard,hRacute,hInt⟩

/-- All ordinary finite acute sets satisfy the genuine elementary
packing bound, including lower-dimensional and degenerate cases. -/
theorem packing_card_all {S : Finset (Point d)} (hS : IsAcute (S : Set (Point d))) :
    (S.card:ℝ)≤(2:ℝ)^d := by
  classical
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨k,R,hk,hcard,hR,hfull⟩ := reduce_to_full_span hS h
  rw [←hcard]
  exact (packing_card_of_full_hull hR hfull).trans (pow_le_pow_right₀ (by norm_num) hk)

end AcuteSets
