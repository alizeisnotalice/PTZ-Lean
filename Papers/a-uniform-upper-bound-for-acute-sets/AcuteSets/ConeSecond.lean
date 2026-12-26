import AcuteSets.ConeFirst

noncomputable section
namespace AcuteSets
open Set Real MeasureTheory
open scoped InnerProductSpace BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

def edgeUnit (W : Point (n+1) ≃L[ℝ] Point (n+1)) (i : Edge n) := ‖edgeVec W i‖⁻¹ • edgeVec W i

theorem edgeUnit_norm (W : Point (n+1) ≃L[ℝ] Point (n+1)) {i : Edge n} (hi : i.1≠i.2) : ‖edgeUnit W i‖=1 := by
  have hr : 0<‖edgeVec W i‖ := norm_pos_iff.mpr (edgeVec_ne_zero W hi)
  rw [edgeUnit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']

theorem edgeUnit_cone (W : Point (n+1) ≃L[ℝ] Point (n+1)) {i : Edge n} (hi : i.1≠i.2)
    {a : Point (n+1)} {θ : ℝ} (hcone : ConeMember a (edgeVec W i) θ) :
    Real.cos θ≤⟪a,edgeUnit W i⟫_ℝ := by
  have hr : 0<‖edgeVec W i‖ := norm_pos_iff.mpr (edgeVec_ne_zero W hi)
  rw [edgeUnit,real_inner_smul_right,←div_eq_inv_mul]
  exact (le_div_iff₀ hr).mpr (by rw [mul_comm];exact hcone)

/-- Actual weighted opposite-sign projection inequality corresponding
exactly to the manuscript's equation (opposite), without division by a
possible zero Gram determinant. -/
theorem edge_opposite_weighted (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S:Set (Point (n+1)))) {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    {a : Point (n+1)} (ha : ‖a‖=1) {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/4)
    (hcone : ∀ e∈E,ConeMember a (edgeVec W e) θ) {i j : Edge n} (hi : i∈E) (hj : j∈E) :
    ‖edgeVec W i‖^2*(edgeGap W i j)^2+‖edgeVec W j‖^2*(edgeGap W j i)^2≤
      (Real.sin (2*θ))^2*(‖edgeVec W i‖^2*‖edgeVec W j‖^2*(edgeDist W i j)^2) := by
  let ri := ‖edgeVec W i‖
  let rj := ‖edgeVec W j‖
  let x := edgeUnit W i
  let y := edgeUnit W j
  let b := edgeB W i-edgeB W j
  have hin := (hE.1 i hi).2.2
  have hjn := (hE.1 j hj).2.2
  have hri : 0<ri := norm_pos_iff.mpr (edgeVec_ne_zero W hin)
  have hrj : 0<rj := norm_pos_iff.mpr (edgeVec_ne_zero W hjn)
  have hx : ‖x‖=1 := edgeUnit_norm W hin
  have hy : ‖y‖=1 := edgeUnit_norm W hjn
  have hz := unit_cone_pair_dot ha hx hy hθ0 hθ1 (edgeUnit_cone W hin (hcone i hi)) (edgeUnit_cone W hjn (hcone j hj))
  have hc : 0≤Real.cos (2*θ) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hzx : 0≤⟪x,y⟫_ℝ := hc.trans hz
  have hleft : ⟪b,x⟫_ℝ=edgeGap W j i/ri := by
    change ⟪edgeB W i-edgeB W j,ri⁻¹ • edgeVec W i⟫_ℝ=edgeGap W j i/ri
    rw [real_inner_smul_right,inner_sub_left,edgeB_normalized W hin,edgeGap,div_eq_mul_inv,mul_comm]
  have hright : ⟪b,y⟫_ℝ=-(edgeGap W i j/rj) := by
    change ⟪edgeB W i-edgeB W j,rj⁻¹ • edgeVec W j⟫_ℝ=-(edgeGap W i j/rj)
    rw [real_inner_smul_right,inner_sub_left,edgeB_normalized W hjn,edgeGap]
    ring
  have hg1 := edgeGap_nonneg W hS hE hj hi
  have hg2 := edgeGap_nonneg W hS hE hi hj
  have hA : 0≤⟪b,x⟫_ℝ := by rw [hleft]; exact div_nonneg hg1 hri.le
  have hB : ⟪b,y⟫_ℝ≤0 := by rw [hright];exact neg_nonpos.mpr (div_nonneg hg2 hrj.le)
  have h := opposite_projection_sq hx hy hzx hA hB
  rw [hleft,hright,neg_sq] at h
  have hzs := (sq_le_sq₀ hc hzx).mpr hz
  have hsin : 1-⟪x,y⟫_ℝ^2≤Real.sin (2*θ)^2 := by linarith [Real.sin_sq_add_cos_sq (2*θ)]
  have hbound := h.trans (mul_le_mul_of_nonneg_left hsin (sq_nonneg ‖b‖))
  have hh := mul_le_mul_of_nonneg_right hbound (mul_nonneg (sq_nonneg ri) (sq_nonneg rj))
  have he1 : ((edgeGap W j i/ri)^2+(edgeGap W i j/rj)^2)*(ri^2*rj^2)=ri^2*(edgeGap W i j)^2+rj^2*(edgeGap W j i)^2 := by
    field_simp [hri.ne',hrj.ne'] <;> ring
  rw [he1] at hh
  change ri^2*(edgeGap W i j)^2+rj^2*(edgeGap W j i)^2≤Real.sin (2*θ)^2*(ri^2*rj^2*‖b‖^2)
  convert hh using 1 <;> ring

/-- The sum of squared projected edge lengths is bounded by twice the
centered vertex sum over all distinct actual endpoints. -/
theorem matching_projected_square_sum (W : Point (n+1) ≃L[ℝ] Point (n+1))
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E) (a : Point (n+1)) (c : ℝ) :
    (∑ i∈E,⟪a,edgeVec W i⟫_ℝ^2)≤2*(∑ p∈S,(⟪a,W p⟫_ℝ-c)^2) := by
  have h1 : (∑ i∈E,⟪a,edgeVec W i⟫_ℝ^2)≤∑ i∈E,2*((⟪a,W i.1⟫_ℝ-c)^2+(⟪a,W i.2⟫_ℝ-c)^2) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [edgeVec,inner_sub_right]
    nlinarith [sq_nonneg (⟪a,W i.1⟫_ℝ+⟪a,W i.2⟫_ℝ-2*c)]
  rw [←Finset.mul_sum,←matchingEndpoints_sum hE (fun p=>(⟪a,W p⟫_ℝ-c)^2)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (matchingEndpoints_subset hE) (fun _ _ _=>sq_nonneg _)) (by norm_num))

/-- Second assertion of Proposition 3.1: actual length-squared weights,
true endpoint variance, exact sin(2θ) identity and strict cancellation. -/
theorem matching_cone_second (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) {a : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ≤Real.pi/4)
    (hcone : ∀ e∈E,ConeMember a (edgeVec W e) θ) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    L2 f≤8*(4/ρ-ρ)*Real.sin θ^2 := by
  let k := (1/2:ℝ)^(n+1)
  let ρ := k*S.card
  let f := k*(2*E.card)
  let r := fun i : Edge n=>‖edgeVec W i‖
  let W2 := ∑ i∈E,(r i)^2
  have hk : 0≤k := by dsimp [k]; positivity
  have hstrict : ∃ i∈E,∃ j∈E,0<edgeDist W i j := by
    obtain ⟨i,j,hi,hj,hij⟩ := matchingMass_two_edges hn hf
    exact ⟨i,hi,j,hj,edgeDist_pos W hS hE hi hj hij⟩
  have hr (i : Edge n) (hi : i∈E) : 0<r i := norm_pos_iff.mpr (edgeVec_ne_zero W (hE.1 i hi).2.2)
  have h := second_weighted_cancel E (fun i=>(r i)^2) (edgeDist W) (edgeGap W) (L2 f) k (Real.sin (2*θ)^2)
    (fun i hi=>sq_pos_of_pos (hr i hi)) hk (sq_nonneg _)
    (fun i hi j hj=>edge_opposite_weighted W hS hE ha hθ0 hθ1 hcone hi hj)
    (fun i hi j hj=>by simpa only [Finset.sum_add_distrib] using (matching_gap_moments W hS hfull hW hE hi hj).2) hstrict
  change L2 f≤k*W2*Real.sin (2*θ)^2 at h
  have hc : 0≤Real.cos θ := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).le
  have hproj : W2*Real.cos θ^2≤∑ i∈E,⟪a,edgeVec W i⟫_ℝ^2 := by
    unfold W2
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hci : r i*Real.cos θ≤⟪a,edgeVec W i⟫_ℝ := hcone i hi
    have hn0 := mul_nonneg (hr i hi).le hc
    rw [←mul_pow]
    exact (sq_le_sq₀ hn0 (hn0.trans hci)).mpr hci
  let c := vertexMean W S a
  have hproj2 := matching_projected_square_sum W hE a c
  have hSpos : 0<S.card := by
    by_contra! h
    have he : S=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := hfull
    have hx' := interior_subset hx
    simp [hull,he] at hx'
  have hN : 0<(S.card:ℝ) := by exact_mod_cast hSpos
  have hσ := vertex_variance_upper W hS hfull hW ha
  change ρ*vertexVariance W S a≤4/ρ-ρ at hσ
  have he : k*(2*(∑ p∈S,(⟪a,W p⟫_ℝ-c)^2))=2*(ρ*vertexVariance W S a) := by
    dsimp [ρ,vertexVariance,c]
    field_simp [hN.ne'] <;> ring
  have htmp := mul_le_mul_of_nonneg_left (hproj.trans hproj2) hk
  rw [he] at htmp
  have hbound : k*W2*Real.cos θ^2≤2*(4/ρ-ρ) := by
    have hh := mul_le_mul_of_nonneg_left hσ (by norm_num : (0:ℝ)≤2)
    change k*(W2*Real.cos θ^2)≤2*(ρ*vertexVariance W S a) at htmp
    rw [mul_assoc]
    exact htmp.trans hh
  have hfin := mul_le_mul_of_nonneg_right hbound (show 0≤4*Real.sin θ^2 by positivity)
  rw [Real.sin_two_mul] at h
  have he1 : k*W2*(2*Real.sin θ*Real.cos θ)^2=k*W2*Real.cos θ^2*(4*Real.sin θ^2) := by ring
  rw [he1] at h
  change L2 f≤8*(4/ρ-ρ)*Real.sin θ^2
  exact h.trans (by convert hfin using 1 <;> ring)

/-- Both assertions of the exact numbered angular-spread Proposition
3.1. The angular hypothesis is the actual Euclidean angle, rather than
an assumed dual-angle or discrete cone approximation. -/
theorem matching_cone_proposition (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) {a : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ<Real.pi/2)
    (hangle : ∀ e∈E,InnerProductGeometry.angle a (edgeVec W e)≤θ) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ ∧
    (θ≤Real.pi/4→L2 f≤8*(4/ρ-ρ)*Real.sin θ^2) := by
  have hcone (e : Edge n) (he : e∈E) := cone_of_angle ha (by linarith [Real.pi_pos]) (hangle e he)
  exact ⟨matching_cone_first W hn hS hfull hW hE hf ha hθ0 hθ1 hcone,
    fun h=>matching_cone_second W hn hS hfull hW hE hf ha hθ0 h hcone⟩

/-- Literal cone statement where even nonnegativity of the aperture is
inferred from the actual nonempty matching and its actual angle bound. -/
theorem matching_cone_literal (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) {a : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ1 : θ<Real.pi/2)
    (hangle : ∀ e∈E,InnerProductGeometry.angle a (edgeVec W e)≤θ) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ ∧
    (θ≤Real.pi/4→L2 f≤8*(4/ρ-ρ)*Real.sin θ^2) := by
  obtain ⟨i,j,hi,hj,hij⟩ := matchingMass_two_edges hn hf
  have hθ0 := (InnerProductGeometry.angle_nonneg a (edgeVec W i)).trans (hangle i hi)
  exact matching_cone_proposition W hn hS hfull hW hE hf ha hθ0 hθ1 hangle

/-- Single actual covariance map and all exact angular-spread assertions
for every directed matching, all unit directions and every aperture. -/
theorem exists_covariance_cone (hn : 1≤n) (hS : IsAcute (S:Set (Point (n+1))))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ W : Point (n+1) ≃L[ℝ] Point (n+1),
      (∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2) ∧
      (∀ v : Point (n+1),∫ x,⟪v,x⟫_ℝ ∂normalizedBody (W '' differenceBody S)=0) ∧
      ∀ E : Finset (Edge n), IsDirectedMatching S E→
      1/2<((1/2:ℝ)^(n+1))*(2*E.card)→∀ a : Point (n+1),‖a‖=1→∀ θ : ℝ, θ<Real.pi/2→
      (∀ e∈E,InnerProductGeometry.angle a (edgeVec W e)≤θ)→
      let ρ := ((1/2:ℝ)^(n+1))*S.card
      let f := ((1/2:ℝ)^(n+1))*(2*E.card)
      L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ ∧
      (θ≤Real.pi/4→L2 f≤8*(4/ρ-ρ)*Real.sin θ^2) := by
  obtain ⟨W,hW⟩ := exists_whitening (D_compact (S:=S)) (D_positive_of_hull_interior hfull)
  exact ⟨W,hW,normalizedBody_mean_zero (imageD_symmetric W),fun E hE hf a ha θ hθ hangle=>matching_cone_literal W hn hS hfull hW hE hf ha hθ hangle⟩

end AcuteSets
