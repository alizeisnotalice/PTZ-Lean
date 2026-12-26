import AcuteSets.ConeGeometry

noncomputable section
namespace AcuteSets
open Set Real MeasureTheory
open scoped InnerProductSpace BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

theorem edgeVec_ne_zero (W : Point (n+1) ≃L[ℝ] Point (n+1)) {e : Edge n} (hn : e.1≠e.2) : edgeVec W e≠0 := by
  unfold edgeVec
  exact sub_ne_zero.mpr (fun h=>hn (W.injective h).symm)

/-- For d=n+1≥2 and endpoint mass f>1/2 there are at least two actual
matching edges. This is the strict cancellation, not a positivity axiom. -/
theorem matchingMass_two_edges {E : Finset (Edge n)} (hn : 1≤n)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) : ∃ i j, i∈E ∧ j∈E ∧ i≠j := by
  classical
  apply Finset.one_lt_card_iff.mp
  by_contra! h
  have hc : (E.card:ℝ)≤1 := by exact_mod_cast h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  have hk : (1/2:ℝ)^(n+1)≤1/4 := by
    rw [hr,show (1+r)+1=2+r by omega,pow_add]
    have hh : (1/2:ℝ)^r≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    norm_num
    linarith
  have hh := mul_le_mul hk (show (2:ℝ)*E.card≤2 by linarith) (by positivity) (by norm_num : 0≤(1/4:ℝ))
  linarith

/-- First moment assertion of Proposition 3.1 in actual whitened
coordinates, with no aperture approximation. -/
theorem matching_cone_first (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) {a : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ0 : 0≤θ) (hθ1 : θ<Real.pi/2)
    (hcone : ∀ e∈E,ConeMember a (edgeVec W e) θ) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    let f := ((1/2:ℝ)^(n+1))*(2*E.card)
    L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ := by
  let k := (1/2:ℝ)^(n+1)
  let ρ := k*S.card
  let f := k*(2*E.card)
  let l := fun i : Edge n=>⟪a,edgeVec W i⟫_ℝ
  let v := fun i : Edge n=>(l i)⁻¹ • edgeVec W i-a
  have hk : 0≤k := by dsimp [k]; positivity
  have ht : 0≤Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ1⟩).le
  have hdec (i : Edge n) (hi : i∈E) : 0<l i ∧ edgeVec W i=l i • (a+v i) ∧ ‖v i‖≤Real.tan θ :=
    cone_projected_decomposition ha (edgeVec_ne_zero W (hE.1 i hi).2.2) hθ0 hθ1 (hcone i hi)
  have hg (i : Edge n) (hi : i∈E) (j : Edge n) (hj : j∈E) :
      edgeGap W i j=l j*⟪edgeB W j-edgeB W i,a+v j⟫_ℝ := by
    have hnorm := edgeB_normalized W (hE.1 j hj).2.2
    unfold edgeGap
    rw [←hnorm,←inner_sub_left,(hdec j hj).2.1,real_inner_smul_right]
  have hstrict : ∃ i∈E,∃ j∈E,0<‖edgeB W i-edgeB W j‖ := by
    obtain ⟨i,j,hi,hj,hij⟩ := matchingMass_two_edges hn hf
    exact ⟨i,hi,j,hj,edgeDist_pos W hS hE hi hj hij⟩
  have h := first_weighted_cancel E l (edgeB W) v a (edgeGap W) (L1 f) k (Real.tan θ)
    (fun i hi=>(hdec i hi).1) (fun i hi=>(hdec i hi).2.2) hk ht hg
    (fun i hi j hj=>by simpa only [Finset.sum_add_distrib] using (matching_gap_moments W hS hfull hW hE hi hj).1) hstrict
  have hlen := projected_length W hS hfull hW E hE ha
  change k*(∑ i∈E,l i)≤(2-ρ+f)*Real.sqrt 3/2 at hlen
  have hh := mul_le_mul_of_nonneg_left hlen (show 0≤2*Real.sqrt 2*Real.tan θ by positivity)
  have hroot : Real.sqrt 2*Real.sqrt 3=Real.sqrt 6 := by rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; congr 1; norm_num
  have he : 2*Real.sqrt 2*Real.tan θ*((2-ρ+f)*Real.sqrt 3/2)=Real.sqrt 6*(2-ρ+f)*Real.tan θ := by rw [←hroot]; ring
  rw [he] at hh
  change L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ
  exact h.trans (by convert hh using 1 <;> ring)

end AcuteSets
