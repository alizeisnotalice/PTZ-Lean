import AcuteSets.ProductTail

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Exact algebraic product-moment formula for actual independent
Lebesgue integration on C×C, at every chosen real center b. -/
theorem product_centered_moment {C : Set (Point (n+1))} (hC : IsCompact C)
    (a : Point (n+1)) (b : ℝ) :
    (∫ z in C×ˢC,pairHeight a z^2)=
      2*volume.real C*(∫ x in C,(⟪a,x⟫_ℝ-b)^2)-2*(∫ x in C,⟪a,x⟫_ℝ-b)^2 := by
  let F := fun x : Point (n+1)=>⟪a,x⟫_ℝ-b
  have he : (fun z : Point (n+1)×Point (n+1)=>pairHeight a z^2)=
    fun z=>F z.1^2+F z.2^2-2*(F z.1*F z.2) := by
    funext z
    change ⟪a,z.1-z.2⟫_ℝ^2=(⟪a,z.1⟫_ℝ-b)^2+(⟪a,z.2⟫_ℝ-b)^2-2*((⟪a,z.1⟫_ℝ-b)*(⟪a,z.2⟫_ℝ-b))
    rw [inner_sub_right]
    ring
  have hi (f : Point (n+1)×Point (n+1)→ℝ) (hf : Continuous f) : IntegrableOn f (C×ˢC) volume :=
    hf.continuousOn.integrableOn_compact (hC.prod hC)
  have hF : Continuous F := (continuous_const.inner continuous_id).sub continuous_const
  have hi1 : IntegrableOn (fun z : Point (n+1)×Point (n+1)=>F z.1^2) (C×ˢC) volume := hi _ ((hF.comp continuous_fst).pow 2)
  have hi2 : IntegrableOn (fun z : Point (n+1)×Point (n+1)=>F z.2^2) (C×ˢC) volume := hi _ ((hF.comp continuous_snd).pow 2)
  have hi12 : IntegrableOn (fun z : Point (n+1)×Point (n+1)=>F z.1^2+F z.2^2) (C×ˢC) volume := hi1.add hi2
  have hi3 : IntegrableOn (fun z : Point (n+1)×Point (n+1)=>2*(F z.1*F z.2)) (C×ˢC) volume :=
    hi _ (continuous_const.mul ((hF.comp continuous_fst).mul (hF.comp continuous_snd)))
  rw [he,integral_sub hi12 hi3,integral_add hi1 hi2,integral_const_mul]
  have hI1 : (∫ z in C×ˢC,F z.1^2)=(∫ x in C,F x^2)*volume.real C := by
    have h := setIntegral_prod_mul (μ:=(volume:Measure (Point (n+1)))) (ν:=(volume:Measure (Point (n+1)))) (fun x=>F x^2) (fun _=> (1:ℝ)) C C
    simp only [mul_one,integral_const,smul_eq_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,univ_inter,measureReal_def] at h ⊢
    exact h
  have hI2 : (∫ z in C×ˢC,F z.2^2)=volume.real C*(∫ x in C,F x^2) := by
    have h := setIntegral_prod_mul (μ:=(volume:Measure (Point (n+1)))) (ν:=(volume:Measure (Point (n+1)))) (fun _=> (1:ℝ)) (fun x=>F x^2) C C
    simp only [one_mul,integral_const,smul_eq_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,univ_inter,measureReal_def] at h ⊢
    exact h
  have hI3 : (∫ z in C×ˢC,F z.1*F z.2)=(∫ x in C,F x)^2 := by
    rw [sq]
    exact setIntegral_prod_mul F F C C
  rw [hI1,hI2,hI3]
  change _=2*volume.real C*(∫ x in C,F x^2)-2*(∫ x in C,F x)^2
  ring

/-- The exact mean of an ordinary uniform random vertex in the whitened
acute set, and its exact centered variance (finite uniform law). -/
def vertexMean (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1))) (a : Point (n+1)) : ℝ :=
  (∑ p∈S,⟪a,W p⟫_ℝ)/S.card

def vertexVariance (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1))) (a : Point (n+1)) : ℝ :=
  (∑ p∈S,(⟪a,W p⟫_ℝ-vertexMean W S a)^2)/S.card

/-- The second assertion of the exact manuscript Lemma 2.3. Uses full
2d actual product Brunn–Minkowski, exact product-volume tail comparison,
real Fubini and the genuine finite family of affine half-cells. -/
theorem vertex_variance_upper (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    ρ*vertexVariance W S a≤4/ρ-ρ := by
  let k := (1/2:ℝ)^(n+1)
  let D := W '' differenceBody S
  let B := W '' outerBody S
  let V := cellFamily W D S
  let v := volume.real D
  let ρ := k*S.card
  let c := vertexMean W S a
  let σ := vertexVariance W S a
  have hD : IsCompact D := D_compact.image W.continuous
  have hV : IsCompact V := cellFamily_compact W hD S
  have hv : 0<v := imageD_positive W hfull
  have hk : 0<k := by dsimp [k]; positivity
  have hSpos : 0<S.card := by
    by_contra! h
    have he : S=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := hfull
    have hx' := interior_subset hx
    simp [hull,he] at hx'
  have hN : 0<(S.card:ℝ) := by exact_mod_cast hSpos
  have hρ : 0<ρ := mul_pos hk hN
  have hvol : volume.real V=ρ*v := cellFamily_volume W hS hD (Subset.rfl) (Subset.rfl)
  have hVB : V⊆B := cellFamily_subset_outer W (Subset.rfl) (Subset.rfl)
  have hDmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0 := normalizedBody_mean_zero (imageD_symmetric W) a
  have hDvar : directionalMoment D a=1 := by rw [hW,ha]; norm_num
  have hD1 : ∫ x in D,⟪a,x⟫_ℝ=0 := by
    rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul] at hDmean
    exact (mul_eq_zero.mp hDmean).resolve_left (inv_pos.mpr hv).ne'
  have hD2 : (∫ x in D,⟪a,x⟫_ℝ^2)=v := by
    have h := normalizedBody_secondMoment D a
    rw [hDvar,normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul] at h
    exact by simpa [mul_one] using (inv_mul_eq_iff_eq_mul₀ hv.ne').mp h
  have hc : (∑ p∈S,⟪a,W p⟫_ℝ)=(S.card:ℝ)*c := by dsimp [c,vertexMean]; field_simp [hN.ne']
  have hσ : (∑ p∈S,(⟪a,W p⟫_ℝ-c)^2)=(S.card:ℝ)*σ := by dsimp [c,σ,vertexVariance]; field_simp [hN.ne']
  have hV1raw := cellFamily_first W hS hD hv (Subset.rfl) (Subset.rfl) a
  change (∫ x in V,⟪a,x⟫_ℝ)=k*v/2*((∑ p∈S,⟪a,W p⟫_ℝ)+S.card*(∫ x,⟪a,x⟫_ℝ ∂normalizedBody D)) at hV1raw
  rw [hDmean,mul_zero,add_zero,hc] at hV1raw
  have hV1 : (∫ x in V,⟪a,x⟫_ℝ-c/2)=0 := by
    have hi : IntegrableOn (fun x : Point (n+1)=>⟪a,x⟫_ℝ) V volume := (continuous_const.inner continuous_id).continuousOn.integrableOn_compact hV
    rw [integral_sub hi (integrableOn_const hV.measure_ne_top),integral_const,smul_eq_mul]
    have he : (volume.restrict V).real univ=volume.real V := by rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,←measureReal_def]
    rw [he,hvol,hV1raw]
    dsimp [ρ]
    ring
  have hV2 := cellFamily_centered_second W hS hfull hW S (Subset.rfl) ha c
  change (∫ x in V,(⟪a,x⟫_ℝ-c/2)^2)=k*v/4*((∑ p∈S,(⟪a,W p⟫_ℝ-c)^2)+S.card) at hV2
  rw [hσ] at hV2
  have hV2' : (∫ x in V,(⟪a,x⟫_ℝ-c/2)^2)=ρ*v/4*(σ+1) := by rw [hV2]; dsimp [ρ]; ring
  have hh := product_second_integral_bound hV hD hVB (transformed_outer_diff W) a
  rw [product_centered_moment hV a (c/2),product_centered_moment hD a 0] at hh
  simp only [sub_zero] at hh
  rw [hV1,hV2',hD1,hD2,hvol] at hh
  change 2*(ρ*v)*(ρ*v/4*(σ+1))-2*(0:ℝ)^2≤2*v*v-2*(0:ℝ)^2 at hh
  have hbound : ρ^2*(σ+1)≤4 := by
    apply (mul_le_mul_left (sq_pos_of_ne_zero hv.ne')).mp
    linarith [show v^2*(ρ^2*(σ+1))=2*(2*(ρ*v)*(ρ*v/4*(σ+1))) by ring,show v^2*4=2*(2*v*v) by ring,hh]
  change ρ*σ≤4/ρ-ρ
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ hρ).mpr
  linarith [show (ρ*σ+ρ)*ρ=ρ^2*(σ+1) by ring,hbound]

end AcuteSets
