import AcuteSets.CellFamilies
import AcuteSets.ArrowLiteral

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- The literal directed matching endpoint hypotheses, with no separate
geometric cone assumption. -/
def IsDirectedMatching (S : Finset (Point (n+1))) (E : Finset (Point (n+1)×Point (n+1))) : Prop :=
  (∀ e∈E,e.1∈S ∧ e.2∈S ∧ e.1≠e.2) ∧
  (E : Set (Point (n+1)×Point (n+1))).PairwiseDisjoint (fun e=>({e.1,e.2}:Finset (Point (n+1))))

/-- The integrated cap result in actual unnormalized Lebesgue notation. -/
theorem compact_cap_integral_bound {A G B D : Set (Point (n+1))}
    (hA : IsCompact A) (hG : IsCompact G) (hD : IsCompact D)
    (hApos : 0<volume.real A) (hDpos : 0<volume.real D)
    (hAG : volume.real A=volume.real G) (hAD : volume.real A≤volume.real D)
    (hAB : A⊆B) (hGB : G⊆B) (hBD : B-B=(2:ℝ) • D)
    {a : Point (n+1)} (ha : ‖a‖=1) (hmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0) :
    (1/volume.real D)*((∫ x in A,⟪a,x⟫_ℝ)-(∫ x in G,⟪a,x⟫_ℝ))≤∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody D := by
  have h := compact_cap_mean_bound hA hG hD hApos hDpos hAG hAD hAB hGB hBD ha hmean
  have he (C : Set (Point (n+1))) : (∫ x,⟪a,x⟫_ℝ ∂normalizedBody C)=(volume.real C)⁻¹*(∫ x in C,⟪a,x⟫_ℝ) := by
    rw [normalizedBody,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul]
  rw [he A,he G,←hAG] at h
  have hre : volume.real A/volume.real D*((volume.real A)⁻¹*(∫ x in A,⟪a,x⟫_ℝ)-
      (volume.real A)⁻¹*(∫ x in G,⟪a,x⟫_ℝ)) =
      (1/volume.real D)*((∫ x in A,⟪a,x⟫_ℝ)-(∫ x in G,⟪a,x⟫_ℝ)) := by
    field_simp [hApos.ne',hDpos.ne'] <;> ring
  rwa [hre] at h

/-- Actual projected-length bound after the endpoint partition. The two
compact volume subfamilies are explicitly built out of original cells,
including every unmatched vertex split by the prescribed direction. -/
theorem partition_projected_length (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1), directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (P Q U : Finset (Point (n+1))) (hP : P⊆S) (hQ : Q⊆S) (hU : U⊆S)
    (hPU : Disjoint P U) (hQU : Disjoint Q U) (hPQ : P.card=Q.card)
    (hcard : P.card+Q.card+U.card=S.card) (hSpos : 0<S.card)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    ((1/2:ℝ)^(n+1))*((∑ q∈Q,⟪a,W q⟫_ℝ)-(∑ p∈P,⟪a,W p⟫_ℝ)) ≤
      (2-((1/2:ℝ)^(n+1))*S.card+((1/2:ℝ)^(n+1))*(2*P.card))*Real.sqrt 3/2 := by
  let D := W '' differenceBody S
  let B := W '' outerBody S
  let DP := positiveHalf D a
  let DM := negativeHalf D a
  let k := (1/2:ℝ)^(n+1)
  let v := volume.real D
  let M := ∫ x,|⟪a,x⟫_ℝ| ∂normalizedBody D
  have hD : IsCompact D := D_compact.image W.continuous
  have hDv : Convex ℝ D := D_convex.linear_image W.toLinearMap
  have hDpos : 0<v := imageD_positive W hfull
  have hDsym : -D=D := imageD_symmetric W
  have hDmean : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody D=0 := normalizedBody_mean_zero hDsym a
  have hM : M≤Real.sqrt 3/2 := actual_abs_moment_bound hD hDv hDpos hDsym hW ha
  have hk : 0<k := by dsimp [k]; positivity
  have hDP : IsCompact DP := positiveHalf_compact hD a
  have hDM : IsCompact DM := negativeHalf_compact hD a
  have hDPh : DP⊆D := inter_subset_left
  have hDMh : DM⊆D := inter_subset_left
  have hv := halfBody_volume hD hDsym ha
  have hvP : volume.real DP=v/2 := hv.1
  have hvM : volume.real DM=v/2 := hv.2
  have hDPpos : 0<volume.real DP := by rw [hvP]; positivity
  have hDMpos : 0<volume.real DM := by rw [hvM]; positivity
  have hhalf := halfBody_normalized_first hD hDpos hDsym ha
  have hmeanP : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody DP=M := hhalf.1
  have hmeanM : ∫ x,⟪a,x⟫_ℝ ∂normalizedBody DM=-M := hhalf.2
  let A1 := cellFamily W D Q
  let A2 := cellFamily W DP U
  let G1 := cellFamily W D P
  let G2 := cellFamily W DM U
  let A := A1∪A2
  let G := G1∪G2
  have hA1 : IsCompact A1 := cellFamily_compact W hD Q
  have hA2 : IsCompact A2 := cellFamily_compact W hDP U
  have hG1 : IsCompact G1 := cellFamily_compact W hD P
  have hG2 : IsCompact G2 := cellFamily_compact W hDM U
  have hA : IsCompact A := hA1.union hA2
  have hG : IsCompact G := hG1.union hG2
  have hAae : AEDisjoint volume A1 A2 := cellFamilies_disjoint_ae W hS (Subset.rfl) hDPh hQ hU hQU
  have hGae : AEDisjoint volume G1 G2 := cellFamilies_disjoint_ae W hS (Subset.rfl) hDMh hP hU hPU
  have hAcv : volume.real A=k*v*((Q.card:ℝ)+U.card/2) := by
    change volume.real (A1∪A2)=_
    rw [measureReal_union₀ hA2.measurableSet.nullMeasurableSet hAae hA1.measure_ne_top hA2.measure_ne_top]
    change volume.real (cellFamily W D Q)+volume.real (cellFamily W DP U)=_
    rw [cellFamily_volume W hS hD (Subset.rfl) hQ,cellFamily_volume W hS hDP hDPh hU,hvP]
    change k*Q.card*v+k*U.card*(v/2)=_
    ring
  have hGcv : volume.real G=k*v*((P.card:ℝ)+U.card/2) := by
    change volume.real (G1∪G2)=_
    rw [measureReal_union₀ hG2.measurableSet.nullMeasurableSet hGae hG1.measure_ne_top hG2.measure_ne_top]
    change volume.real (cellFamily W D P)+volume.real (cellFamily W DM U)=_
    rw [cellFamily_volume W hS hD (Subset.rfl) hP,cellFamily_volume W hS hDM hDMh hU,hvM]
    change k*P.card*v+k*U.card*(v/2)=_
    ring
  have hAG : volume.real A=volume.real G := by rw [hAcv,hGcv,hPQ]
  have hcardR : (P.card:ℝ)+Q.card+U.card=S.card := by exact_mod_cast hcard
  have hPQ' : (P.card:ℝ)=Q.card := by exact_mod_cast hPQ
  have hApos : 0<volume.real A := by
    rw [hAcv,show (Q.card:ℝ)+U.card/2=(S.card:ℝ)/2 by linarith]
    positivity
  have hAB : A⊆B := union_subset (cellFamily_subset_outer W (Subset.rfl) hQ) (cellFamily_subset_outer W hDPh hU)
  have hGB : G⊆B := union_subset (cellFamily_subset_outer W (Subset.rfl) hP) (cellFamily_subset_outer W hDMh hU)
  have hAD : volume.real A≤v := (measureReal_mono hAB ((B_compact (S:=S)).image W.continuous).measure_ne_top).trans (transformed_outer_volume_le W)
  have hcap := compact_cap_integral_bound hA hG hD hApos hDpos hAG hAD hAB hGB (transformed_outer_diff W) ha hDmean
  have hIA1 := cellFamily_first W hS hD hDpos (Subset.rfl) hQ a
  have hIG1 := cellFamily_first W hS hD hDpos (Subset.rfl) hP a
  have hIA2 := cellFamily_first W hS hDP hDPpos hDPh hU a
  have hIG2 := cellFamily_first W hS hDM hDMpos hDMh hU a
  rw [hDmean,mul_zero,add_zero] at hIA1 hIG1
  rw [hvP,hmeanP] at hIA2
  rw [hvM,hmeanM] at hIG2
  have hi (C : Set (Point (n+1))) (hC : IsCompact C) : IntegrableOn (fun x=>⟪a,x⟫_ℝ) C volume :=
    (continuous_const.inner continuous_id).continuousOn.integrableOn_compact hC
  have hIA : (∫ x in A,⟪a,x⟫_ℝ)=k*v/2*(∑ q∈Q,⟪a,W q⟫_ℝ)+k*(v/2)/2*((∑ p∈U,⟪a,W p⟫_ℝ)+U.card*M) := by
    change (∫ x in A1∪A2,⟪a,x⟫_ℝ)=_
    rw [integral_union_ae hAae hA2.measurableSet.nullMeasurableSet (hi A1 hA1) (hi A2 hA2)]
    exact congrArg₂ (·+·) hIA1 hIA2
  have hIG : (∫ x in G,⟪a,x⟫_ℝ)=k*v/2*(∑ p∈P,⟪a,W p⟫_ℝ)+k*(v/2)/2*((∑ p∈U,⟪a,W p⟫_ℝ)+U.card*(-M)) := by
    change (∫ x in G1∪G2,⟪a,x⟫_ℝ)=_
    rw [integral_union_ae hGae hG2.measurableSet.nullMeasurableSet (hi G1 hG1) (hi G2 hG2)]
    exact congrArg₂ (·+·) hIG1 hIG2
  have he : (1/v)*((∫ x in A,⟪a,x⟫_ℝ)-(∫ x in G,⟪a,x⟫_ℝ))=
      k/2*((∑ q∈Q,⟪a,W q⟫_ℝ)-(∑ p∈P,⟪a,W p⟫_ℝ))+k*U.card*M/2 := by
    rw [hIA,hIG]
    field_simp [hDpos.ne'] <;> ring
  change (1/v)*((∫ x in A,⟪a,x⟫_ℝ)-(∫ x in G,⟪a,x⟫_ℝ))≤M at hcap
  rw [he] at hcap
  have hpack := packing_card_of_full_hull hS hfull
  have hkS : k*S.card≤1 := by
    have hh := mul_le_mul_of_nonneg_left hpack hk.le
    have hre : k*(2:ℝ)^(n+1)=1 := by dsimp [k]; rw [←mul_pow]; norm_num
    rwa [hre] at hh
  have hUcard : (U.card:ℝ)≤S.card := by exact_mod_cast Finset.card_le_card hU
  have hkU : k*U.card≤1 := (mul_le_mul_of_nonneg_left hUcard hk.le).trans hkS
  have hcmp : k*((∑ q∈Q,⟪a,W q⟫_ℝ)-(∑ p∈P,⟪a,W p⟫_ℝ))≤(2-k*U.card)*M := by linarith
  have hc : 2-k*U.card=2-k*S.card+k*(2*P.card) := by rw [←hcardR,←hPQ']; ring
  have hh := hcmp.trans (mul_le_mul_of_nonneg_left hM (by linarith [hkU]))
  rw [hc] at hh
  change k*((∑ q∈Q,⟪a,W q⟫_ℝ)-(∑ p∈P,⟪a,W p⟫_ℝ))≤_
  convert hh using 1 <;> ring

end AcuteSets
