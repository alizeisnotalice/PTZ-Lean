import AcuteSets.PackingLossIdentity

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

def absoluteLoss (C : Set (Point (n+1))) (v : Point (n+1)) (t : ℝ) : ℝ :=
  volume.real (C\shiftedBody C v t)

theorem absoluteLoss_measurable {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    Measurable (fun v=>absoluteLoss C v t) := by
  by_cases hpos : 0<volume.real C
  · have h := (directionalLoss_measurable hC t).mul_const (volume.real C)
    convert h using 1
    funext v
    rw [directionalLoss_literal hC hpos,div_mul_cancel₀ _ hpos.ne']
    rfl
  · have hz : volume.real C=0 := le_antisymm (le_of_not_gt hpos) measureReal_nonneg
    have he : (fun v=>absoluteLoss C v t)=(fun _=>0) := by
      funext v
      apply le_antisymm _ measureReal_nonneg
      exact (measureReal_mono diff_subset hC.measure_ne_top).trans_eq hz
    rw [he];exact measurable_const

theorem absoluteLoss_integrable {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    Integrable (fun v=>absoluteLoss C v t) (standardGaussian (n+1)) := by
  apply (integrable_const (volume.real C)).mono' (absoluteLoss_measurable hC t).aestronglyMeasurable
  apply ae_of_all
  intro v
  change ‖absoluteLoss C v t‖≤volume.real C
  unfold absoluteLoss
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono diff_subset hC.measure_ne_top

theorem exterior_hit_absoluteLoss {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    (∫ z in Cᶜ,hitProbability C t z)=∫ v,absoluteLoss C v t ∂standardGaussian (n+1) := by
  rw [hitIntegral_fubini hC hC.measurableSet.compl]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  change volume.real (shiftedBody C (-v) t\C)=volume.real (C\shiftedBody C v t)
  have h1 := measureReal_diff_add_inter (μ:=volume) (s:=shiftedBody C (-v) t) hC.measurableSet
    (shiftedBody_compact hC (-v) t).measure_ne_top
  rw [measureReal_def (s:=shiftedBody C (-v) t),shiftedBody_volume,←measureReal_def,inter_comm] at h1
  have h2 := measureReal_diff_add_inter (μ:=volume) (s:=C) (shiftedBody_compact hC v t).measurableSet hC.measure_ne_top
  have he := overlapBody_reverse_volume (C:=C) v t
  have he' : volume.real (C∩shiftedBody C v t)=volume.real (C∩shiftedBody C (-v) t) := congrArg ENNReal.toReal he
  linarith

theorem shiftedBody_double (C : Set (Point (n+1))) (v : Point (n+1)) (t : ℝ) :
    shiftedBody ((2:ℝ) • C) v t=(2:ℝ) • shiftedBody C v (t/2) := by
  ext x;constructor
  · rintro ⟨u,hu,w,⟨z,hz,rfl⟩,rfl⟩
    have h := mem_singleton_iff.mp hu;subst u
    exact ⟨(t/2) • v+z,⟨(t/2) • v,mem_singleton _,z,hz,rfl⟩,by module⟩
  · rintro ⟨y,⟨u,hu,z,hz,rfl⟩,rfl⟩
    have h := mem_singleton_iff.mp hu;subst u
    exact ⟨t • v,mem_singleton _,(2:ℝ) • z,smul_mem_smul_set hz,by module⟩

theorem absoluteLoss_double (C : Set (Point (n+1))) (v : Point (n+1)) (t : ℝ) :
    absoluteLoss ((2:ℝ) • C) v t=(2:ℝ)^(n+1)*absoluteLoss C v (t/2) := by
  unfold absoluteLoss
  rw [shiftedBody_double]
  have he : (2:ℝ) • C\(2:ℝ) • shiftedBody C v (t/2)=(2:ℝ) • (C\shiftedBody C v (t/2)) :=
    (Set.image_diff (smul_right_injective (Point (n+1)) (show (2:ℝ)≠0 by norm_num)) C (shiftedBody C v (t/2))).symm
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg _ (by norm_num),
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def]

theorem hitProbability_mono {A B : Set (Point (n+1))} (h : A⊆B) (t : ℝ) (x : Point (n+1)) :
    hitProbability A t x≤hitProbability B t x := measureReal_mono (preimage_mono h)

theorem outer_heat_loss_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hpos : 0<volume.real (secondBody W lam S)) {t : ℝ} (ht : 0≤t) :
    (∫ z in ((2:ℝ) • secondOuter W lam S)ᶜ,hitProbability ((2:ℝ) • secondOuter W lam S) t z)≤
      ((2:ℝ)^(n+1)*volume.real (secondBody W lam S))*heatEntry (secondBody W lam S) (t/2) := by
  let E := secondOuter W lam S
  let C := secondBody W lam S
  have hE := secondOuter_compact W lam (S:=S)
  have hC := secondBody_compact W lam (S:=S)
  rw [exterior_hit_absoluteLoss (hE.smul 2)]
  have hh (v : Point (n+1)) : absoluteLoss ((2:ℝ) • E) v t≤(2:ℝ)^(n+1)*absoluteLoss C v (t/2) := by
    rw [absoluteLoss_double]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold absoluteLoss
    exact ENNReal.toReal_mono (measure_ne_top_of_subset diff_subset hC.measure_ne_top)
      (chord_loss_compare hE hC (secondOuter_convex W lam) (secondBody_convex W lam) (secondOuter_half_diff W hlam (S:=S)).le v (by positivity))
  have h := integral_mono (absoluteLoss_integrable (hE.smul 2) t)
    ((absoluteLoss_integrable hC (t/2)).const_mul ((2:ℝ)^(n+1))) hh
  rw [integral_const_mul] at h
  have he : (∫ v,absoluteLoss C v (t/2) ∂standardGaussian (n+1))=
      volume.real C*heatEntry C (t/2) := by
    rw [heatEntry_eq_expectation hC hpos,←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    change absoluteLoss C v (t/2)=volume.real C*directionalLoss C v (t/2)
    rw [directionalLoss_literal hC hpos,absoluteLoss]
    field_simp [hpos.ne'] <;> dsimp only [C] <;> ring
  rw [he,←mul_assoc] at h
  exact h

/-- Actual missing packing volume plus true outer translation loss
bounds the original normalized packing loss. -/
theorem packing_loss_upper (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) (hpos : 0<volume.real (secondBody W lam S))
    {t : ℝ} (ht : 0≤t) :
    packingLoss W lam S t≤1-packingRho S+heatEntry (secondBody W lam S) (t/2) := by
  let C := secondBody W lam S
  let E := secondOuter W lam S
  let V := packingUnion W lam S
  let P := (2:ℝ) • E
  let D := (2:ℝ)^(n+1)*volume.real C
  have hD : 0<D := by dsimp [D]; positivity
  have hC := secondBody_compact W lam (S:=S)
  have hE := secondOuter_compact W lam (S:=S)
  have hP := hE.smul (2:ℝ)
  have hV := packingUnion_compact W lam S
  have hsub : V⊆P := packingUnion_subset_outer W hlam
  have hsplit : Vᶜ=(P\V)∪Pᶜ := by
    ext x
    constructor
    · intro h;by_cases hx : x∈P
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr hx
    · rintro (h|h)
      · exact h.2
      · exact fun hx=>h (hsub hx)
  have hdis : Disjoint (P\V) Pᶜ := disjoint_compl_right.mono_left diff_subset
  have hi1 := hitProbability_integrable hV (hP.measurableSet.diff hV.measurableSet) t
  have hi2 := hitProbability_integrable hV hP.measurableSet.compl t
  have h1 : (∫ z in P\V,hitProbability V t z)≤volume.real (P\V) := by
    have h := integral_mono hi1 (integrableOn_const (measure_ne_top_of_subset diff_subset hP.measure_ne_top)) (hitProbability_le_one V t)
    rwa [setIntegral_const,smul_eq_mul,mul_one] at h
  have h2 : (∫ z in Pᶜ,hitProbability V t z)≤∫ z in Pᶜ,hitProbability P t z :=
    integral_mono hi2 (hitProbability_integrable hP hP.measurableSet.compl t) (hitProbability_mono hsub t)
  have hvol : volume.real (P\V)≤D*(1-packingRho S) := by
    rw [measureReal_diff hsub hV.measurableSet hP.measure_ne_top]
    have hPvol : volume.real P=(2:ℝ)^(n+1)*volume.real E := by
      rw [measureReal_def,Measure.addHaar_smul_of_nonneg _ (by norm_num),
        finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←measureReal_def]
    have hVvol := packingUnion_volume W hlam hS
    have hEvol := secondOuter_volume_le W hlam (S:=S)
    rw [hPvol,hVvol]
    have h := mul_le_mul_of_nonneg_left hEvol (by positivity : 0≤(2:ℝ)^(n+1))
    have he : D*(1-packingRho S)=(2:ℝ)^(n+1)*volume.real C-(S.card:ℝ)*volume.real C := by unfold D packingRho;field_simp;ring
    rw [he]
    exact sub_le_sub_right h _
  unfold packingLoss
  change (∫ z in Vᶜ,hitProbability V t z)/D≤_
  apply (div_le_iff₀ hD).mpr
  rw [hsplit,setIntegral_union hdis hP.measurableSet.compl hi1 hi2]
  have hh := add_le_add (h1.trans hvol) (h2.trans (outer_heat_loss_bound W hlam hpos ht))
  exact hh.trans_eq (by change D*(1-packingRho S)+D*heatEntry C (t/2)=_;ring)

end AcuteSets
