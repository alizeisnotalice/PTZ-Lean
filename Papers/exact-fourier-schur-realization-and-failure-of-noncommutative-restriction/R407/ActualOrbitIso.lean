import R407.ActualDual
namespace R407
open MeasureTheory Set Function Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ] [Countable Γ]
local instance : MeasurableSpace Γ := ⊤
local instance : MeasurableSingletonClass Γ := ⟨fun _=>trivial⟩

def orbitMap (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d)) :
    D×Γ → RealMat d := fun p=>matrixAction ρ p.2 p.1.val

lemma orbitMap_measurable (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d)) :
    Measurable (orbitMap ρ D) := by
  apply measurable_from_prod_countable
  intro g
  exact (matrixAction_cont ρ g).measurable.comp measurable_subtype_coe

lemma orbitMap_mem (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hDX:D ⊆ nonsingular d) (p:D×Γ) :
    orbitMap ρ D p ∈ nonsingular d := by
  change Matrix.det (matrixAction ρ p.2 p.1.val) ≠ 0
  rw [matrixAction_det]
  exact hDX p.1.property

theorem orbitMap_bijective (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x) :
    Bijective (fun p:D×Γ=> (⟨orbitMap ρ D p,orbitMap_mem ρ D hDX p⟩:nonsingular d)) := by
  constructor
  · intro p q hpq
    have he:=congrArg Subtype.val hpq
    obtain ⟨r,hr,huniq⟩:= hU (orbitMap ρ D p) (orbitMap_mem ρ D hDX p)
    exact (huniq p rfl).trans (huniq q he.symm).symm
  · intro x
    obtain ⟨p,hp,_⟩ := hU x x.property
    exact ⟨p,Subtype.ext hp⟩

def orbitMeasEquiv (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hD:MeasurableSet D) (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x) :
    (D×Γ) ≃ᵐ nonsingular d := by
  let e := Equiv.ofBijective _ (orbitMap_bijective ρ D hDX hU)
  have hmeas : Measurable e :=
    (orbitMap_measurable ρ D).subtype_mk
  letI : StandardBorelSpace D := hD.standardBorel
  letI : StandardBorelSpace (nonsingular d) := (measurableSet_det_ne d).standardBorel
  have hEmb := hmeas.measurableEmbedding e.injective
  refine ⟨e,hmeas,?_⟩
  rw [← hEmb.measurable_comp_iff]
  convert measurable_id
  funext x
  exact e.apply_symm_apply x

/-- The orbit map is measure preserving for actual Lebesgue restricted to
D (subtype comap) and counting measure on Γ. -/
theorem orbitMeasEquiv_preserving (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (D:Set (RealMat d))
    (hD:MeasurableSet D) (hDX:D ⊆ nonsingular d)
    (hU:∀x ∈ nonsingular d,∃! p:D×Γ,orbitMap ρ D p=x)
    (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻x,h x ∂volume=∫⁻x in D,∑'g:Γ,h (matrixAction ρ g x) ∂volume) :
    MeasurePreserving (orbitMeasEquiv ρ D hD hDX hU)
      ((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count)
      (Measure.comap ((↑):nonsingular d → RealMat d) volume) := by
  let e := orbitMeasEquiv ρ D hD hDX hU
  refine ⟨e.measurable,?_⟩
  apply Measure.ext
  intro S hS
  let T := ((↑):nonsingular d → RealMat d) '' S
  have hT : MeasurableSet T := (MeasurableEmbedding.subtype_coe (measurableSet_det_ne d)).measurableSet_image.mpr hS
  let h : RealMat d → ℝ≥0∞ := T.indicator (fun _=>1)
  have hm : Measurable h := measurable_const.indicator hT
  have hM := hdis h hm
  have hleft : ∫⁻ x,h x ∂volume = volume T := by simp [h,lintegral_indicator hT]
  have hp : Measurable (fun p:D×Γ=>h (orbitMap ρ D p)) := hm.comp (orbitMap_measurable ρ D)
  have hprod := lintegral_prod (μ := Measure.comap ((↑):D → RealMat d) volume) (ν := (Measure.count : Measure Γ)) (fun p:D×Γ=>h (orbitMap ρ D p)) hp.aemeasurable
  simp_rw [lintegral_count] at hprod
  have hsub := lintegral_subtype_comap (μ := volume) hD (fun x=>∑'g:Γ,h (matrixAction ρ g x))
  have hright : ∫⁻ x in D,∑'g:Γ,h (matrixAction ρ g x) ∂volume =
      ∫⁻ p:D×Γ,h (orbitMap ρ D p) ∂((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count) := by
    rw [hprod,← hsub]
    rfl
  have hind : (fun p:D×Γ=>h (orbitMap ρ D p)) =
      (e⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) := by
    funext p
    have he : (e p).val=orbitMap ρ D p := rfl
    have hiff : orbitMap ρ D p ∈ T ↔ e p ∈ S := by
      rw [←he]
      exact (Subtype.val_injective.mem_set_image)
    by_cases hs:e p ∈ S
    · simp [h,Set.indicator_of_mem (hiff.mpr hs),hs]
    · simp [h,Set.indicator_of_notMem (fun ht=>hs (hiff.mp ht)),hs]
  rw [hleft,hright,hind,lintegral_indicator (e.measurable hS)] at hM
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at hM
  rw [Measure.map_apply e.measurable hS,Measure.comap_apply ((↑):nonsingular d → RealMat d) Subtype.val_injective
    (fun s hs=>(MeasurableEmbedding.subtype_coe (measurableSet_det_ne d)).measurableSet_image.mpr hs) (volume : Measure (RealMat d)) hS]
  exact hM.symm

/-- Full measure-space version of V6 Lemma 2.1 for the dual action:
    the actual product of the positive Lebesgue transversal with counting
    measure is measurably isomorphic to the nonsingular matrix space. -/
theorem actual_dual_orbit_isomorphism (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ (D:Set (RealMat d)) (e:(D×Γ) ≃ᵐ nonsingular d),
      MeasurableSet D ∧ 0 < (volume : Measure (RealMat d)) D ∧
      (∀ p:D×Γ,(e p).val = (fun i j=>betaAct (ρ p.2) p.1.val i j)) ∧
      MeasurePreserving e
        ((Measure.comap ((↑):D → RealMat d) volume).prod Measure.count)
        (Measure.comap ((↑):nonsingular d → RealMat d) volume) := by
  letI := dualRep_discrete ρ
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩ := actual_domain_exists (dualRep ρ) (dualRep_injective ρ hρ)
  let hU' : ∀ x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x := hU
  let e := orbitMeasEquiv (dualRep ρ) D hD hDX hU'
  refine ⟨D,e,hD,hpos,?_,orbitMeasEquiv_preserving _ _ _ _ _ hdis⟩
  intro p
  change matrixAction (dualRep ρ) p.2 p.1.val = _
  exact dualRep_act_eq ρ p.2 p.1.val

end
end R407
