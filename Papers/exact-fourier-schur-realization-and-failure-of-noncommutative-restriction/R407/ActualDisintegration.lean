import R407.ActualDomain
namespace R407
open MeasureTheory Set Function Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ]
variable (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
variable (D : Set (RealMat d))
variable (hD : MeasurableSet D) (hDX:D ⊆ nonsingular d)
variable (hcover : ∀x ∈ nonsingular d,∃ g:Γ,matrixAction ρ g x ∈ D)
variable (huniq : ∀x ∈ D,∀g:Γ,matrixAction ρ g x ∈ D → g = 1)

include hDX hcover in
lemma actual_domain_cover :
    (⋃ g:Γ,matrixAction ρ g '' D) = nonsingular d := by
  ext x
  constructor
  · intro hx
    obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hx
    change Matrix.det (matrixAction ρ g y) ≠ 0
    rw [matrixAction_det]
    exact hDX hy
  · intro hx
    obtain ⟨g,hg⟩ := hcover x hx
    refine mem_iUnion.mpr ⟨g⁻¹, matrixAction ρ g x,hg,?_⟩
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]

include huniq in
lemma actual_domain_disjoint :
    Pairwise (Function.onFun Disjoint (fun g:Γ=>matrixAction ρ g '' D)) := by
  intro g h hne
  change Disjoint (matrixAction ρ g '' D) (matrixAction ρ h '' D)
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy := congrArg (matrixAction ρ h⁻¹) he
  rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one,← matrixAction_mul] at hxy
  have h1 := huniq x hx (h⁻¹*g) (hxy ▸ hy)
  apply hne
  have := congrArg (fun a:Γ=>h*a) h1
  simpa [← mul_assoc] using this

include hD in
lemma actual_domain_translate_measurable (g:Γ) :
    MeasurableSet (matrixAction ρ g '' D) := (matrixAction_measEmbedding ρ g).measurableSet_image.mpr hD

lemma actual_action_preimage_translate (g:Γ) :
    matrixAction ρ g ⁻¹' (matrixAction ρ g '' D)=D :=
  (matrixAction_measEmbedding ρ g).injective.preimage_image D

include hD in
lemma actual_domain_translate_lintegral (g:Γ) (h:RealMat d → ℝ≥0∞) :
    ∫⁻ x in matrixAction ρ g '' D,h x ∂volume =
      ∫⁻ x in D,h (matrixAction ρ g x) ∂volume := by
  have hp := (matrixAction_measurePreserving ρ g).restrict_preimage
    (actual_domain_translate_measurable ρ D hD g)
  rw [actual_action_preimage_translate] at hp
  exact (hp.lintegral_comp_emb (matrixAction_measEmbedding ρ g) h).symm

include hD hDX hcover huniq in
theorem actual_domain_disintegrate [Countable Γ] (h:RealMat d → ℝ≥0∞) (hh:Measurable h) :
    ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (matrixAction ρ g x) ∂volume := by
  have hfull : (volume : Measure (RealMat d)).restrict (nonsingular d)=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_det_ne_zero d)
  calc
    _ = ∫⁻ x in nonsingular d,h x ∂volume := by rw [hfull]
    _ = ∫⁻ x in ⋃ g:Γ, matrixAction ρ g '' D,h x ∂volume := by rw [actual_domain_cover ρ D hDX hcover]
    _ = ∑' g:Γ, ∫⁻ x in matrixAction ρ g '' D,h x ∂volume :=
      lintegral_iUnion (actual_domain_translate_measurable ρ D hD) (actual_domain_disjoint ρ D huniq) h
    _ = ∑' g:Γ, ∫⁻ x in D,h (matrixAction ρ g x) ∂volume := by
      congr 1;funext g; exact actual_domain_translate_lintegral ρ D hD g h
    _ = _ := (lintegral_tsum (fun g => (hh.comp (matrixAction_cont ρ g).measurable).aemeasurable)).symm

include hD hDX hcover huniq in
lemma actual_domain_positive [Countable Γ] : 0 < (volume : Measure (RealMat d)) D := by
  by_contra! h
  have hz : (volume : Measure (RealMat d)) D=0 := le_antisymm h bot_le
  have h' := actual_domain_disintegrate ρ D hD hDX hcover huniq (fun _=>1) measurable_const
  rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure,lintegral_const,one_mul] at h'
  exact ((Measure.measure_univ_pos.mpr (by infer_instance : NeZero (volume : Measure (RealMat d))).ne).ne') h'

/-- The genuine disintegration in the paper, with positive measurable D.
All terms are actual Lebesgue lintegrals and countable sums. -/
theorem actual_domain_exists (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume : Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,matrixAction ρ p.2 p.1=x) ∧
      ∀ h:RealMat d → ℝ≥0∞,Measurable h → 
        ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (matrixAction ρ g x) ∂volume := by
  letI := countable_of_matRep ρ hρ
  obtain ⟨D,hD,hDX,hC,hU⟩ := matrix_Borel_transversal ρ hρ
  refine ⟨D,hD,hDX,actual_domain_positive ρ D hD hDX hC hU,?_,
    fun h hh=>actual_domain_disintegrate ρ D hD hDX hC hU h hh⟩
  intro x hx
  obtain ⟨g,hg⟩ := hC x hx
  let p:D×Γ := (⟨matrixAction ρ g x,hg⟩,g⁻¹)
  refine ⟨p,?_,?_⟩
  · dsimp [p]
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]
  · rintro ⟨y,k⟩ hk
    have h := congrArg (matrixAction ρ g) hk
    rw [← matrixAction_mul] at h
    have h' : g*k = 1 := hU y y.property (g*k) (h ▸ hg)
    have hkg : k=g⁻¹ := by
      have hh := congrArg (fun z:Γ=>g⁻¹*z) h'
      simpa [← mul_assoc] using hh
    apply Prod.ext
    · apply Subtype.ext
      change (y:RealMat d) = matrixAction ρ g x
      rwa [h',matrixAction_one] at h
    · exact hkg

end
end R407
