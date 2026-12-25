import R407.ActualHaarSimpleConvolution
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

/-- The actual spatial unitary on the regular Haar Hilbert space is the
literal countable matrix coefficient field, with inverted column label
in the untouched representation-multiplicity coordinate. -/
theorem actualOrbitField_ae (f:HaarHilbert (actualHaar ρ)):
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>actualHaarField ρ f p.1.1.val p.1.2 p.2⁻¹ :=by
  have h1:=actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis f
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae (actualGroupPartialFourier_ae ρ f)
  filter_upwards [h1,h2] with p hp1 hp2
  rw [hp1,hp2]
  simp [fullOrbitCoords,actualHaarField,actualField]

include hD in
lemma orbitDomain_subtype_preserving:MeasurePreserving ((↑):D→RealMat d) (orbitDomainMeasure D) (volume.restrict D):=
  ⟨measurable_subtype_coe,map_comap_subtype_coe hD (volume:Measure (RealMat d))⟩

variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

/-- Every finite simple field is represented literally by the actual
spatial Haar unitary, not merely as a collection of independent coefficient
a.e. equalities. -/
theorem actualOrbitField_on_simple (q:FiniteCoreSimple (Γ:=Γ) D):
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis (actualHaarCoreMap ρ D hD e he hdis q):((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>q.val p.1.1 (p.1.2,p.2⁻¹):=by
  letI:SigmaFinite (orbitDomainMeasure D):=by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let f:=actualHaarCoreVector ρ D hD e he hdis q
  have hf:=actualOrbitField_ae D hD ρ hDX hU hdis f
  change (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:((D×Γ)×Γ)→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>q.val p.1.1 (p.1.2,p.2⁻¹)
  have ha (t s:Γ): (fun x:D=>actualHaarField ρ f x.val t s)=ᵐ[orbitDomainMeasure D] fun x=>coreRawField D q.val x.val t s:=
    (orbitDomain_subtype_preserving D hD).quasiMeasurePreserving.ae (actualHaarCoreVector_spec ρ D hD e he hdis q t s)
  have h1 (t s:Γ):(fun x:D=>actualHaarField ρ f x.val t s)=ᵐ[orbitDomainMeasure D] fun x=>q.val x (t,s):=by
    filter_upwards [ha t s] with x hx
    exact hx.trans (coreRawField_inside D q.val x t s)
  have hAll:∀ᵐ x:D∂orbitDomainMeasure D,∀t s:Γ,actualHaarField ρ f x.val t s=q.val x (t,s):=
    ae_all_iff.mpr (fun t=>ae_all_iff.mpr (h1 t))
  have hLift1:∀ᵐ x:D×Γ∂(orbitDomainMeasure D).prod (Measure.count:Measure Γ),
      ∀t s:Γ,actualHaarField ρ f x.1.val t s=q.val x.1 (t,s):=
    Measure.quasiMeasurePreserving_fst.ae hAll
  have hLift2:∀ᵐ x:(D×Γ)×Γ∂orbitProductMeasure D,∀t s:Γ,
      actualHaarField ρ f x.1.1.val t s=q.val x.1.1 (t,s):=Measure.quasiMeasurePreserving_fst.ae hLift1
  refine hf.trans ?_
  exact hLift2.mono (fun x hx=>hx x.1.2 x.2⁻¹)

end
end R407
