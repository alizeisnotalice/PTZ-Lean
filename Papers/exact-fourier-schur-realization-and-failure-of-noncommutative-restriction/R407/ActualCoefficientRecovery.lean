import R407.ActualFourierCovariance
import R407.ActualOrbitIso
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)

def recoveredCoeff {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (Y:RealMat d → Γ → Γ → ℂ) (g:Γ) (ξ:RealMat d) : ℂ :=
  if h:ξ∈nonsingular d then
    let p:=e.symm ⟨ξ,h⟩
    Y p.1.val p.2 (g⁻¹*p.2)
  else 0

lemma recoveredCoeff_measurable {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (Y:RealMat d → Γ → Γ → ℂ) (hY:∀t s,Measurable (fun x=>Y x t s)) (g:Γ) :
    Measurable (recoveredCoeff e Y g) := by
  have h : Measurable (fun p:D×Γ=>Y p.1.val p.2 (g⁻¹*p.2)) := by
    apply measurable_from_prod_countable
    intro t
    exact (hY t (g⁻¹*t)).comp measurable_subtype_coe
  exact Measurable.dite (h.comp e.symm.measurable) measurable_const (measurableSet_det_ne d)

lemma recoveredCoeff_exact {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
    (Y:RealMat d → Γ → Γ → ℂ) (x:D) (t s:Γ) :
    actualField ρ (recoveredCoeff e Y) x.val t s=Y x.val t s := by
  unfold actualField
  rw [←he (x,t)]
  unfold recoveredCoeff
  rw [dif_pos (e (x,t)).property]
  change Y (e.symm (e (x,t))).1.val (e.symm (e (x,t))).2
     ((t*s⁻¹)⁻¹*(e.symm (e (x,t))).2)=_
  rw [MeasurableEquiv.symm_apply_apply]
  have ht : (t*s⁻¹)⁻¹*t=s := by group
  simp only [ht]

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Recovery for every measurable square-integrable countable matrix field.
No finite-dimensional surrogate, artificial Fourier norm, or coefficient
inversion postulate appears. Stronger than the finite matrix core in §3.1. -/
theorem actual_coefficient_recovery {D:Set (RealMat d)} (hD:MeasurableSet D)
    (e:D×Γ ≃ᵐ nonsingular d)
    (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (Y:RealMat d→Γ→Γ→ℂ) (hY:∀t s,Measurable (fun x=>Y x t s))
    (hE:∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume<∞) :
    ∃f:HaarHilbert (actualHaar ρ), ∀t s:Γ,
      (fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
        =ᵐ[volume.restrict D] (fun x=>Y x t s) := by
  let a:=recoveredCoeff e Y
  have ha:∀g,Measurable (a g):=recoveredCoeff_measurable e Y hY
  have hexact:∀x∈D,∀t s,actualField ρ a x t s=Y x t s :=
    fun x hx t s=>recoveredCoeff_exact ρ e he Y ⟨x,hx⟩ t s
  have hfin:∑'g:Γ,∫⁻ ξ,‖a g ξ‖ₑ^2 ∂volume<∞ := by
    rw [←actual_field_energy ρ D hdis a ha]
    have hEq:(∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume)=
         ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      simp_rw [hexact x hx]
    rwa [hEq]
  let A:RealMat d×Γ → ℂ:=fun p=>a p.2 p.1
  have hA:Measurable A := measurable_from_prod_countable ha
  have hAenergy:∫⁻p,‖A p‖ₑ^2 ∂((volume:Measure (RealMat d)).prod Measure.count)<∞ := by
    rw [lintegral_prod_symm _ (hA.enorm.pow_const 2).aemeasurable,lintegral_count]
    exact hfin
  let hmem:=memLp2_of_energy hA hAenergy
  let U:=actualGroupPartialFourier ρ
  let f:=U.symm (hmem.toLp A)
  have heA:(U f:RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] A := by
    change (U (U.symm (hmem.toLp A)):RealMat d×Γ → ℂ)=ᵐ[_] A
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hmem.coeFn_toLp
  have hcoeff:∀g:Γ,(partialCoefficients d (actualHaarToProduct ρ f) g:RealMat d→ℂ)=ᵐ[volume] a g := by
    have h := (actualGroupPartialFourier_ae ρ f).symm.trans heA
    exact (counted_ae_eq volume
      (measurable_from_prod_countable (fun g=>(Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) g)).measurable))
      hA).mp h
  refine ⟨f,fun t s=>?_⟩
  have hp:MeasurePreserving (realDualAct ρ t) volume volume:=betaAct_measurePreserving (ρ t)
  have ht:=hp.quasiMeasurePreserving.ae (hcoeff (t*s⁻¹))
  have htr := ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D)) ht
  filter_upwards [htr,ae_restrict_mem hD] with x hx hxD
  change partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t x) = Y x t s
  rw [show partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t x) =
      a (t*s⁻¹) (realDualAct ρ t x) from hx]
  exact hexact x hxD t s

/-- The full Borel inverse for actual Haar Plancherel fields. The domain
is selected by the genuine closed-discrete action rather than supplied
as an extra substantive assumption. -/
theorem actual_all_field_recovery (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d), MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume:Measure (RealMat d)) D ∧
      (∀f:HaarHilbert (actualHaar ρ),
        ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
          (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
        ENNReal.ofReal (‖f‖^2)) ∧
      (∀Y:RealMat d→Γ→Γ→ℂ, (∀t s,Measurable (fun x=>Y x t s)) →
        (∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume<∞) →
        ∃f:HaarHilbert (actualHaar ρ),∀t s:Γ,
          (fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
            =ᵐ[volume.restrict D] (fun x=>Y x t s)) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩:=actual_dual_domain_exists ρ hρ
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x := by
    simpa only [orbitMap,dualRep_act_eq] using hU
  let v := Equiv.ofBijective _ (orbitMap_bijective (dualRep ρ) D hDX hU')
  have hv : ∀p:D×Γ,(v p : nonsingular d).val=realDualAct ρ p.2 p.1.val := by
    intro p
    exact dualRep_act_eq ρ p.2 p.1.val
  have hvm : Measurable v := by
    apply Measurable.subtype_mk
    apply measurable_from_prod_countable
    intro t
    simpa only [orbitMap,dualRep_act_eq,Function.comp_def,realDualAct] using (realDualAct_measurable ρ t).comp measurable_subtype_coe
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  letI : StandardBorelSpace (nonsingular d) := (measurableSet_det_ne d).standardBorel
  let e : D×Γ ≃ᵐ nonsingular d := ⟨v,hvm,by
    rw [← (hvm.measurableEmbedding v.injective).measurable_comp_iff]
    convert measurable_id
    funext x
    exact v.apply_symm_apply x⟩
  refine ⟨D,hD,hDX,hpos,fun f=>?_,fun Y hY hE=>actual_coefficient_recovery ρ hD e hv hdis Y hY hE⟩
  rw [actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f),LinearIsometryEquiv.norm_map]

end
end R407
