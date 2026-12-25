import R407.ActualFieldEnergy
import R407.ActualDual
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def actualHaarToProduct : HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  (lpPullbackEquiv (actualGMeasEquiv ρ) (actualHaar_coords ρ)).symm

def actualGroupPartialFourier : HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  (actualHaarToProduct ρ).trans (partialFourierProduct d)

theorem actualGroupPartialFourier_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualGroupPartialFourier ρ f : RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count]
      fun p=>partialCoefficients d (actualHaarToProduct ρ f) p.2 p.1 :=
  partialFourierProduct_ae d (actualHaarToProduct ρ f)

/-- No conditional domain or energy hypothesis remains: the actual Haar
Hilbert norm is exactly the integrated square of the actual Fourier field
entries over a positive Borel fundamental domain. This is the group-level
version of Equation (3.4) of the paper, on all actual Haar L² vectors. -/
theorem actual_Haar_Plancherel_field (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume:Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) ∧
      ∀f:HaarHilbert (actualHaar ρ),
        ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
          (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
        ENNReal.ofReal (‖f‖^2) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩ := actual_dual_domain_exists ρ hρ
  refine ⟨D,hD,hDX,hpos,hU,?_⟩
  intro f
  rw [actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f),LinearIsometryEquiv.norm_map]

end
end R407
