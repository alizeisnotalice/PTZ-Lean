import R136.CanonicalHausdorffDiffuse
import R136.ActualDiffuseDetachment
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Actual Lebesgue absolutely continuous variation (Radon-Nikodym part). -/
def actualACMass {d:ℕ} (μ:Measure (BVSpace d)):Measure (BVSpace d):=
  volume.withDensity (μ.rnDeriv volume)

/-- Canonical diffuse singular variation: the largest singular submeasure
annihilating every finite codimension-one Hausdorff-measure set. Equivalently
this is the usual BV Cantor variation after identification of the jump part. -/
def actualCantorMass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):Measure (BVSpace d):=
  HdiffusePart (μ.singularPart volume) n

lemma actualACMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:actualACMass μ≤μ:=
  Measure.withDensity_rnDeriv_le μ volume

lemma actualCantorMass_le {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):actualCantorMass μ n≤μ:=
  (HdiffusePart_le _ _).trans (μ.singularPart_le volume)

lemma actualACMass_ac {d:ℕ} (μ:Measure (BVSpace d)):actualACMass μ≪volume:=
  withDensity_absolutelyContinuous _ _

lemma actualCantorMass_singular {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ):
    actualCantorMass μ n⟂ₘ volume:=
  (μ.mutuallySingular_singularPart volume).mono_ac (Measure.absolutelyContinuous_of_le (HdiffusePart_le _ n)) AbsolutelyContinuous.rfl

lemma actualCantorMass_null {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (S:Set (BVSpace d)) (hS:μH[(n:ℝ)] S<⊤):actualCantorMass μ n S=0:=
  HdiffusePart_null _ _ S hS

lemma submeasure_singular_le_part {d:ℕ} {μ ν:Measure (BVSpace d)} [IsFiniteMeasure μ]
    (hν:ν≤μ) (hSing:ν⟂ₘ volume):ν≤μ.singularPart volume:=by
  obtain ⟨S,hSm,hS,hV⟩:=hSing
  have hEq:ν.restrict Sᶜ=ν:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];simpa using hS)
  have hAC:actualACMass μ Sᶜ=0:=actualACMass_ac μ hV
  have hA0:(actualACMass μ).restrict Sᶜ=0:=Measure.restrict_eq_zero.mpr hAC
  calc
    ν=ν.restrict Sᶜ:=hEq.symm
    _≤μ.restrict Sᶜ:=Measure.restrict_mono (le_refl _) hν
    _=(actualACMass μ+μ.singularPart volume).restrict Sᶜ:=by rw [actualACMass,Measure.rnDeriv_add_singularPart]
    _=(μ.singularPart volume).restrict Sᶜ:=by rw [Measure.restrict_add,hA0,zero_add]
    _≤_:=Measure.restrict_le_self

lemma actualCantorMass_maximal {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (n:ℕ)
    (ν:Measure (BVSpace d)) (hν:ν≤μ) (hSing:ν⟂ₘ volume)
    (hH:∀ A:Set (BVSpace d),μH[(n:ℝ)] A<⊤→ν A=0):ν≤actualCantorMass μ n:=
  HdiffusePart_maximal _ _ ν (submeasure_singular_le_part hν hSing) hH

/-- Canonical actual Cantor variation is invariant under absolute value. -/
theorem actualCantorMass_absolute_eq {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume)
    (G:PolarGradient univ u) (H:PolarGradient univ (fun y=>|u y|)):
    haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
    haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
    actualCantorMass G.mass n=actualCantorMass H.mass n:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let S:=strongContinuityLocus u
  have he:=absolute_mass_eq_strongLocus hu G H
  apply le_antisymm
  · apply actualCantorMass_maximal H.mass n _ ?_ (actualCantorMass_singular G.mass n) (actualCantorMass_null G.mass n)
    let ν:=actualCantorMass G.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null G.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤G.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le G.mass n)
      _=H.mass.restrict S:=he
      _≤_:=Measure.restrict_le_self
  · apply actualCantorMass_maximal G.mass n _ ?_ (actualCantorMass_singular H.mass n) (actualCantorMass_null H.mass n)
    let ν:=actualCantorMass H.mass n
    have hAe:∀ᵐ x ∂ν,x∈S:=actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null H.mass n)
    calc
      ν=ν.restrict S:=(Measure.restrict_eq_self_of_ae_mem hAe).symm
      _≤H.mass.restrict S:=Measure.restrict_mono (le_refl _) (actualCantorMass_le H.mass n)
      _=G.mass.restrict S:=he.symm
      _≤_:=Measure.restrict_le_self

end
end R136
