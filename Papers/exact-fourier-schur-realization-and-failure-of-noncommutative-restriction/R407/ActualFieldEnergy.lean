import R407.ActualPartialFourier
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable (d:ℕ)

def fourierFiberIso : FiberFamily (I:=Γ) (volume:Measure (RealMat d)) →ₗᵢ[ℂ]
    FiberFamily (I:=Γ) (volume:Measure (RealMat d)) where
  toFun f := ⟨fun i=>matFourierL2 d (f i),memℓp_gen (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp f).summable (by norm_num : 0<(2:ℝ≥0∞).toReal))⟩
  map_add' f g := by
    apply lp.ext
    funext i
    change matFourierL2 d (f i+g i)=matFourierL2 d (f i)+matFourierL2 d (g i)
    exact (matFourierL2 d).map_add _ _
  map_smul' c f := by
    apply lp.ext
    funext i
    change matFourierL2 d (c•f i)=c•matFourierL2 d (f i)
    exact (matFourierL2 d).map_smul _ _
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num:0<(2:ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num:0<(2:ℝ≥0∞).toReal)]
    have he : (∑' i:Γ, ‖matFourierL2 d (f i)‖^(2:ℝ≥0∞).toReal) =
        ∑' i:Γ, ‖f i‖^(2:ℝ≥0∞).toReal := by
      simp only [LinearIsometryEquiv.norm_map]
    change ((∑'i:Γ,‖matFourierL2 d (f i)‖^(2:ℝ≥0∞).toReal):ℝ)^(1/(2:ℝ≥0∞).toReal) =
      ((∑'i:Γ,‖f i‖^(2:ℝ≥0∞).toReal):ℝ)^(1/(2:ℝ≥0∞).toReal)
    rw [he]

lemma fourierFiberIso_surjective :
    Function.Surjective (fourierFiberIso (Γ:=Γ) d) := by
  intro f
  refine ⟨⟨fun i=>(matFourierL2 d).symm (f i),memℓp_gen (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal))⟩,?_⟩
  apply lp.ext
  funext i
  change matFourierL2 d ((matFourierL2 d).symm (f i))=f i
  exact (matFourierL2 d).apply_symm_apply (f i)

def fourierFiberEquiv : FiberFamily (I:=Γ) (volume:Measure (RealMat d)) ≃ₗᵢ[ℂ]
    FiberFamily (I:=Γ) (volume:Measure (RealMat d)) :=
  LinearIsometryEquiv.ofSurjective (fourierFiberIso d) (fourierFiberIso_surjective d)

def partialFourierProduct :
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) ≃ₗᵢ[ℂ] ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  ((assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).symm.trans (fourierFiberEquiv d)).trans
    (assembleCountEquiv (I:=Γ) volume)

lemma assemble_fiberFamily (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    assembleCountEquiv volume (fiberFamily volume f)=f := by
  apply Lp.ext
  have h1:=assembleCountL2_ae volume (fiberFamily volume f)
  have h2:familyFun volume (fiberFamily volume f)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] f := by
    apply (counted_ae_eq volume (familyFun_measurable volume _) (Lp.stronglyMeasurable f).measurable).mpr
    intro i
    exact fiberLp_ae volume f i
  exact h1.trans h2

def partialCoefficients (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) : MatL2 d :=
  matFourierL2 d (fiberLp volume f g)

theorem partialFourier_energy (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    ∑' g:Γ,∫⁻ ξ : RealMat d,‖partialCoefficients d f g ξ‖ₑ^2 ∂volume =
      ENNReal.ofReal (‖f‖^2) := by
  rw [←fiberLp_energy volume f]
  congr 1
  funext g
  rw [←actualLp2_energy,partialCoefficients,LinearIsometryEquiv.norm_map]

theorem partialFourierProduct_ae (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    (partialFourierProduct d f : (RealMat d×Γ) → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count]
      fun p=>partialCoefficients d f p.2 p.1 := by
  have he : (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).symm f=fiberFamily volume f := by
    apply (assembleCountEquiv _).injective
    rw [LinearIsometryEquiv.apply_symm_apply,assemble_fiberFamily]
  unfold partialFourierProduct
  simp only [LinearIsometryEquiv.trans_apply,he]
  have h := assembleCountL2_ae volume (fourierFiberEquiv d (fiberFamily volume f))
  change (assembleCountL2 volume (fourierFiberEquiv d (fiberFamily volume f)) :
    RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] _
  exact h

variable {d} (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
def realDualAct (g:Γ) (x:RealMat d) : RealMat d := fun i j=>betaAct (ρ g) x i j

lemma realDualAct_measurable (g:Γ) : Measurable (realDualAct ρ g) :=
  (betaAct_measurePreserving (ρ g)).measurable

def actualField (a:Γ → RealMat d → ℂ) (x:RealMat d) (t s:Γ) : ℂ :=
  a (t*s⁻¹) (realDualAct ρ t x)

/-- Actual full Lebesgue Plancherel identity for all measurable coefficient
families, with both countable matrix indices and no finite truncation. -/
theorem actual_field_energy (D:Set (RealMat d))
    (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (a:Γ → RealMat d → ℂ) (ha:∀g,Measurable (a g)) :
    ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume =
      ∑' g:Γ,∫⁻ξ,‖a g ξ‖ₑ^2 ∂volume := by
  have hr (x:RealMat d) (t:Γ) :
      (∑'s:Γ,‖actualField ρ a x t s‖ₑ^2) =
      ∑'g:Γ,‖a g (realDualAct ρ t x)‖ₑ^2 := by
    let e:Γ≃Γ:=⟨fun s=>t*s⁻¹,fun g=>g⁻¹*t,by intro s;group,by intro g;group⟩
    exact e.tsum_eq (fun g=>‖a g (realDualAct ρ t x)‖ₑ^2)
  have hcomm (x:RealMat d) : (∑'t:Γ,∑'g:Γ,‖a g (realDualAct ρ t x)‖ₑ^2) =
      ∑'g:Γ,∑'t:Γ,‖a g (realDualAct ρ t x)‖ₑ^2 := ENNReal.tsum_comm
  simp_rw [hr,hcomm]
  -- exchange t and g under the integral
  rw [lintegral_tsum]
  · congr 1
    funext g
    exact (hdis (fun ξ=>‖a g ξ‖ₑ^2) ((ha g).enorm.pow_const 2)).symm
  · intro g
    exact (Measurable.ennreal_tsum (fun t=>((ha g).comp (realDualAct_measurable ρ t)).enorm.pow_const 2)).aemeasurable

theorem actual_Plancherel_field
    (D:Set (RealMat d)) (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ (fun g=>partialCoefficients d f g) x t s‖ₑ^2 ∂volume =
      ENNReal.ofReal (‖f‖^2) := by
  rw [actual_field_energy ρ D hdis (fun g=>partialCoefficients d f g)
    (fun g=>(Lp.stronglyMeasurable (partialCoefficients d f g)).measurable)]
  exact partialFourier_energy d f

end
end R407
