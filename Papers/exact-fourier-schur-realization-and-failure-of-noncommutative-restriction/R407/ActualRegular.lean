import R407.ActualGroup
namespace R407
open MeasureTheory
open scoped ENNReal
noncomputable section

section Generic
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ:Measure G) [μ.IsMulLeftInvariant]

abbrev HaarHilbert := Lp ℂ 2 μ

def regularIso (g:G) : HaarHilbert μ →ₗᵢ[ℂ] HaarHilbert μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x=>g⁻¹*x) (measurePreserving_mul_left μ g⁻¹)

def regularOp (g:G) : HaarHilbert μ →L[ℂ] HaarHilbert μ := (regularIso μ g).toContinuousLinearMap

lemma regularOp_ae (g:G) (x:HaarHilbert μ) :
    (regularOp μ g x : G → ℂ)=ᵐ[μ] fun t=>x (g⁻¹*t) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_mul_left μ g⁻¹)

lemma regularOp_mul (g h:G) : regularOp μ (g*h)=regularOp μ g*regularOp μ h := by
  ext x
  have he := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (regularOp_ae μ h x)
  filter_upwards [regularOp_ae μ (g*h) x,regularOp_ae μ g (regularOp μ h x),he] with t h1 h2 h3
  change regularOp μ (g*h) x t=regularOp μ g (regularOp μ h x) t
  rw [h1,h2,h3]
  simp [mul_assoc]

lemma regularOp_one : regularOp μ (1:G)=1 := by
  ext x
  filter_upwards [regularOp_ae μ (1:G) x] with t ht
  change regularOp μ 1 x t=x t
  simpa using ht

lemma regularOp_star (g:G) : star (regularOp μ g)=regularOp μ g⁻¹ := by
  have hnorm : ∀ x:HaarHilbert μ,‖regularOp μ g x‖=‖x‖ :=
    fun x=>(regularIso μ g).norm_map x
  have hA := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (regularOp μ g)).mp hnorm
  have hB : star (regularOp μ g)*regularOp μ g=1 := hA
  have hC : regularOp μ g*regularOp μ g⁻¹=1 := by rw [←regularOp_mul,mul_inv_cancel,regularOp_one]
  calc star (regularOp μ g)=star (regularOp μ g)*1 := by simp
    _=star (regularOp μ g)*(regularOp μ g*regularOp μ g⁻¹) := by rw [hC]
    _=(star (regularOp μ g)*regularOp μ g)*regularOp μ g⁻¹ := by rw [mul_assoc]
    _=regularOp μ g⁻¹ := by rw [hB,one_mul]

lemma regularOp_range_star :
    star (Set.range (regularOp μ))=Set.range (regularOp μ) := by
  ext x
  change star x ∈ Set.range (regularOp μ) ↔ x ∈ Set.range (regularOp μ)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g⁻¹,?_⟩
    rw [←regularOp_star,hg,star_star]
  · rintro ⟨g,rfl⟩
    exact ⟨g⁻¹,(regularOp_star μ g).symm⟩

def haarVNStarAlg : StarSubalgebra ℂ (HaarHilbert μ →L[ℂ] HaarHilbert μ) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (regularOp μ)) :
      Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))

lemma haarVNStarAlg_carrier :
    (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ)) =
      Set.centralizer (Set.centralizer (Set.range (regularOp μ))) := by
  unfold haarVNStarAlg
  rw [StarSubalgebra.coe_centralizer_centralizer,regularOp_range_star,Set.union_self]

/-- Genuine group von Neumann algebra on the actual Haar Hilbert space. -/
def haarVN : VonNeumannAlgebra (HaarHilbert μ) where
  toStarSubalgebra := haarVNStarAlg μ
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))) = (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))
    rw [haarVNStarAlg_carrier]
    simp

lemma regularOp_mem_haarVN (g:G) : regularOp μ g ∈ haarVN μ := by
  change regularOp μ g ∈ (haarVNStarAlg μ:Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))
  rw [haarVNStarAlg_carrier]
  exact Set.subset_centralizer_centralizer ⟨g,rfl⟩

end Generic

section Realization
variable {d : ℕ} {Γ : Type*} [Group Γ] [Countable Γ]
variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g => (continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

def actualAmbientVN : VonNeumannAlgebra (HaarHilbert (actualHaar ρ)) := haarVN (actualHaar ρ)

lemma actual_leftRegular_formula (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (regularOp (actualHaar ρ) (actualGPair ρ v g) f : ActualG ρ → ℂ) =ᵐ[actualHaar ρ]
    fun x=>f (actualGPair ρ (matrixAction ρ g⁻¹ ((actualGCoords ρ x).1-v)) (g⁻¹*(actualGCoords ρ x).2)) := by
  filter_upwards [regularOp_ae (actualHaar ρ) (actualGPair ρ v g) f] with x hx
  rw [hx]
  have he : actualGPair ρ (actualGCoords ρ x).1 (actualGCoords ρ x).2=x :=
    (actualGCoords ρ).symm_apply_apply x
  conv_lhs => rw [←he,actualG_inv,actualG_mul]
  congr 1
  congr 1
  change -(alphaAct (ρ g⁻¹) v)+alphaAct (ρ g⁻¹) (actualGCoords ρ x).1 =
    alphaAct (ρ g⁻¹) ((actualGCoords ρ x).1-v)
  unfold alphaAct
  change -rmatMul (ρ g⁻¹).val v + rmatMul (ρ g⁻¹).val (actualGCoords ρ x).1 = rmatMul (ρ g⁻¹).val ((actualGCoords ρ x).1-v)
  rw [rmatMul,rmatMul,rmatMul,Matrix.mul_sub]
  simp [sub_eq_add_neg,add_comm]

end Realization
end
end R407
