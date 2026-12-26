import R157.InvertibleMaskApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {α E:Type*}[MeasurableSpace α][NormedAddCommGroup E][NormedSpace ℝ E]
variable {μ:Measure α}[IsProbabilityMeasure μ]

/-- Equivariant simple approximation in a concrete reflected probability
space. Symmetrization is a contraction on the genuine L² error even if
the target's symmetry is stated only almost everywhere. -/
theorem actual_equivariant_simple_mask_approx (σ:α→α)
    (hσ:MeasurePreserving σ μ μ)(hσInv:Function.Involutive σ)
    (J:E≃ₗᵢ[ℝ]E)(hJ:Function.Involutive J)
    {a:α→E}(hA:MemLp a 2 μ)(ha:∀ᵐx∂μ,a (σ x)=J (a x))
    {ε:ℝ}(hε:0<ε):
    ∃g:α→ₛ E,(∀x,g (σ x)=J (g x)) ∧ eLpNorm (a-⇑g) 2 μ<ENNReal.ofReal ε:=by
  classical
  obtain ⟨g0,hE,hF⟩:=hA.exists_simpleFunc_eLpNorm_sub_lt (by simp:(2:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_pos.mpr hε).ne'
  let g1:=((g0.comp σ hσ.measurable).map J)
  let g:= (g0.pair g1).map (fun p=>(1/2:ℝ)•(p.1+p.2))
  have hForm:∀x,g x=(1/2:ℝ)•(g0 x+J (g0 (σ x))):=fun _=>rfl
  refine ⟨g,?_ ,?_⟩
  · intro x
    simp only [hForm,map_smul,map_add]
    rw [hσInv x,hJ (g0 (σ x)),add_comm]
  have hMe:AEStronglyMeasurable (a-⇑g0) μ:=hA.aestronglyMeasurable.sub g0.aestronglyMeasurable
  have hEq:∀ᵐx∂μ,(a-⇑g1) x=J ((a-⇑g0) (σ x)):=by
    filter_upwards [ha] with x hx
    simp only [Pi.sub_apply,g1,SimpleFunc.coe_map,SimpleFunc.coe_comp,Function.comp_apply,map_sub]
    rw [hx,hJ]
  have hN:eLpNorm (a-⇑g1) 2 μ=eLpNorm (a-⇑g0) 2 μ:=by
    have hL:AEStronglyMeasurable (a-⇑g1) μ:=hA.aestronglyMeasurable.sub g1.aestronglyMeasurable
    have hR:AEStronglyMeasurable ((a-⇑g0)∘σ) μ:=hMe.comp_quasiMeasurePreserving hσ.quasiMeasurePreserving
    rw [←eLpNorm_comp_measurePreserving hMe hσ]
    exact eLpNorm_congr_norm_ae hL hR (hEq.mono (fun x hx=>by rw [hx,J.norm_map];rfl))
  have hD:a-⇑g=(1/2:ℝ)•((a-⇑g0)+(a-⇑g1)):=by
    funext x
    rw [Pi.sub_apply,hForm]
    change a x-(1/2:ℝ)•(g0 x+g1 x)=(1/2:ℝ)•((a x-g0 x)+(a x-g1 x))
    module
  rw [hD,eLpNorm_const_smul]
  refine (mul_le_mul_right (eLpNorm_add_le (by norm_num:1 ≤ (2:ℝ≥0∞))) _).trans_lt ?_
  rw [hN,←two_mul]
  have hHalf:‖(1/2:ℝ)‖ₑ=(1/2:ℝ≥0∞):=by
    rw [Real.eNorm_eq_ofReal (by norm_num:0≤(1/2:ℝ)),ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))]
    norm_num
  rw [hHalf,←mul_assoc,show (1/2:ℝ≥0∞)*2=1 by rw [one_div];exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
  exact hE

variable [NormedSpace ℂ E][IsScalarTower ℝ ℂ E][FiniteDimensional ℂ E]
lemma actual_CLM_scalar_spectral_unit (A:E→L[ℂ]E)(t:ℝ)
    (ht:(t:ℂ)∉spectrum ℂ A.toLinearMap):IsUnit (A-(t:ℂ)•(1:E→L[ℂ]E)):=by
  let T:Module.End ℂ E:=A.toLinearMap
  let B:=A-(t:ℂ)•(1:E→L[ℂ]E)
  have hU:IsUnit ((algebraMap ℂ (Module.End ℂ E)) (t:ℂ)-T):=
    not_not.mp (fun H=>ht (spectrum.mem_iff.mpr H))
  have hNeg:IsUnit B.toLinearMap:=by
    change IsUnit (T-(t:ℂ)•(1:Module.End ℂ E))
    have H:IsUnit (-(algebraMap ℂ (Module.End ℂ E) (t:ℂ)-T)):=hU.neg
    simpa [sub_eq_add_neg,neg_sub,Algebra.algebraMap_eq_smul_one] using H
  obtain ⟨u,hu⟩:=hNeg
  let C:E→L[ℂ]E:=(↑u⁻¹:Module.End ℂ E).toContinuousLinearMap
  have hBC:B*C=1:=by
    ext x
    change (B.toLinearMap*(↑u⁻¹:Module.End ℂ E)) x=x
    rw [←hu,Units.mul_inv];rfl
  have hCB:C*B=1:=by
    ext x
    change ((↑u⁻¹:Module.End ℂ E)*B.toLinearMap) x=x
    rw [←hu,Units.inv_mul];rfl
  exact ⟨⟨B,C,hBC,hCB⟩,rfl⟩

/-- A single arbitrarily small real scalar shift makes every matrix in
a finite collection invertible, preserving conjugate symmetry. -/
theorem finite_CLM_real_shift_units (S:Finset (E→L[ℂ]E)){ε:ℝ}(hε:0<ε):
    ∃t:ℝ,0<t ∧ t<ε ∧ ∀A∈S,IsUnit (A-(t:ℂ)•(1:E→L[ℂ]E)):=by
  classical
  let B:Set ℂ:=⋃A∈(↑S:Set (E→L[ℂ]E)),spectrum ℂ A.toLinearMap
  have hFin:B.Finite:=S.finite_toSet.biUnion (fun A _=>Module.End.finite_spectrum A.toLinearMap)
  let t:ℕ→ℝ:=fun n=>ε/((n:ℝ)+2)
  have hInj:Function.Injective (fun n=>((t n):ℂ)):=by
    intro n m h
    have H:t n=t m:=Complex.ofReal_injective h
    dsimp [t] at H
    field_simp at H
    exact_mod_cast (show (n:ℝ)=m by nlinarith)
  obtain ⟨n,hn⟩:∃n:ℕ,((t n):ℂ)∉B:=by
    by_contra! H
    letI:Finite B:=hFin.to_subtype
    have hi:Function.Injective (fun n:ℕ=>(⟨(t n:ℂ),H n⟩:B)):=fun n m e=>hInj (congrArg Subtype.val e)
    letI:Finite ℕ:=Finite.of_injective _ hi
    exact not_finite ℕ
  refine ⟨t n,by unfold t;positivity,?_ ,?_⟩
  · unfold t
    exact (div_lt_iff₀ (by positivity:0<(n:ℝ)+2)).2 (by nlinarith)
  · intro A hA
    apply actual_CLM_scalar_spectral_unit A
    intro h
    exact hn (Set.mem_iUnion₂.mpr ⟨A,hA,h⟩)

end
end R157
