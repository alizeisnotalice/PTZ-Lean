import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {α E:Type*}[MeasurableSpace α]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {μ:Measure α}[IsProbabilityMeasure μ]

/-- Replace the finite range of a true L² simple approximation by nearby
points in any pointwise dense class. No uniform invertibility is inferred
from merely almost-everywhere pointwise invertibility. -/
theorem actual_simple_dense_values_approx (S:Set E)
    (hS:∀x:E,∀ε:ℝ,0<ε→∃y∈S,‖x-y‖<ε)
    {f:α→E}(hF:MemLp f 2 μ){ε:ℝ}(hε:0<ε):
    ∃g:α→ₛ E,(∀x,g x∈S)∧eLpNorm (f-⇑g) 2 μ<ENNReal.ofReal ε:=by
  classical
  obtain ⟨g0,hClose,hM⟩:=hF.exists_simpleFunc_eLpNorm_sub_lt (by simp: (2:ℝ≥0∞)≠⊤)
    (ENNReal.ofReal_pos.mpr (by positivity:0<ε/2)).ne'
  choose pick hPick hDist using (fun x=>hS x (ε/4) (by positivity))
  let g:=g0.map pick
  have hG:∀x,g x∈S:=fun x=>hPick (g0 x)
  have hSmall:eLpNorm (⇑g0-⇑g) 2 μ≤ENNReal.ofReal (ε/4):=by
    have hCmp:eLpNorm (⇑g0-⇑g) 2 μ≤eLpNorm (fun _=>(ε/4:ℝ)) 2 μ:=by
      apply eLpNorm_mono_ae_real (g0.aestronglyMeasurable.sub g.aestronglyMeasurable)
      filter_upwards [] with x
      exact (hDist (g0 x)).le
    refine hCmp.trans_eq ?_
    rw [eLpNorm_const' _ (by norm_num) (by norm_num),measure_univ,ENNReal.one_rpow,mul_one,
      Real.eNorm_eq_ofReal (by positivity:0≤ε/4)]
  refine ⟨g,hG,?_⟩
  rw [show f-⇑g=(f-⇑g0)+(⇑g0-⇑g) by abel]
  refine (eLpNorm_add_le (by norm_num:1≤(2:ℝ≥0∞))).trans_lt ?_
  calc
    _< ENNReal.ofReal (ε/2)+ENNReal.ofReal (ε/4):=ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSmall) hClose hSmall
    _<ENNReal.ofReal ε:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)

variable [FiniteDimensional ℂ E]
/-- Actual invertible bounded linear matrices are pointwise dense in
finite dimension: choose a tiny scalar outside the finite spectrum.
The inverse is an honest continuous-linear map by finite-dimensionality. -/
theorem invertible_CLM_dense_point (A:E→L[ℂ]E){ε:ℝ}(hε:0<ε):
    ∃B:E→L[ℂ]E,IsUnit B∧‖A-B‖<ε:=by
  let T:Module.End ℂ E:=A.toLinearMap
  let t:ℕ→ℂ:=fun n=>((ε/2)/((n:ℝ)+1):ℝ)
  have hInj:Function.Injective t:=by
    intro n m h
    have H:((ε/2)/((n:ℝ)+1))=((ε/2)/((m:ℝ)+1)):=Complex.ofReal_injective h
    field_simp at H
    exact_mod_cast (show (n:ℝ)=m by nlinarith)
  have hFin:Set.Finite (spectrum ℂ T):=Module.End.finite_spectrum T
  have hExists:∃n:ℕ,t n∉spectrum ℂ T:=by
    by_contra! H
    letI:Finite ↥(spectrum ℂ T):=hFin.to_subtype
    let e:ℕ→↥(spectrum ℂ T):=fun n=>⟨t n,H n⟩
    have h:Function.Injective e:=fun n m h=>hInj (congrArg Subtype.val h)
    letI:Finite ℕ:=Finite.of_injective e h
    exact not_finite ℕ
  obtain ⟨n,hn⟩:=hExists
  let z:=t n
  let B:=A-z•(1:E→L[ℂ]E)
  have hU:IsUnit (algebraMap ℂ (Module.End ℂ E) z-T):=
    not_not.mp (fun H=>hn (spectrum.mem_iff.mpr H))
  have hNeg:IsUnit B.toLinearMap:=by
    change IsUnit (T-z•(1:Module.End ℂ E))
    have H:IsUnit (-(algebraMap ℂ (Module.End ℂ E) z-T)):=hU.neg
    simpa [sub_eq_add_neg,neg_sub,Algebra.algebraMap_eq_smul_one] using H
  obtain ⟨u,hu⟩:=hNeg
  let C:E→L[ℂ]E:=(↑u⁻¹:Module.End ℂ E).toContinuousLinearMap
  have hBC:B*C=1:=by
    ext x
    change (B.toLinearMap * (↑u⁻¹:Module.End ℂ E)) x=x
    rw [←hu,Units.mul_inv]
    rfl
  have hCB:C*B=1:=by
    ext x
    change ((↑u⁻¹:Module.End ℂ E)*B.toLinearMap) x=x
    rw [←hu,Units.inv_mul]
    rfl
  refine ⟨B,⟨⟨B,C,hBC,hCB⟩,rfl⟩,?_⟩
  rw [show A-B=z•(1:E→L[ℂ]E) by unfold B;abel,norm_smul]
  have hZ:‖z‖≤ε/2:=by
    change ‖((((ε/2)/((n:ℝ)+1)):ℝ):ℂ)‖≤ε/2
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hOne:‖(1:E→L[ℂ]E)‖≤1:=ContinuousLinearMap.norm_id_le
  exact (mul_le_mul hZ hOne (norm_nonneg _) (by positivity)).trans_lt (by linarith)

/-- Therefore every square matrix-valued L² zero-level mask admits
a genuinely finite-valued invertible approximation. Its inverse is
finite-valued and uniformly bounded by a finite maximum. -/
theorem actual_invertible_simple_mask_approx {f:α→E→L[ℂ]E}(hF:MemLp f 2 μ){ε:ℝ}(hε:0<ε):
    ∃b:α→ₛ (E→L[ℂ]E),(∀x,IsUnit (b x))∧eLpNorm (f-⇑b) 2 μ<ENNReal.ofReal ε:=
  actual_simple_dense_values_approx {B|IsUnit B}
    (fun A e he=>by simpa only [Set.mem_setOf_eq] using invertible_CLM_dense_point A he) hF hε
end
end R157
