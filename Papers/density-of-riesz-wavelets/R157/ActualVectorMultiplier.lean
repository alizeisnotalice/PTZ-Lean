import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1100000
variable {α E F:Type*}[MeasurableSpace α]
variable [NormedAddCommGroup E][NormedSpace ℂ E]
variable [NormedAddCommGroup F][NormedSpace ℂ F]
variable {μ:Measure α}
variable (b:α→E→L[ℂ]F)(hb:AEStronglyMeasurable b μ)
variable {C:ℝ}(hC:0≤C)(hBd:∀ᵐx∂μ,‖b x‖≤C)
include hb

lemma vectorMask_aeStrong (f:Lp E 2 μ):AEStronglyMeasurable (fun x=>b x (f x)) μ:=
  (ContinuousLinearMap.apply ℂ F).aestronglyMeasurable_comp₂ (Lp.aestronglyMeasurable f) hb

include hC hBd

lemma vectorMask_norm_bound (f:Lp E 2 μ):
    eLpNorm (fun x=>b x (f x)) 2 μ≤ENNReal.ofReal C*eLpNorm f 2 μ:=by
  have hMe:AEStronglyMeasurable (fun x=>C*‖f x‖) μ:=(Lp.aestronglyMeasurable f).norm.const_mul C
  have H:eLpNorm (fun x=>b x (f x)) 2 μ≤eLpNorm (fun x=>C*‖f x‖) 2 μ:=by
    apply eLpNorm_mono_ae_real (vectorMask_aeStrong b hb f)
    filter_upwards [hBd] with x hx
    exact ((b x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine H.trans_eq ?_
  change eLpNorm (C•(fun x=>‖f x‖)) 2 μ=_
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal hC,eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

lemma vectorMask_mem (f:Lp E 2 μ):MemLp (fun x=>b x (f x)) 2 μ:=
  (vectorMask_norm_bound b hb hC hBd f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f))
def vectorMaskLinear :Lp E 2 μ→ₗ[ℂ]Lp F 2 μ where
  toFun f:=(vectorMask_mem b hb hC hBd f).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [(vectorMask_mem b hb hC hBd (f+g)).coeFn_toLp,
      (vectorMask_mem b hb hC hBd f).coeFn_toLp,(vectorMask_mem b hb hC hBd g).coeFn_toLp,
      Lp.coeFn_add f g,Lp.coeFn_add ((vectorMask_mem b hb hC hBd f).toLp _) ((vectorMask_mem b hb hC hBd g).toLp _)] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5
    rw [h1,h5,h2,h3,h4,map_add]
  map_smul' := by
    intro a f
    apply Lp.ext
    filter_upwards [(vectorMask_mem b hb hC hBd (a•f)).coeFn_toLp,(vectorMask_mem b hb hC hBd f).coeFn_toLp,
      Lp.coeFn_smul a f,Lp.coeFn_smul a ((vectorMask_mem b hb hC hBd f).toLp _)] with x h1 h2 h3 h4
    simp only [Pi.smul_apply] at h3 h4
    rw [RingHom.id_apply,h1,h4,h2,h3,map_smul]
lemma vectorMaskLinear_ae (f:Lp E 2 μ):vectorMaskLinear b hb hC hBd f=ᵐ[μ] fun x=>b x (f x):=
  (vectorMask_mem b hb hC hBd f).coeFn_toLp
lemma vectorMaskLinear_bound (f:Lp E 2 μ):‖vectorMaskLinear b hb hC hBd f‖≤C*‖f‖:=by
  have H:=vectorMask_norm_bound b hb hC hBd f
  have hFin:ENNReal.ofReal C*eLpNorm f 2 μ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  have hR:=ENNReal.toReal_mono hFin H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC] at hR
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (vectorMaskLinear_ae b hb hC hBd f)]
  exact hR
def vectorMaskOp :Lp E 2 μ→L[ℂ]Lp F 2 μ:=
  (vectorMaskLinear b hb hC hBd).mkContinuous C (vectorMaskLinear_bound b hb hC hBd)
lemma vectorMaskOp_ae (f:Lp E 2 μ):vectorMaskOp b hb hC hBd f=ᵐ[μ] fun x=>b x (f x):=
  vectorMaskLinear_ae b hb hC hBd f
lemma vectorMaskOp_norm:‖vectorMaskOp b hb hC hBd‖≤C:=
  (vectorMaskLinear b hb hC hBd).mkContinuous_norm_le hC _
end
end R157
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
variable {α E:Type*}[MeasurableSpace α][NormedAddCommGroup E][NormedSpace ℂ E]
variable {μ:Measure α}
/-- Actual bounded pointwise inverse for a measurable finite-valued
matrix mask, provided by its genuine inverse mask. -/
theorem vectorMaskOp_inverse
    (b c:α→E→L[ℂ]E)(hbMe:AEStronglyMeasurable b μ)(hcMe:AEStronglyMeasurable c μ)
    {B D:ℝ}(hB:0≤B)(hD:0≤D)
    (hb:∀ᵐx∂μ,‖b x‖≤B)(hc:∀ᵐx∂μ,‖c x‖≤D)
    (hbc:∀ᵐx∂μ,∀v:E,c x (b x v)=v)
    (hcb:∀ᵐx∂μ,∀v:E,b x (c x v)=v):
    ∀f:Lp E 2 μ,vectorMaskOp c hcMe hD hc (vectorMaskOp b hbMe hB hb f)=f∧
      vectorMaskOp b hbMe hB hb (vectorMaskOp c hcMe hD hc f)=f:=by
  intro f
  constructor
  · apply Lp.ext
    filter_upwards [vectorMaskOp_ae c hcMe hD hc (vectorMaskOp b hbMe hB hb f),
      vectorMaskOp_ae b hbMe hB hb f,hbc] with x h1 h2 h3
    rw [h1,h2,h3]
  · apply Lp.ext
    filter_upwards [vectorMaskOp_ae b hbMe hB hb (vectorMaskOp c hcMe hD hc f),
      vectorMaskOp_ae c hcMe hD hc f,hcb] with x h1 h2 h3
    rw [h1,h2,h3]
end
end R157
