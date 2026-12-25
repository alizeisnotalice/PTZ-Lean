import R466.ActualBergmanBanach
import R466.ActualSimpleInterpolation
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Banach
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

variable {d:ℕ} {p:ℝ} [Fact (1≤p)] {ι:Type u}

def bergmanWeight (z:Fin d→ℂ):ℝ:=∏ j,(oneWeight (z j))^2
theorem bergmanWeight_pos (z:Fin d→ℂ) (hz:z∈polydisc d 1):0<bergmanWeight z:=
  Finset.prod_pos (fun j _=>pow_pos (oneWeight_pos _ (hz j)) _)
def bergmanTraceCoordinate (z:Fin d→ℂ) (f:BergmanSpace d p):ℂ:=
  (↑(bergmanWeight z^(1/p)):ℂ)*f.val z

/-- Actual simple interpolation. Crucially, this does NOT assert that every
Hardy function has an l^p trace. -/
def BergmanSimplyInterpolating (z:ι→Fin d→ℂ):Prop:=
  ∀ b:TraceLp ι p,∃ f:BergmanSpace d p,∀ i,b i=bergmanTraceCoordinate (z i) f

def bergmanTraceGraph (z:ι→Fin d→ℂ):Submodule ℂ (BergmanSpace d p×TraceLp ι p) where
  carrier:={v|∀ i,v.2 i=bergmanTraceCoordinate (z i) v.1}
  zero_mem':=by intro i;change (0:ℂ)=_*0;rw [mul_zero]
  add_mem':=by
    intro a b ha hb i
    change a.2 i+b.2 i=↑(bergmanWeight (z i)^(1/p))*(a.1.val (z i)+b.1.val (z i))
    rw [ha i,hb i,bergmanTraceCoordinate,bergmanTraceCoordinate,mul_add]
  smul_mem':=by
    intro a v hv i
    change a*v.2 i=↑(bergmanWeight (z i)^(1/p))*(a*v.1.val (z i))
    rw [hv i,bergmanTraceCoordinate]
    ring

theorem bergmanTraceCoordinate_continuous (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Continuous (bergmanTraceCoordinate (p:=p) z):=continuous_const.mul (bergmanEvaluation z hz).continuous

theorem bergmanTraceGraph_isClosed (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    IsClosed (bergmanTraceGraph (p:=p) z :Set (BergmanSpace d p×TraceLp ι p)):=by
  have H:(bergmanTraceGraph (p:=p) z :Set (BergmanSpace d p×TraceLp ι p))=
      ⋂ i,{v|v.2 i=bergmanTraceCoordinate (z i) v.1}:=by ext v;simp [bergmanTraceGraph]
  rw [H]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · exact (continuous_apply i).comp (lp.uniformContinuous_coe.continuous.comp continuous_snd)
  · exact (bergmanTraceCoordinate_continuous (z i) (hz i)).comp continuous_fst

def bergmanTraceGraphProjection (z:ι→Fin d→ℂ):bergmanTraceGraph (p:=p) z→L[ℂ]TraceLp ι p:=
  (ContinuousLinearMap.snd ℂ (BergmanSpace d p) (TraceLp ι p)).comp (bergmanTraceGraph z).subtypeL

theorem bergmanGraphProjection_surjective (z:ι→Fin d→ℂ) (hSI:BergmanSimplyInterpolating (p:=p) z):
    Function.Surjective (bergmanTraceGraphProjection (p:=p) z):=by
  intro b
  obtain ⟨f,hf⟩:=hSI b
  exact ⟨⟨(f,b),hf⟩,rfl⟩

/-- First half of Version 3 Lemma 2.1: actual open-mapping uniform cost
on the graph domain, proved without assuming bounded trace on all H^p. -/
theorem bergman_simple_interpolation_uniform_cost (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧ ∀ b:TraceLp ι p,∃ f:BergmanSpace d p,
      (∀ i,b i=bergmanTraceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖:=by
  letI:CompleteSpace ↥(bergmanTraceGraph (p:=p) z):=(bergmanTraceGraph_isClosed z hz).completeSpace_coe
  obtain ⟨C,hC,H⟩:=(bergmanTraceGraphProjection (p:=p) z).exists_preimage_norm_le (bergmanGraphProjection_surjective z hSI)
  refine ⟨C,hC,?_⟩
  intro b
  obtain ⟨v,hv,hNorm⟩:=H b
  have hv':v.val.2=b:=hv
  refine ⟨v.val.1,?_,(norm_fst_le v.val).trans hNorm⟩
  intro i
  rw [←hv']
  exact v.property i
end
end R466
