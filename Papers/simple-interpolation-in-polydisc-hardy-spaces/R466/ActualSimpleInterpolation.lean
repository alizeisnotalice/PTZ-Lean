import R466.ActualHardyBanach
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

def hardyWeight (z:Fin d→ℂ):ℝ:=∏ j,oneWeight (z j)
theorem hardyWeight_pos (z:Fin d→ℂ) (hz:z∈polydisc d 1):0<hardyWeight z:=
  Finset.prod_pos (fun j _=>oneWeight_pos _ (hz j))
def traceCoordinate (z:Fin d→ℂ) (f:HardySpace d p):ℂ:=
  (↑(hardyWeight z^(1/p)):ℂ)*f.val z

abbrev TraceLp (ι:Type u) (p:ℝ):Type u:=↥(lp (fun _:ι=>ℂ) (ENNReal.ofReal p))
instance traceLp_fact : Fact (1≤ENNReal.ofReal p):=⟨by
  rw [←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Fact.out : 1≤p)⟩

/-- Actual simple interpolation. Crucially, this does NOT assert that every
Hardy function has an l^p trace. -/
def SimplyInterpolating (z:ι→Fin d→ℂ):Prop:=
  ∀ b:TraceLp ι p,∃ f:HardySpace d p,∀ i,b i=traceCoordinate (z i) f

def traceGraph (z:ι→Fin d→ℂ):Submodule ℂ (HardySpace d p×TraceLp ι p) where
  carrier:={v|∀ i,v.2 i=traceCoordinate (z i) v.1}
  zero_mem':=by intro i;change (0:ℂ)=_*0;rw [mul_zero]
  add_mem':=by
    intro a b ha hb i
    change a.2 i+b.2 i=↑(hardyWeight (z i)^(1/p))*(a.1.val (z i)+b.1.val (z i))
    rw [ha i,hb i,traceCoordinate,traceCoordinate,mul_add]
  smul_mem':=by
    intro a v hv i
    change a*v.2 i=↑(hardyWeight (z i)^(1/p))*(a*v.1.val (z i))
    rw [hv i,traceCoordinate]
    ring

theorem traceCoordinate_continuous (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Continuous (traceCoordinate (p:=p) z):=continuous_const.mul (hardyEvaluation z hz).continuous

theorem traceGraph_isClosed (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    IsClosed (traceGraph (p:=p) z :Set (HardySpace d p×TraceLp ι p)):=by
  have H:(traceGraph (p:=p) z :Set (HardySpace d p×TraceLp ι p))=
      ⋂ i,{v|v.2 i=traceCoordinate (z i) v.1}:=by ext v;simp [traceGraph]
  rw [H]
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · exact (continuous_apply i).comp (lp.uniformContinuous_coe.continuous.comp continuous_snd)
  · exact (traceCoordinate_continuous (z i) (hz i)).comp continuous_fst

def traceGraphProjection (z:ι→Fin d→ℂ):traceGraph (p:=p) z→L[ℂ]TraceLp ι p:=
  (ContinuousLinearMap.snd ℂ (HardySpace d p) (TraceLp ι p)).comp (traceGraph z).subtypeL

theorem graphProjection_surjective (z:ι→Fin d→ℂ) (hSI:SimplyInterpolating (p:=p) z):
    Function.Surjective (traceGraphProjection (p:=p) z):=by
  intro b
  obtain ⟨f,hf⟩:=hSI b
  exact ⟨⟨(f,b),hf⟩,rfl⟩

/-- First half of Version 3 Lemma 2.1: actual open-mapping uniform cost
on the graph domain, proved without assuming bounded trace on all H^p. -/
theorem simple_interpolation_uniform_cost (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    ∃ C:ℝ,0<C ∧ ∀ b:TraceLp ι p,∃ f:HardySpace d p,
      (∀ i,b i=traceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖:=by
  letI:CompleteSpace ↥(traceGraph (p:=p) z):=(traceGraph_isClosed z hz).completeSpace_coe
  obtain ⟨C,hC,H⟩:=(traceGraphProjection (p:=p) z).exists_preimage_norm_le (graphProjection_surjective z hSI)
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
