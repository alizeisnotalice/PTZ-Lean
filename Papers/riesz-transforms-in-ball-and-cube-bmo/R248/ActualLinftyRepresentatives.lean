import R248.ActualFullNorm

/-! Exact equality between pointwise bounded measurable representatives
and the actual Mathlib L∞ unit ball; local outputs depend only on
the almost-everywhere class. -/
namespace R248.Actual
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

abbrev ActualLinfty (d:ℕ):=Lp ℂ ∞ (volume:Measure (Space d))

theorem actualLinfty_ae_bounded {d:ℕ} (f:ActualLinfty d) (hf:‖f‖≤1):
    ∀ᵐ x∂volume,‖f x‖≤1:=by
  have H:‖f‖ₑ≤1:=by rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hf
  filter_upwards [enorm_ae_le_eLpNormEssSup (fun x=>f x) (volume:Measure (Space d))] with x hx
  have h:‖f x‖ₑ≤‖f‖ₑ:=by rw [Lp.enorm_def,eLpNorm_exponent_top];exact hx
  have H':‖f x‖ₑ≤1:=h.trans H
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_one] at H'
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp H'

theorem actualLinfty_has_boundedData {d:ℕ} (f:ActualLinfty d) (hf:‖f‖≤1):
    ∃ g:BoundedData d,g.val=ᵐ[volume] f:=by
  let S:={x:Space d|‖f x‖≤1}
  have hS:MeasurableSet S:=measurableSet_le ((Lp.stronglyMeasurable f).measurable.norm) measurable_const
  let g:=S.indicator (fun x=>f x)
  have hM:Measurable g:=(Lp.stronglyMeasurable f).measurable.indicator hS
  have hb:∀ x,‖g x‖≤1:=by
    intro x
    by_cases hx:x∈S
    · unfold g;rw [indicator_of_mem hx];exact hx
    · unfold g;rw [indicator_of_notMem hx,norm_zero];norm_num
  refine ⟨⟨g,hM,hb⟩,?_⟩
  filter_upwards [actualLinfty_ae_bounded f hf] with x hx
  exact indicator_of_mem (show x∈S from hx) _

theorem boundedData_memLp {d:ℕ} (f:BoundedData d):MemLp f.val ∞ volume:=by
  refine ⟨f.property.1.aestronglyMeasurable,?_⟩
  rw [eLpNorm_exponent_top]
  exact (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.property.2)).trans_lt ENNReal.ofReal_lt_top

def boundedData_toLinfty {d:ℕ} (f:BoundedData d):ActualLinfty d:=(boundedData_memLp f).toLp f.val

theorem boundedData_toLinfty_norm {d:ℕ} (f:BoundedData d):‖boundedData_toLinfty f‖≤1:=by
  rw [boundedData_toLinfty,Lp.norm_def,eLpNorm_congr_ae (boundedData_memLp f).coeFn_toLp,eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.property.2))

theorem localExtended_input_ae_congr {d:ℕ} (j:Fin d) (R:ℝ)
    (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val):
    localExtended j R f.property.1 f.property.2=ᵐ[volume] localExtended j R g.property.1 g.property.2:=by
  have hCut:cutoffL2 R f.property.1 f.property.2=cutoffL2 R g.property.1 g.property.2:=by
    apply Lp.ext
    filter_upwards [cutoffL2_ae R f.property.1 f.property.2,cutoffL2_ae R g.property.1 g.property.2,h] with x h1 h2 hx
    rw [h1,h2]
    unfold cutoff
    by_cases hx':x∈cutoffRegion R
    · rw [indicator_of_mem hx',indicator_of_mem hx',hx]
    · rw [indicator_of_notMem hx',indicator_of_notMem hx']
  have hTail:∀ x,tailCorrection j R f.val x=tailCorrection j R g.val x:=by
    intro x
    unfold tailCorrection
    exact integral_congr_ae ((ae_restrict_of_ae (s:=outerRegion R) h).mono fun y hy=>by dsimp only;rw [hy])
  exact Eventually.of_forall fun x=>by unfold localExtended;rw [hCut,hTail]

theorem fullLocalRep_ae_input_congr {d:ℕ} (hd:0<d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0<r})
    (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):
    fullLocalRep hd b c r f R j=ᵐ[volume.restrict (geometricRegion b c r.val)] fullLocalRep hd b c r g R j:=
  by
    have H:localExtended j R.val f.property.1 f.property.2=ᵐ[volume.restrict (geometricRegion b c r.val)]
        localExtended j R.val g.property.1 g.property.2:=
      ae_restrict_of_ae (s:=geometricRegion b c r.val) (localExtended_input_ae_congr j R.val f g h)
    exact (fullLocalRep_ae hd b c r f R j).trans (H.trans (fullLocalRep_ae hd b c r g R j).symm)

end
end R248.Actual
