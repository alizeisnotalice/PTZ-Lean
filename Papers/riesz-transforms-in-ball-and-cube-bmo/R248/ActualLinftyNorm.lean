import R248.ActualLinftyRepresentatives
namespace R248.Actual
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def ActualLinftyUnit (d:ℕ):Type:={f:ActualLinfty d // ‖f‖≤1}
def actualLinftyRepresentative {d:ℕ} (f:ActualLinftyUnit d):BoundedData d:=
  Classical.choose (actualLinfty_has_boundedData f.val f.property)
lemma actualLinftyRepresentative_ae {d:ℕ} (f:ActualLinftyUnit d):
    (actualLinftyRepresentative f).val=ᵐ[volume] f.val:=
  Classical.choose_spec (actualLinfty_has_boundedData f.val f.property)

def fullRieszLinftyNorm {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):ℝ≥0∞:=
  ⨆ (f:ActualLinftyUnit d) (c:Space d) (r:{r:ℝ //0<r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val)
      (fun _:Fin 1=>fullLocalRep hd b c r (actualLinftyRepresentative f) R j))

def fullRieszLinftyVectorNorm {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):ℝ≥0∞:=
  ⨆ (f:ActualLinftyUnit d) (c:Space d) (r:{r:ℝ //0<r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val)
      (fullLocalRep hd b c r (actualLinftyRepresentative f) R))

lemma fullLocalRep_vector_osc_input_congr {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (c:Space d)
    (r:{r:ℝ // 0<r}) (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val)
    (R:admissibleCutoffs (geometricRegion b c r.val)):
    localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f R)=
      localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r g R):=by
  have hP:=region_volume_pos_finite b c r.val r.property
  apply localOscillation_ae_add_constant _ hP.1 hP.2 p _ _ (fun _:Fin d=>0)
  intro i
  filter_upwards [fullLocalRep_ae_input_congr hd b c r f g h R i] with x hx
  simpa using hx

lemma fullLocalRep_scalar_osc_input_congr {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (c:Space d)
    (r:{r:ℝ // 0<r}) (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val)
    (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):
    localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>fullLocalRep hd b c r f R j)=
      localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>fullLocalRep hd b c r g R j):=by
  have hP:=region_volume_pos_finite b c r.val r.property
  apply localOscillation_ae_add_constant _ hP.1 hP.2 p _ _ (fun _:Fin 1=>0)
  intro i
  filter_upwards [fullLocalRep_ae_input_congr hd b c r f g h R j] with x hx
  simpa using hx

def boundedData_toLinftyUnit {d:ℕ} (f:BoundedData d):ActualLinftyUnit d:=
  ⟨boundedData_toLinfty f,boundedData_toLinfty_norm f⟩
lemma boundedData_rep_ae {d:ℕ} (f:BoundedData d):
    (actualLinftyRepresentative (boundedData_toLinftyUnit f)).val=ᵐ[volume] f.val:=
  (actualLinftyRepresentative_ae (boundedData_toLinftyUnit f)).trans (boundedData_memLp f).coeFn_toLp

/-- Exact equality of the actual quotient-space L∞ unit-ball operator norm,
not just a dense bounded-data restriction. -/
theorem fullRieszLinftyNorm_eq {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    fullRieszLinftyNorm hd b p j=fullRieszNorm hd b p j:=by
  unfold fullRieszLinftyNorm fullRieszNorm
  apply le_antisymm
  · apply iSup_le;intro f
    apply iSup_le;intro c
    apply iSup_le;intro r
    apply iSup_le;intro R
    exact le_iSup_of_le (actualLinftyRepresentative f) (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))
  · apply iSup_le;intro f
    apply iSup_le;intro c
    apply iSup_le;intro r
    apply iSup_le;intro R
    have h:=fullLocalRep_scalar_osc_input_congr hd b p c r (actualLinftyRepresentative (boundedData_toLinftyUnit f)) f (boundedData_rep_ae f) R j
    rw [←h]
    exact le_iSup_of_le (boundedData_toLinftyUnit f) (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))

theorem fullRieszLinftyVectorNorm_eq {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):
    fullRieszLinftyVectorNorm hd b p=fullRieszVectorNorm hd b p:=by
  unfold fullRieszLinftyVectorNorm fullRieszVectorNorm
  apply le_antisymm
  · apply iSup_le;intro f
    apply iSup_le;intro c
    apply iSup_le;intro r
    apply iSup_le;intro R
    exact le_iSup_of_le (actualLinftyRepresentative f) (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))
  · apply iSup_le;intro f
    apply iSup_le;intro c
    apply iSup_le;intro r
    apply iSup_le;intro R
    have h:=fullLocalRep_vector_osc_input_congr hd b p c r (actualLinftyRepresentative (boundedData_toLinftyUnit f)) f (boundedData_rep_ae f) R
    rw [←h]
    exact le_iSup_of_le (boundedData_toLinftyUnit f) (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))

#print axioms fullRieszLinftyNorm_eq
#print axioms fullRieszLinftyVectorNorm_eq
end
end R248.Actual
