import Caloric.ActualLabelEnergyContraction
import Caloric.ActualRenewalNormalizedLabelKernel

/-! Exact removal of the newest phase from the INPUT record of a
joint correction measure. It remains in the OUTPUT clock record.
The original full-input weights are newest-independent, thus
all their positive powers descend to this same projected joint.
This is needed for the exact L7 transport: its analytic input
does not contain the newest phase. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

variable {X Y V:Type*}[MeasurableSpace X][MeasurableSpace Y][MeasurableSpace V]

def actualJointInputMap (ρ:Measure (Y×X))(J:X→V):Measure (Y×V):=
  Measure.map (fun v=>(v.1,J v.2)) ρ

theorem actualJointInputMap_row (ρ:Measure (Y×X))(J:X→V)(hJ:Measurable J):
    (actualJointInputMap ρ J).fst=ρ.fst:=by
  unfold actualJointInputMap Measure.fst
  have hm:Measurable (fun v:Y×X=>(v.1,J v.2)):=measurable_fst.prodMk (hJ.comp measurable_snd)
  rw [Measure.map_map measurable_fst hm]
  rfl

theorem actualJointInputMap_mono {ρ σ:Measure (Y×X)}(h:ρ≤σ)(J:X→V)(hJ:Measurable J):
    actualJointInputMap ρ J≤actualJointInputMap σ J:=
  Measure.map_mono h (measurable_fst.prodMk (hJ.comp measurable_snd))

/-- The exact same physical output law at every descended input
weight. This identity includes finite and infinite input mass. -/
theorem actualJointInputMap_weighted (ρ:Measure (Y×X))(J:X→V)(hJ:Measurable J)
    (f:V→ℝ≥0∞)(hf:Measurable f):
    Measure.map Prod.fst ((actualJointInputMap ρ J).withDensity (f∘Prod.snd))=
      Measure.map Prod.fst (ρ.withDensity (f∘J∘Prod.snd)):=by
  exact actual_joint_transport_weighted_marginal ρ Prod.fst (J∘Prod.snd)
    measurable_fst (hJ.comp measurable_snd) f hf

theorem actualJointInputMap_weighted_mass (ρ:Measure (Y×X))(J:X→V)(hJ:Measurable J)
    (f:V→ℝ≥0∞)(hf:Measurable f):
    ((actualJointInputMap ρ J).withDensity (f∘Prod.snd)) univ=
      (ρ.withDensity (f∘J∘Prod.snd)) univ:=by
  have h:=congrArg (fun τ:Measure Y=>τ univ) (actualJointInputMap_weighted ρ J hJ f hf)
  rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,
    Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h

variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

abbrev RenewalOldInput (n:ℕ):=RenewalFamily n×ℝ

def renewalOldInputRecord {n:ℕ}(v:RenewalIncomingParam n×I):RenewalOldInput n×I:=
  ((renewalForgetNewest v.1.1,v.1.2),v.2)

theorem renewalOldInputRecord_measurable {n:ℕ}:
    Measurable (renewalOldInputRecord (n:=n) (I:=I)):=
  (((renewalForgetNewest_measurable.comp measurable_fst.fst).prodMk measurable_fst.snd)).prodMk measurable_snd

def renewalOldParameterLaw (n:ℕ):Measure (RenewalOldInput n):=
  (renewalEnvironment n).prod volume

/-- Deleting the independent newest INPUT phase has exactly
the old clock/time/count reference measure. -/
theorem renewalOldInputRecord_map (n:ℕ):
    Measure.map (renewalOldInputRecord (n:=n) (I:=I))
      ((renewalParameterLaw n).prod (Measure.count:Measure I))=
      (renewalOldParameterLaw n).prod (Measure.count:Measure I):=by
  letI:SFinite (renewalParameterLaw n):=by unfold renewalParameterLaw;infer_instance
  let F:RenewalIncomingParam n→RenewalOldInput n:=Prod.map renewalForgetNewest id
  have hF:Measurable F:=(renewalForgetNewest_measurable.comp measurable_fst).prodMk measurable_snd
  change Measure.map (Prod.map F id) ((renewalParameterLaw n).prod (Measure.count:Measure I))=
    (renewalOldParameterLaw n).prod (Measure.count:Measure I)
  rw [←Measure.map_prod_map (renewalParameterLaw n) (Measure.count:Measure I) hF measurable_id,
    Measure.map_id]
  unfold renewalParameterLaw renewalOldParameterLaw F
  rw [←Measure.map_prod_map (renewalEnvironment (n+1)) (volume:Measure ℝ)
    renewalForgetNewest_measurable measurable_id,Measure.map_id,
    (renewalForgetNewest_measurePreserving n).map_eq]

/-- True old input function reconstructed by inserting ANY fixed
newest phase, unused by the original newest-independent data. -/
def renewalDescendedInput {n:ℕ}(w₀:RenewalPhase)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(v:RenewalOldInput n×I):ℝ≥0∞:=
  f ((renewalInsertClock (Fin.last n) v.1.1 w₀,v.1.2),v.2)

theorem renewalDescendedInput_measurable {n:ℕ}(w₀:RenewalPhase)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f):
    Measurable (renewalDescendedInput w₀ f):=
  hf.comp ((((renewalInsertClock_joint_measurable (Fin.last n)).comp
      (measurable_const.prodMk measurable_fst.fst)).prodMk measurable_fst.snd).prodMk measurable_snd)

theorem renewalDescendedInput_eq {n:ℕ}(w₀:RenewalPhase)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hInd:∀i,renewalNewestIndependent (fun v=>f (v,i)))
    (v:RenewalIncomingParam n×I):
    renewalDescendedInput w₀ f (renewalOldInputRecord v)=f v:=by
  unfold renewalDescendedInput renewalOldInputRecord
  apply hInd v.2
  intro j hj
  obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
  rw [renewalInsertClock_other,Fin.succAbove_last_apply]
  rfl

/-- Exact descended positive input energy, with no extra clock
factor. It applies to all powers used in the interpolation. -/
theorem renewalDescendedInput_energy {n:ℕ}(w₀:RenewalPhase)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hInd:∀i,renewalNewestIndependent (fun v=>f (v,i)))(q:ℝ):
    actualPositiveEnergy ((renewalOldParameterLaw n).prod (Measure.count:Measure I)) q
      (renewalDescendedInput w₀ f)=
      actualPositiveEnergy ((renewalParameterLaw n).prod (Measure.count:Measure I)) q f:=by
  unfold actualPositiveEnergy
  rw [←renewalOldInputRecord_map (I:=I) n,
    lintegral_map ((renewalDescendedInput_measurable w₀ f hf).pow_const q)
      renewalOldInputRecord_measurable]
  exact lintegral_congr (fun v=>congrArg (fun a:ℝ≥0∞=>a^q) (renewalDescendedInput_eq w₀ f hInd v))

/-- The full aggregate correction now has precisely the analytic
old-phase input record and true unchanged output. -/
theorem renewalAggregateCorrection_descended_weight {n B:ℕ}(a:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:I→ℝ)(i:Fin (n+1))
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hInd:∀i,renewalNewestIndependent (fun v=>f (v,i)))(w₀:RenewalPhase):
    let R:=renewalAggregateJointCorrection (B:=B) a K C x₀ i L
    Measure.map Prod.fst ((actualJointInputMap R (renewalOldInputRecord (I:=I))).withDensity
      (renewalDescendedInput w₀ f∘Prod.snd))=
    Measure.map Prod.fst (R.withDensity (f∘Prod.snd)):=by
  intro R
  rw [actualJointInputMap_weighted R renewalOldInputRecord renewalOldInputRecord_measurable
    (renewalDescendedInput w₀ f) (renewalDescendedInput_measurable w₀ f hf)]
  have he:renewalDescendedInput w₀ f∘renewalOldInputRecord=f:=
    funext (renewalDescendedInput_eq w₀ f hInd)
  rw [←Function.comp_assoc,he]

end Caloric.Actual
