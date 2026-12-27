import Caloric.ActualRenewalFamilyHistory
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! True finite independent accepted-clock product environment and
selected-coordinate section. The exact measurable split is
measure-preserving. Fixing all other clocks transforms any joint
past-measurable incoming weight or conditional-location kernel
into the selected clock's initial past-measurable function.
This is an actual product measure and actual common history.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalEnvironment (n:ℕ):Measure (RenewalFamily n):=
  Measure.pi (fun _ : Fin n=>renewalClockMeasure)

instance renewalEnvironment_probability (n:ℕ):IsProbabilityMeasure (renewalEnvironment n):=by
  unfold renewalEnvironment
  infer_instance

def renewalSplitClock {n:ℕ}(i:Fin (n+1)):
    RenewalFamily (n+1)≃ᵐ RenewalPhase×RenewalFamily n:=
  MeasurableEquiv.piFinSuccAbove (fun _=>RenewalPhase) i

def renewalInsertClock {n:ℕ}(i:Fin (n+1))(g:RenewalFamily n)(w:RenewalPhase):
    RenewalFamily (n+1):=
  (renewalSplitClock i).symm (w,g)

theorem renewalSplitClock_measurePreserving {n:ℕ}(i:Fin (n+1)):
    MeasurePreserving (renewalSplitClock i) (renewalEnvironment (n+1))
      (renewalClockMeasure.prod (renewalEnvironment n)):=
  measurePreserving_piFinSuccAbove (fun _=>renewalClockMeasure) i

theorem renewalInsertClock_joint_measurable {n:ℕ}(i:Fin (n+1)):
    Measurable (fun v:RenewalPhase×RenewalFamily n=>renewalInsertClock i v.2 v.1):=
  (renewalSplitClock i).symm.measurable

theorem renewalInsertClock_same {n:ℕ}(i:Fin (n+1))(g:RenewalFamily n)(w:RenewalPhase):
    renewalInsertClock i g w i=w:=by
  unfold renewalInsertClock renewalSplitClock
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_same (α:=fun _=>RenewalPhase) i w g

theorem renewalInsertClock_other {n:ℕ}(i:Fin (n+1))(g:RenewalFamily n)(w:RenewalPhase)
    (j:Fin n):renewalInsertClock i g w (i.succAbove j)=g j:=by
  unfold renewalInsertClock renewalSplitClock
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  exact Fin.insertNth_apply_succAbove (α:=fun _=>RenewalPhase) i w g j

/-- Actual independent product split including additional external
data: physical input times, independent uniform sample and entire
Brownian path. No conditioning result about sampled position is
needed: it is sampled only AFTER restoring the full environment. -/
theorem renewal_environment_section_lintegral {n:ℕ}(i:Fin (n+1))
    {E:Type*}[MeasurableSpace E](ν:Measure E)[SFinite ν]
    (F:RenewalFamily (n+1)×E→ℝ≥0∞):
    (∫⁻v,F v∂(renewalEnvironment (n+1)).prod ν)=
      ∫⁻q,F (renewalInsertClock i q.2.1 q.1,q.2.2)
        ∂renewalClockMeasure.prod ((renewalEnvironment n).prod ν):=by
  let e:=MeasurableEquiv.prodCongr (renewalSplitClock i) (MeasurableEquiv.refl E)
  let a:(RenewalPhase×RenewalFamily n)×E ≃ᵐ RenewalPhase×(RenewalFamily n×E):=MeasurableEquiv.prodAssoc
  let f:=e.trans a
  have he:MeasurePreserving e ((renewalEnvironment (n+1)).prod ν)
      ((renewalClockMeasure.prod (renewalEnvironment n)).prod ν):=
    (renewalSplitClock_measurePreserving i).prod (MeasurePreserving.id ν)
  have ha:=measurePreserving_prodAssoc renewalClockMeasure (renewalEnvironment n) ν
  have hf:MeasurePreserving f ((renewalEnvironment (n+1)).prod ν)
      (renewalClockMeasure.prod ((renewalEnvironment n).prod ν)):=ha.comp he
  have hInv:=MeasurePreserving.symm f hf
  exact (hInv.lintegral_comp_emb f.symm.measurableEmbedding F).symm

/-- Within the selected phase section, the entire physical common
past at t is measurable with respect to the selected clock's
actual past at t/r_i. Other phases are fixed external data. -/
theorem renewalInsertClock_commonPast {n:ℕ}(i:Fin (n+1))(g:RenewalFamily n)
    (r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ):
    Measurable[renewalPastFiltration (t/r i),renewalFamilyFiltration r hr t]
      (renewalInsertClock i g):=by
  change Measurable[renewalPastFiltration (t/r i),
    MeasurableSpace.comap (renewalFamilyHistory r t) inferInstance] (renewalInsertClock i g)
  apply measurable_comap_iff.mpr
  letI : MeasurableSpace RenewalPhase := renewalPastFiltration (t/r i)
  apply measurable_pi_iff.mpr
  intro j
  rcases Fin.eq_self_or_eq_succAbove i j with hEq|⟨k,hEq⟩
  · subst j
    have he:(fun w=>renewalHistory (t/r i) (renewalInsertClock i g w i))=
          renewalHistory (t/r i):=by funext w;rw [renewalInsertClock_same]
    change Measurable (fun w=>renewalHistory (t/r i) (renewalInsertClock i g w i))
    rw [he]
    exact measurable_iff_comap_le.mpr le_rfl
  · subst j
    have he:(fun w=>renewalHistory (t/r (i.succAbove k))
        (renewalInsertClock i g w (i.succAbove k)))=
          (fun _=>renewalHistory (t/r (i.succAbove k)) (g k)):=by
        funext w;rw [renewalInsertClock_other]
    change Measurable (fun w=>renewalHistory (t/r (i.succAbove k)) (renewalInsertClock i g w (i.succAbove k)))
    rw [he]
    exact measurable_const

/-- Any actual input law/density depending on the joint physical
past has the precise sectionwise past measurability needed in the
true selected-coordinate hazard theorem. -/
theorem renewal_commonPast_section {n:ℕ}(i:Fin (n+1))(g:RenewalFamily n)
    (r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ)
    {V:Type*}[MeasurableSpace V](F:RenewalFamily (n+1)→V)
    (hF:Measurable[renewalFamilyFiltration r hr t] F):
    Measurable[renewalPastFiltration (t/r i)] (fun w=>F (renewalInsertClock i g w)):=
  hF.comp (renewalInsertClock_commonPast i g r hr t)

end Caloric.Actual
