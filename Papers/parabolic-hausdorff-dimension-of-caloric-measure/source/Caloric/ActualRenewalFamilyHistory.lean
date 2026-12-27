import Caloric.ActualRenewalContactPast

/-! Actual simultaneous past of a finite collection of accepted
renewal clocks with arbitrary positive physical window units.
History is the vector of observable ages and strictly previous
gaps. This is a SINGLE filtration; separate measurability in each
coordinate is not used as a substitute for joint past causality.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

abbrev RenewalFamily (m:ℕ):=Fin m→RenewalPhase
abbrev RenewalFamilyPast (m:ℕ):=Fin m→RenewalPastView

def renewalFamilyHistory {m:ℕ}(r:Fin m→ℝ)(t:ℝ)(w:RenewalFamily m):RenewalFamilyPast m:=
  fun i=>renewalHistory (t/r i) (w i)

theorem renewalFamilyHistory_measurable {m:ℕ}(r:Fin m→ℝ)(t:ℝ):
    Measurable (renewalFamilyHistory r t):=
  measurable_pi_iff.mpr (fun i=>(renewalHistory_measurable (t/r i)).comp (measurable_pi_apply i))

def renewalFamilyPastBack {m:ℕ}(r:Fin m→ℝ)(t h:ℝ)(v:RenewalFamilyPast m):RenewalFamilyPast m:=
  fun i=>renewalHistory (t/r i-h/r i) (renewalPastFill (v i))

theorem renewalFamilyPastBack_measurable {m:ℕ}(r:Fin m→ℝ)(t h:ℝ):
    Measurable (renewalFamilyPastBack r t h):=
  measurable_pi_iff.mpr (fun i=>(renewalHistory_measurable (t/r i-h/r i)).comp
    (renewalPastFill_measurable.comp (measurable_pi_apply i)))

theorem renewalFamilyHistory_factor {m:ℕ}(r:Fin m→ℝ)(hr:∀i,0<r i)
    {t h:ℝ}(hth:t≤h)(w:RenewalFamily m):
    renewalFamilyHistory r t w=renewalFamilyPastBack r t h (renewalFamilyHistory r h w):=by
  funext i
  exact renewalHistory_factor (t/r i) (h/r i) (div_le_div_of_nonneg_right hth (hr i).le) (w i)

def renewalFamilyFiltration {m:ℕ}(r:Fin m→ℝ)(hr:∀i,0<r i):
    Filtration ℝ (inferInstance:MeasurableSpace (RenewalFamily m)) where
  seq t:=MeasurableSpace.comap (renewalFamilyHistory r t) inferInstance
  mono' :=by
    intro t h hth
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (renewalFamilyPastBack r t h)
      (renewalFamilyPastBack_measurable r t h)
    funext w
    exact renewalFamilyHistory_factor r hr hth w
  le' t:=(renewalFamilyHistory_measurable r t).comap_le

def renewalFamilyReconstruct {m:ℕ}(r:Fin m→ℝ)(t:ℝ)(v:RenewalFamilyPast m):RenewalFamily m:=
  fun i=>renewalPastReconstruct (t/r i) (v i)

theorem renewalFamilyReconstruct_measurable {m:ℕ}(r:Fin m→ℝ)(t:ℝ):
    Measurable (renewalFamilyReconstruct r t):=
  measurable_pi_iff.mpr (fun i=>(renewalPastReconstruct_measurable (t/r i)).comp (measurable_pi_apply i))

theorem renewalFamilyReconstruct_history {m:ℕ}(r:Fin m→ℝ)(t:ℝ)(w:RenewalFamily m):
    renewalFamilyHistory r t (renewalFamilyReconstruct r t (renewalFamilyHistory r t w))=
      renewalFamilyHistory r t w:=by
  funext i
  exact renewalPastReconstruct_history (t/r i) (w i)

/-- All physical open windows, separately and simultaneously, are
exactly preserved throughout the elapsed past. -/
theorem renewalFamilyReconstruct_windows {m:ℕ}(r:Fin m→ℝ)(hr:∀i,0<r i)
    {s t:ℝ}(hst:s≤t)(w:RenewalFamily m)(i:Fin m):
    renewalActualOpenAt (s/r i)
      (renewalFamilyReconstruct r t (renewalFamilyHistory r t w) i)↔
      renewalActualOpenAt (s/r i) (w i):=
  renewalPastReconstruct_windows (div_le_div_of_nonneg_right hst (hr i).le) (w i)

def renewalFamilyAllClosed {m:ℕ}(r:Fin m→ℝ)(J:Set (Fin m))(s:ℝ)(w:RenewalFamily m):Prop:=
  ∀i∈J,¬renewalActualOpenAt (s/r i) (w i)

theorem renewalFamilyAllClosed_joint_closed {m:ℕ}(r:Fin m→ℝ)(J:Set (Fin m)):
    IsClosed {v:RenewalFamily m×ℝ|renewalFamilyAllClosed r J v.2 v.1}:=by
  have he:{v:RenewalFamily m×ℝ|renewalFamilyAllClosed r J v.2 v.1}=
      ⋂i∈J,{v:RenewalFamily m×ℝ|¬renewalActualOpenAt (v.2/r i) (v.1 i)}:=by
    ext v;simp [renewalFamilyAllClosed]
  rw [he]
  apply isClosed_biInter
  intro i hi
  have hC:Continuous (fun v:RenewalFamily m×ℝ=>(v.1 i,v.2/r i)):=
    ((continuous_apply i).comp continuous_fst).prodMk (continuous_snd.div_const _)
  exact (renewalActualOpenAt_joint_open.preimage hC).isClosed_compl

theorem renewalFamilyAllClosed_reconstruct {m:ℕ}(r:Fin m→ℝ)(hr:∀i,0<r i)
    (J:Set (Fin m)){s t:ℝ}(hst:s≤t)(w:RenewalFamily m):
    renewalFamilyAllClosed r J s (renewalFamilyReconstruct r t (renewalFamilyHistory r t w))↔
      renewalFamilyAllClosed r J s w:=by
  unfold renewalFamilyAllClosed
  constructor <;> intro h i hi
  · exact fun ho=>h i hi ((renewalFamilyReconstruct_windows r hr hst w i).mpr ho)
  · exact fun ho=>h i hi ((renewalFamilyReconstruct_windows r hr hst w i).mp ho)

end Caloric.Actual
