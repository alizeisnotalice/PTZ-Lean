import Caloric.ActualRenewalSuspension
import Caloric.ActualAbsorbingCantor

/-! Draft genuine time-reflection invariant random renewal windows,
and independent physical scales. Reflection of the Palm sequence
and its internal phase is a literal measure-preserving transformation;
stationarity supplies the extra unit translation of window onsets. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Function

def palmReflect (ω : RenewalSample) : RenewalSample := fun k=>ω (-k)

theorem palmReflect_measurable : Measurable palmReflect :=
  measurable_pi_iff.mpr (fun k=>measurable_pi_apply (-k))

theorem palmReflect_map : Measure.map palmReflect renewalPalm=renewalPalm := by
  let e : ℤ≃ℤ := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ=>unitExponential) e
  have hE:(⇑(MeasurableEquiv.piCongrLeft (fun _:ℤ=>ℝ) e):RenewalSample→RenewalSample)=palmReflect:=by
    funext ω k
    have H:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:ℤ=>ℝ) e ω (e.symm k)
    rw [e.apply_symm_apply] at H
    exact H
  rw [hE] at h
  exact h

def renewalMirror (w : RenewalPhase) : RenewalPhase :=
  (palmReflect w.1,renewalGap w.1 0-w.2)

theorem renewalMirror_measurable : Measurable renewalMirror :=
  (palmReflect_measurable.comp measurable_fst).prodMk
    (((renewalGap_measurable 0).comp measurable_fst).sub measurable_snd)

theorem renewalMirror_preserving :
    MeasurePreserving renewalMirror (renewalPalm.prod volume) (renewalPalm.prod volume) := by
  refine ⟨renewalMirror_measurable,?_⟩
  ext E hE
  rw [Measure.map_apply renewalMirror_measurable hE,
    Measure.prod_apply (renewalMirror_measurable hE),Measure.prod_apply hE]
  let F (ω : RenewalSample) := volume (Prod.mk ω ⁻¹' E)
  have hF : Measurable F := measurable_measure_prodMk_left hE
  have he (ω : RenewalSample) :
      volume (Prod.mk ω ⁻¹' (renewalMirror ⁻¹' E))=F (palmReflect ω) := by
    let T (u : ℝ) := renewalGap ω 0-u
    have hP := (volume : Measure ℝ).measurePreserving_sub_left (renewalGap ω 0)
    have hS : Prod.mk ω ⁻¹' (renewalMirror ⁻¹' E)=T ⁻¹' (Prod.mk (palmReflect ω) ⁻¹' E) := rfl
    rw [hS,←Measure.map_apply hP.measurable (measurable_prodMk_left hE),hP.map_eq]
  simp_rw [he]
  rw [←lintegral_map hF palmReflect_measurable,palmReflect_map]

theorem renewalMirror_phase_ae :
    renewalMirror ⁻¹' renewalPhaseDomain=ᵐ[renewalPalm.prod volume] renewalPhaseDomain := by
  let Z : Set RenewalPhase := {w | w.2=0 ∨ w.2=renewalGap w.1 0}
  have hZ : MeasurableSet Z :=
    (measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd ((renewalGap_measurable 0).comp measurable_fst))
  have hNull : (renewalPalm.prod volume) Z=0 := by
    rw [Measure.prod_apply hZ]
    have he (ω : RenewalSample) :
        Prod.mk ω ⁻¹' Z=({0,renewalGap ω 0}:Set ℝ) := by ext u;simp [Z]
    have hPair:∀ω:RenewalSample,volume ({0,renewalGap ω 0}:Set ℝ)=0:=by
      intro ω
      have hE:({0,renewalGap ω 0}:Set ℝ)=({0}:Set ℝ)∪{renewalGap ω 0}:=by ext u;simp [or_comm]
      rw [hE]
      exact measure_union_null (by simp) (by simp)
    simp_rw [he,hPair,lintegral_zero]
  have hAE : ∀ᵐ w ∂renewalPalm.prod volume,w∉Z := ae_iff.mpr (by simpa using hNull)
  filter_upwards [hAE] with w hw
  change ¬(w.2=0 ∨ w.2=renewalGap w.1 0) at hw
  have hGap : renewalGap (palmReflect w.1) 0=renewalGap w.1 0 := by
    simp [renewalGap,palmReflect]
  change (0≤renewalGap w.1 0-w.2 ∧
    renewalGap w.1 0-w.2<renewalGap (palmReflect w.1) 0) ↔
      (0≤w.2 ∧ w.2<renewalGap w.1 0)
  rw [hGap]
  push_neg at hw
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,lt_of_le_of_ne (by linarith) hw.2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by linarith,by have h := lt_of_le_of_ne h1 hw.1.symm;linarith⟩

theorem renewalClock_mirror :
    Measure.map renewalMirror renewalClockMeasure=renewalClockMeasure := by
  unfold renewalClockMeasure
  rw [Measure.map_smul _ renewalMirror_measurable.aemeasurable]
  congr 1
  ext E hE
  rw [Measure.map_apply renewalMirror_measurable hE,
    Measure.restrict_apply (renewalMirror_measurable hE),Measure.restrict_apply hE]
  have hEq : renewalMirror ⁻¹' E∩renewalPhaseDomain=ᵐ[renewalPalm.prod volume]
      renewalMirror ⁻¹' (E∩renewalPhaseDomain) := by
    filter_upwards [renewalMirror_phase_ae] with w hw
    simp only [mem_inter_iff,mem_preimage] at hw ⊢
    exact and_congr Iff.rfl hw.symm
  rw [measure_congr hEq]
  exact renewalMirror_preserving.measure_preimage (hE.inter renewalPhaseDomain_measurable).nullMeasurableSet

theorem palmOnset_reflect (ω : RenewalSample) (j : ℤ) :
    palmOnset (palmReflect ω) j=renewalGap ω 0-palmOnset ω (1-j) := by
  let f (j : ℤ) := palmOnset (palmReflect ω) j+palmOnset ω (1-j)
  have hstep (j : ℤ) : f (j+1)=f j := by
    unfold f
    rw [palmOnset_succ,show 1-(j+1)= -j by ring,
      show 1-j=(-j)+1 by ring,palmOnset_succ]
    have h : renewalGap (palmReflect ω) j=renewalGap ω (-j) := rfl
    rw [h]
    ring
  have h0 : f 0=renewalGap ω 0 := by
    unfold f
    rw [palmOnset_zero,sub_zero,zero_add,show (1:ℤ)=0+1 by norm_num,palmOnset_succ,palmOnset_zero,zero_add]
  have hall (j : ℤ) : f j=f 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i hi=>rw [hstep,hi]
    | pred i hi=>
      have h:=hstep (-(i:ℤ)-1)
      rw [sub_add_cancel] at h
      simpa [Int.natCast_succ,neg_add] using h.symm.trans hi
  have h:=hall j
  rw [h0] at h
  unfold f at h
  linarith

theorem renewalOnset_mirror (w : RenewalPhase) (j : ℤ) :
    renewalOnset (renewalMirror w) j= -renewalOnset w (1-j) := by
  unfold renewalOnset renewalMirror
  rw [palmOnset_reflect]
  ring

def renewalWindowMirror (w : RenewalPhase) := renewalPhaseShift 1 (renewalMirror w)

theorem renewalWindowMirror_map :
    Measure.map renewalWindowMirror renewalClockMeasure=renewalClockMeasure := by
  unfold renewalWindowMirror
  change Measure.map (renewalPhaseShift 1∘renewalMirror) renewalClockMeasure=_
  rw [←Measure.map_map (renewalPhaseShift_measurable 1) renewalMirror_measurable,
    renewalClock_mirror,renewalClock_stationary]

theorem renewal_window_reflection (w : RenewalPhase) :
    (fun u : ℝ=>-u) ⁻¹' clockOpenWindows 1 (renewalOnset w)=
      clockOpenWindows 1 (renewalOnset (renewalWindowMirror w)) := by
  ext u
  let k := palmCycle (renewalMirror w).1 ((renewalMirror w).2+1)
  have hOn (j : ℤ) :
      renewalOnset (renewalWindowMirror w) j= -renewalOnset w (1-(k+j))-1 := by
    unfold renewalWindowMirror
    rw [renewalOnset_shift,renewalOnset_mirror]
  change (-u)∈clockOpenWindows 1 (renewalOnset w)↔
    u∈clockOpenWindows 1 (renewalOnset (renewalWindowMirror w))
  unfold clockOpenWindows
  simp only [mem_iUnion,mem_Ioo]
  constructor
  · rintro ⟨j,h1,h2⟩
    refine ⟨1-k-j,?_⟩
    rw [hOn]
    have he : 1-(k+(1-k-j))=j := by ring
    rw [he]
    constructor <;> linarith
  · rintro ⟨j,h1,h2⟩
    rw [hOn] at h1 h2
    exact ⟨1-(k+j),by linarith,by linarith⟩

abbrev IndependentRenewalClocks := ℕ→RenewalPhase

def independentRenewalClockMeasure : Measure IndependentRenewalClocks :=
  Measure.infinitePi (fun _ : ℕ=>renewalClockMeasure)

instance independentRenewal_prob : IsProbabilityMeasure independentRenewalClockMeasure := by
  unfold independentRenewalClockMeasure;infer_instance

def scaledRenewalOnset (r : ℕ→ℝ) (ω : IndependentRenewalClocks) (k : ℕ) (j : ℤ) :=
  r k*renewalOnset (ω k) j

theorem scaledRenewalOnset_separation (r : ℕ→ℝ) (hr : ∀ k,0<r k)
    (ω : IndependentRenewalClocks) (k : ℕ) {i j : ℤ} (hij : i<j) :
    26*r k≤scaledRenewalOnset r ω k j-scaledRenewalOnset r ω k i := by
  have h := palmOnset_gap (ω k).1 hij
  have h1 : (1:ℝ)≤((j-i):ℝ) := by exact_mod_cast (show (1:ℤ)≤j-i from by omega)
  unfold scaledRenewalOnset renewalOnset
  have H:(26:ℝ)≤palmOnset (ω k).1 j-palmOnset (ω k).1 i:=
    (by calc
      (26:ℝ)=26*1:=by ring
      _≤26*((j-i):ℝ):=mul_le_mul_of_nonneg_left h1 (by norm_num)
      _≤_:=h)
  calc
    _≤(palmOnset (ω k).1 j-palmOnset (ω k).1 i)*r k:=
      mul_le_mul_of_nonneg_right H (hr k).le
    _=_:=by ring

end Caloric.Actual
