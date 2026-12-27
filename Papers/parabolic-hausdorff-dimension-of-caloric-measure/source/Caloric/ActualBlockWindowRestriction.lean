import Caloric.ActualCountableObstacleExit

/-! Exact physical first-hit law restriction to the source
seven-unit block. Full-law output is restricted, not an
unjustified monotonicity of first-hit positions. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1200000

def actualTimeBand {n:ℕ}(a b:ℝ):Set (SpaceTime n):=
  (fun y=>timeValue y.2)⁻¹' Icc a b

theorem actualTimeBand_closed {n:ℕ}(a b:ℝ):IsClosed (actualTimeBand (n:=n) a b):=
  isClosed_Icc.preimage (continuous_timeValue.comp continuous_snd)

theorem actualTimeBand_forward_initial {n:ℕ}(a b:ℝ)(z:SpaceTime n)
    (hz:timeValue z.2=a)(p:SpatialPath n){u v:ℝ≥0}(hUV:u≤v)
    (hV:trajectory .forward z p v∈actualTimeBand a b):
    trajectory .forward z p u∈actualTimeBand a b:=by
  change a≤timeValue z.2+(u:ℝ)∧timeValue z.2+(u:ℝ)≤b
  change a≤timeValue z.2+(v:ℝ)∧timeValue z.2+(v:ℝ)≤b at hV
  have hUV':(u:ℝ)≤v:=hUV
  rw [hz] at *
  exact ⟨by linarith [u.2],by linarith [hV.2]⟩

theorem actualTimeBand_backward_initial {n:ℕ}(a b:ℝ)(z:SpaceTime n)
    (hz:timeValue z.2=b)(p:SpatialPath n){u v:ℝ≥0}(hUV:u≤v)
    (hV:trajectory .backward z p v∈actualTimeBand a b):
    trajectory .backward z p u∈actualTimeBand a b:=by
  change a≤timeValue z.2-(u:ℝ)∧timeValue z.2-(u:ℝ)≤b
  change a≤timeValue z.2-(v:ℝ)∧timeValue z.2-(v:ℝ)≤b at hV
  have hUV':(u:ℝ)≤v:=hUV
  rw [hz] at *
  exact ⟨by linarith [hV.1],by linarith [u.2]⟩

theorem actualBand_initial {n:ℕ}(c:Clock)(a b:ℝ)(z:SpaceTime n)
    (hz:timeValue z.2=(match c with | .forward=>a | .backward=>b))
    (p:SpatialPath n){u v:ℝ≥0}(hUV:u≤v)
    (hV:trajectory c z p v∈actualTimeBand a b):
    trajectory c z p u∈actualTimeBand a b:=by
  cases c
  · exact actualTimeBand_backward_initial a b z hz p hUV hV
  · exact actualTimeBand_forward_initial a b z hz p hUV hV

theorem actualBlockWindow_exit_of_full {n:ℕ}(c:Clock){D:Set (SpaceTime n)}(hD:IsClosed D)
    (a b:ℝ)(z:SpaceTime n)(p:SpatialPath n)(hF:exitTime c Dᶜ z p≠⊤)
    (hBand:exitPoint c Dᶜ z p∈actualTimeBand a b):
    exitTime c (D∩actualTimeBand a b)ᶜ z p=exitTime c Dᶜ z p:=by
  let R:=D∩actualTimeBand (n:=n) a b
  have hR:IsClosed R:=hD.inter (actualTimeBand_closed a b)
  have hMono:exitTime c Dᶜ z p≤exitTime c Rᶜ z p:=
    exitTime_mono_domain hD.isOpen_compl hR.isOpen_compl (compl_subset_compl.mpr inter_subset_left) z p
  let t:ℝ≥0:=(exitTime c Dᶜ z p).toNNReal
  have hHit:exitPoint c Dᶜ z p∈D:=not_not.mp (exitTime_isLeast hD.isOpen_compl hF).1
  have ht:t∈hitTimes c Rᶜ z p:=not_not_intro ⟨hHit,hBand⟩
  have hLe:exitTime c Rᶜ z p≤(t:ℝ≥0∞):=(exitTime_le_iff_hit hR.isOpen_compl z p t).2 ⟨t,le_rfl,ht⟩
  exact le_antisymm (hLe.trans_eq (ENNReal.coe_toNNReal hF)) hMono

theorem actualBlockWindow_exit_of_cut {n:ℕ}(c:Clock){D:Set (SpaceTime n)}(hD:IsClosed D)
    (a b:ℝ)(z:SpaceTime n)(hz:timeValue z.2=(match c with | .forward=>a | .backward=>b))
    (p:SpatialPath n)(hR:exitTime c (D∩actualTimeBand a b)ᶜ z p≠⊤):
    exitTime c Dᶜ z p≠⊤∧exitPoint c Dᶜ z p∈actualTimeBand a b∧
      exitTime c (D∩actualTimeBand a b)ᶜ z p=exitTime c Dᶜ z p:=by
  let R:=D∩actualTimeBand (n:=n) a b
  have hRc:IsClosed R:=hD.inter (actualTimeBand_closed a b)
  have hMono:exitTime c Dᶜ z p≤exitTime c Rᶜ z p:=
    exitTime_mono_domain hD.isOpen_compl hRc.isOpen_compl (compl_subset_compl.mpr inter_subset_left) z p
  have hF:exitTime c Dᶜ z p≠⊤:=ne_top_of_le_ne_top hR hMono
  have hOrd:(exitTime c Dᶜ z p).toNNReal≤(exitTime c Rᶜ z p).toNNReal:=by
    rw [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal hF,ENNReal.coe_toNNReal hR]
    exact hMono
  have hHit:exitPoint c Rᶜ z p∈R:=not_not.mp (exitTime_isLeast hRc.isOpen_compl hR).1
  have hBand:exitPoint c Dᶜ z p∈actualTimeBand a b:=actualBand_initial c a b z hz p hOrd hHit.2
  exact ⟨hF,hBand,actualBlockWindow_exit_of_full c hD a b z p hF hBand⟩

theorem actualBlockWindow_caloric_restrict {n:ℕ}(P:Measure (SpatialPath n))(c:Clock)
    {D:Set (SpaceTime n)}(hD:IsClosed D)(a b:ℝ)(z:SpaceTime n)
    (hz:timeValue z.2=(match c with | .forward=>a | .backward=>b)):
    caloricMeasure P c (D∩actualTimeBand a b)ᶜ z=
      (caloricMeasure P c Dᶜ z).restrict (actualTimeBand a b):=by
  let R:=D∩actualTimeBand (n:=n) a b
  have hRc:IsClosed R:=hD.inter (actualTimeBand_closed a b)
  apply Measure.ext
  intro E hE
  rw [Measure.restrict_apply hE,caloricMeasure_finiteExitTarget P c hRc.isOpen_compl z hE,
    caloricMeasure_finiteExitTarget P c hD.isOpen_compl z (hE.inter (actualTimeBand_closed a b).measurableSet)]
  congr 1
  ext p
  constructor
  · rintro ⟨hF,hE'⟩
    obtain ⟨hD',hBand,hEq⟩:=actualBlockWindow_exit_of_cut c hD a b z hz p hF
    have hPe:exitPoint c Rᶜ z p=exitPoint c Dᶜ z p:=by unfold exitPoint;rw [hEq]
    exact ⟨hD',hPe ▸ hE',hBand⟩
  · rintro ⟨hF,hE',hBand⟩
    have hEq:=actualBlockWindow_exit_of_full c hD a b z p hF hBand
    have hPe:exitPoint c Rᶜ z p=exitPoint c Dᶜ z p:=by unfold exitPoint;rw [hEq]
    refine ⟨?_,?_⟩
    · rwa [show exitTime c Rᶜ z p=exitTime c Dᶜ z p from hEq]
    · rwa [hPe]

/-- Actual exit law for the lower construction with a terminal
time cut, provided the retained piece ends strictly before it. -/
theorem actualBlockTerminal_exit {n:ℕ}(P:Measure (SpatialPath n)){D:Set (SpaceTime n)}(hD:IsClosed D)
    (b:ℝ)(z:SpaceTime n):
    let U:=Dᶜ∩{y|timeValue y.2<b}
    (caloricMeasure P .forward Dᶜ z).restrict {y|timeValue y.2<b}≤caloricMeasure P .forward U z:=by
  intro U
  have hV:IsOpen {y:SpaceTime n|timeValue y.2<b}:=isOpen_lt (continuous_timeValue.comp continuous_snd) continuous_const
  have hU:IsOpen U:=hD.isOpen_compl.inter hV
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.restrict_apply hE,caloricMeasure_finiteExitTarget _ _ hD.isOpen_compl z (hE.inter hV.measurableSet),
    caloricMeasure_finiteExitTarget _ _ hU z hE]
  apply measure_mono
  intro p hp
  obtain ⟨hF,hE',hTime⟩:=hp
  have hLe:exitTime .forward U z p≤exitTime .forward Dᶜ z p:=
    exitTime_mono_domain hU hD.isOpen_compl inter_subset_left z p
  have hUF:exitTime .forward U z p≠⊤:=ne_top_of_le_ne_top hF hLe
  let t:ℝ≥0:=(exitTime .forward U z p).toNNReal
  let T:ℝ≥0:=(exitTime .forward Dᶜ z p).toNNReal
  have htT:t≤T:=by rw [←ENNReal.coe_le_coe,ENNReal.coe_toNNReal hUF,ENNReal.coe_toNNReal hF];exact hLe
  have hVt:trajectory .forward z p t∈{y:SpaceTime n|timeValue y.2<b}:=by
    change timeValue z.2+(t:ℝ)<b
    change timeValue z.2+(T:ℝ)<b at hTime
    linarith [show (t:ℝ)≤T from htT]
  have hNot:trajectory .forward z p t∉Dᶜ:=by
    intro hD'
    exact (exitTime_isLeast hU hUF).1 ⟨hD',hVt⟩
  have hOther:exitTime .forward Dᶜ z p≤(t:ℝ≥0∞):=(exitTime_le_iff_hit hD.isOpen_compl z p t).2 ⟨t,le_rfl,hNot⟩
  have hEq:exitTime .forward U z p=exitTime .forward Dᶜ z p:=
    le_antisymm hLe (hOther.trans_eq (ENNReal.coe_toNNReal hUF))
  have hPe:exitPoint .forward U z p=exitPoint .forward Dᶜ z p:=by unfold exitPoint;rw [hEq]
  exact ⟨hUF,by rwa [hPe]⟩

end Caloric.Actual
