import Caloric.ActualRenewalAttemptKernel
import Caloric.ActualCantorStaticAttemptTV
import Caloric.ActualRenewalLabelComparison

/-! Exact physical next-contact mark: the elapsed static attempt law
is translated by the actual closure time, not independently sampled.
The kernel retains the physical location for the actual next release,
and its collapsed time/label law is the true source static law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E]

def actualAttemptMark (label:Spatial 1 → E)(s:RenewalReleaseState):ℝ×E:=(s.1,label s.2)

lemma actualAttemptMark_measurable {label:Spatial 1 → E}(hl:Measurable label):
    Measurable (actualAttemptMark label):=measurable_fst.prodMk (hl.comp measurable_snd)

def actualAttemptMarkedLocation (label:Spatial 1 → E)(s:RenewalReleaseState):(ℝ×E)×Spatial 1:=
    (actualAttemptMark label s,s.2)

lemma actualAttemptMarkedLocation_measurable {label:Spatial 1 → E}(hl:Measurable label):
    Measurable (actualAttemptMarkedLocation label):=(actualAttemptMark_measurable hl).prodMk measurable_snd

def actualMarkTranslate (a:ℝ)(v:ℝ×E):ℝ×E:=(a+v.1,v.2)

lemma actualMarkTranslate_measurable (a:ℝ):Measurable (actualMarkTranslate (E:=E) a):=
  (measurable_const.add measurable_fst).prodMk measurable_snd

theorem actual_attempt_mark_closure {C:Set (Spatial 1)}(hC:IsClosed C)(hNon:C.Nonempty)
    {label:Spatial 1 → E}(hl:Measurable label)(w:RenewalPhase)(s:RenewalReleaseState):
    Measure.map (actualAttemptMark label) (actualRenewalAttemptKernel C hC w s)=
      Measure.map (actualMarkTranslate (s.1+(renewalStateResidual w s:ℝ)))
        (actualClosureMarkedLaw C label (s.2 0) (renewalStateResidual w s)):=by
  let h:=renewalStateResidual w s
  let P:=wienerMeasure 1
  let T (p:SpatialPath 1):=renewalStateStaticReturn C w (s,p)
  let Q (p:SpatialPath 1):=renewalStateNext C w (s,p)
  let F (p:SpatialPath 1):=actualAttemptMark label (Q p)
  let G (p:SpatialPath 1):=(closureStaticTime C (s.2 0) h p).toReal
  have hHQ:∀p:SpatialPath 1,lineSpaceTime (releaseFrame (s.2 0) h p).1=renewalStateClosure w (s,p):=by
    intro p
    apply Prod.ext
    · rw [←linePoint_injective s.2]
      apply spatial_one_coord_injective
      unfold releaseFrame renewalStateClosure renewalReleasePole
      simp [physicalPos,h,lineSpaceTime_coord]
    · rfl
  have hQ:∀p:SpatialPath 1,(releaseFrame (s.2 0) h p).2=renewalStateShift w (s,p):=fun _=>rfl
  have hEq:∀p:SpatialPath 1,T p=closureStaticTime C (s.2 0) h p:=by
    intro p;unfold T renewalStateStaticReturn closureStaticTime
    rw [hHQ p,hQ p]
  have hX:∀p:SpatialPath 1,(Q p).2=closureStaticPosition C (s.2 0) h p:=by
    intro p;unfold Q renewalStateNext closureStaticPosition
    rw [hHQ p,hQ p,←hEq p]
  have hR: P.restrict {p|closureStaticTime C (s.2 0) h p≠⊤}=P:=by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [actual_renewalStateStatic_finite hC hNon w s] with p hp
    change closureStaticTime C (s.2 0) h p≠⊤
    rw [←hEq p];exact hp
  have hQm:Measurable Q:=(renewalStateNext_measurable hC w).comp (measurable_const.prodMk measurable_id)
  have hFm:Measurable F:=(actualAttemptMark_measurable hl).comp hQm
  have hLaw:actualRenewalAttemptKernel C hC w s=Measure.map Q P:=by
    ext B hB
    rw [actualRenewalAttemptKernel_apply hC w s hB,Measure.map_apply hQm hB]
    rfl
  have hLm:Measurable (fun p:SpatialPath 1=>((closureStaticTime C (s.2 0) h p).toReal,
    label (closureStaticPosition C (s.2 0) h p))):=(actualClosurePairLaw_measurable hC hl).comp (releaseFrame_measurable _ _)
  rw [hLaw,Measure.map_map (actualAttemptMark_measurable hl) hQm,actualClosureMarkedLaw,hR,
    Measure.map_map (actualMarkTranslate_measurable _) hLm]
  congr 1
  funext p
  change F p=_
  unfold F actualAttemptMark actualMarkTranslate
  rw [hX p]
  change (s.1+(h:ℝ)+(T p).toReal,label (closureStaticPosition C (s.2 0) h p))=
    (s.1+(h:ℝ)+(closureStaticTime C (s.2 0) h p).toReal,label (closureStaticPosition C (s.2 0) h p))
  rw [hEq p]

/-- Actual original pair of full latest-clock attempt mark kernels
at a compact member and the canonical representative. The same
closure time translates both whole laws, hence signed TV contracts. -/
theorem actual_cantor_attempt_mark_tv {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)
    {x:Spatial 1}{e:Fin k → Bool}(hx:x∈actualSpatialGroup ρ e)
    (w:RenewalPhase)(t:ℝ)(ht:renewalActualOpenAt t w):
    signedMeasureTV
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (actualRenewalAttemptKernel (actualRescaledCantor ρ k) (actualRescaledCantor_compact hρ (by linarith)).isClosed w (t,x)))
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (actualRenewalAttemptKernel (actualCanonicalPointArray ρ k) (actualCanonicalPointArray_closed ρ k) w
          (t,actualCanonicalPoint ρ e)))≤
       ENNReal.ofReal (256*groupHullWidth ((1/2:ℝ)^18) ρ*
         ((renewalStateResidual w (t,x):ℝ)^(-1/2:ℝ)+1/((1/2:ℝ)^18))) := by
  have hxC:x∈actualRescaledCantor ρ k:=mem_iUnion.mpr ⟨e,hx⟩
  have hNon:(actualRescaledCantor ρ k).Nonempty:=⟨x,hxC⟩
  have hNonP:(actualCanonicalPointArray ρ k).Nonempty:=⟨_,⟨e,rfl⟩⟩
  have hL:=actualSpatialLabel_measurable (k:=k) hρ hρ3
  have hLive:(t,x)∈renewalReleaseLive (actualRescaledCantor ρ k) w:=⟨hxC,ht⟩
  obtain ⟨hh,hh1⟩:=renewalStateResidual_pos_le_one hLive
  rw [signedMeasureTV_congr
      (actual_attempt_mark_closure (actualRescaledCantor_compact hρ (by linarith)).isClosed hNon hL w (t,x))
      (actual_attempt_mark_closure (actualCanonicalPointArray_closed ρ k) hNonP hL w (t,actualCanonicalPoint ρ e))]
  have he:renewalStateResidual w (t,actualCanonicalPoint ρ e)=renewalStateResidual w (t,x):=rfl
  -- Change only the shared closure time before map-TV contraction.
  change signedMeasureTV (Measure.map (actualMarkTranslate (t+(renewalStateResidual w (t,x):ℝ))) _)
      (Measure.map (actualMarkTranslate (t+(renewalStateResidual w (t,x):ℝ))) _)≤_
  apply (actual_signed_tv_map_contract _ _ (actualMarkTranslate_measurable _)).trans
  exact actual_cantor_static_attempt_tv hk hρ hρ3 hSep hx hh hh1

end Caloric.Actual
