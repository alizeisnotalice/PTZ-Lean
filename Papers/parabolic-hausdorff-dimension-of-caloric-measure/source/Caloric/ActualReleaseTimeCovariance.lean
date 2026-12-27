import Caloric.ActualReleaseTimeTransport

/-! Actual physical travel-measure covariance. The shift modifies
BOTH recorded times and uses the SAME release path law. The cost at
a release is allowed to be any measurable covariant function of
the current real clock and the release time. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

lemma renewalOpenTime_translate (w:RenewalPhase)(h:ℝ):
    Measure.map (fun t:ℝ=>t-h) (volume.restrict {t|renewalActualOpenAt t w})=
      volume.restrict {t|renewalActualOpenAt t (renewalPhaseShift h w)}:=by
  have hMP:MeasurePreserving (fun t:ℝ=>t-h) volume volume:=by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-h)
  have hS:MeasurableSet {t:ℝ|renewalActualOpenAt t (renewalPhaseShift h w)}:=
    (measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable
  have hPre:(fun t:ℝ=>t-h)⁻¹'{t:ℝ|renewalActualOpenAt t (renewalPhaseShift h w)}=
      {t:ℝ|renewalActualOpenAt t w}:=by
    ext t
    change renewalActualOpenAt (t-h) (renewalPhaseShift h w)↔renewalActualOpenAt t w
    rw [renewalActualOpenAt_covariance,show h+(t-h)=t by ring]
  calc
    _=Measure.map (fun t:ℝ=>t-h) (volume.restrict ((fun t:ℝ=>t-h)⁻¹'{t:ℝ|renewalActualOpenAt t (renewalPhaseShift h w)})):=by rw [hPre]
    _=(Measure.map (fun t:ℝ=>t-h) volume).restrict {t|renewalActualOpenAt t (renewalPhaseShift h w)}:=
      (Measure.restrict_map hMP.measurable hS).symm
    _=_:=by rw [hMP.map_eq]

/-- Same physical phase/point after translating time origin; exact
weighted output test equality. Retained phase is not averaged here. -/
theorem renewalWeightedTravelKernel_translate {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)(n:ℕ)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hCost:Measurable (Function.uncurry cost))
    (hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t)(w:RenewalPhase)(h:ℝ):
    renewalWeightedTravelKernel C hC x cost n (renewalPhaseShift h w)=
      Measure.map (renewalTranslatePair h) (renewalWeightedTravelKernel C hC x cost n w):=by
  ext B hB
  -- Test against the literal measurable indicator of B rather than
  -- only proving equality of the marginal mass.
  let g:ℝ×ℝ → ℝ≥0∞:=B.indicator (fun _=>1)
  have hg:Measurable g:=measurable_const.indicator hB
  let G:=g∘renewalTranslatePair h
  have hG:Measurable G:=hg.comp (renewalTranslatePair_measurable h)
  have hTest:(∫⁻z,g z∂renewalWeightedTravelKernel C hC x cost n (renewalPhaseShift h w))=
      ∫⁻z,G z∂renewalWeightedTravelKernel C hC x cost n w:=by
    rw [renewalWeightedTravelKernel_test hC x n cost hCost _ hg,
      renewalWeightedTravelKernel_test hC x n cost hCost _ hG]
    let v:=renewalPhaseShift h w
    let A(t:ℝ):ℝ≥0∞:=∫⁻s,cost v s.1*g (t,s.1)∂renewalPhaseReleaseIterate C hC n (v,(t,x))
    let K:Kernel ℝ RenewalReleaseState:=(renewalPhaseReleaseIterate C hC n).comap
      (fun t=>(v,(t,x))) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    let J(z:ℝ×RenewalReleaseState):ℝ≥0∞:=cost v z.2.1*g (z.1,z.2.1)
    have hJ:Measurable J:= (hCost.comp (measurable_const.prodMk measurable_snd.fst)).mul
      (hg.comp (measurable_fst.prodMk measurable_snd.fst))
    have hA:Measurable A:=by
      change Measurable (fun t=>∫⁻s,J (t,s)∂K t)
      exact hJ.lintegral_kernel_prod_right'
    change (∫⁻t in {t|renewalActualOpenAt t v},A t)=_
    rw [←renewalOpenTime_translate w h,lintegral_map hA (show Measurable (fun t:ℝ=>t-h) from measurable_id.sub measurable_const)]
    apply lintegral_congr
    intro t
    unfold A
    rw [show v=renewalPhaseShift h w from rfl,
      show (t-h,x)=renewalReleaseStateTranslate h (t,x) from rfl,
      renewalPhaseReleaseIterate_translate hC w h (t,x) n]
    let P(s:RenewalReleaseState):ℝ≥0∞:=cost v s.1*g (t-h,s.1)
    have hP:Measurable P:=(hCost.comp (measurable_const.prodMk measurable_fst)).mul
      (hg.comp (measurable_const.prodMk measurable_fst))
    change (∫⁻s,P s∂Measure.map (renewalReleaseStateTranslate h) (renewalPhaseReleaseIterate C hC n (w,(t,x))))=_
    rw [lintegral_map hP (renewalReleaseStateTranslate_measurable h)]
    apply lintegral_congr
    intro s
    unfold P G v renewalReleaseStateTranslate renewalTranslatePair
    rw [hCov w h s.1]
    rfl
  have hLeft:(∫⁻z,g z∂renewalWeightedTravelKernel C hC x cost n (renewalPhaseShift h w))=
      renewalWeightedTravelKernel C hC x cost n (renewalPhaseShift h w) B:=by
    unfold g;rw [lintegral_indicator_const hB,one_mul]
  have hRight:(∫⁻z,G z∂renewalWeightedTravelKernel C hC x cost n w)=
      renewalWeightedTravelKernel C hC x cost n w (renewalTranslatePair h ⁻¹' B):=by
    have hEq:G=(renewalTranslatePair h ⁻¹' B).indicator (fun _=>1):=by
      funext z;unfold G g;by_cases hz:renewalTranslatePair h z∈B <;> simp [hz,Function.comp_def]
    rw [hEq,lintegral_indicator_const ((renewalTranslatePair_measurable h) hB),one_mul]
  rw [Measure.map_apply (renewalTranslatePair_measurable h) hB]
  exact hLeft.symm.trans (hTest.trans hRight)

/-- The actual measure of all weighted visits is stationary in the
sense needed by the source mass-transport argument. -/
theorem renewalFullTravelKernel_translate {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hCost:Measurable (Function.uncurry cost))
    (hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t)(w:RenewalPhase)(h:ℝ):
    renewalFullTravelKernel C hC x cost (renewalPhaseShift h w)=
      Measure.map (renewalTranslatePair h) (renewalFullTravelKernel C hC x cost w):=by
  ext B hB
  unfold renewalFullTravelKernel
  rw [Kernel.sum_apply' _ _ hB,Measure.map_apply (renewalTranslatePair_measurable h) hB,Kernel.sum_apply' _ _ ((renewalTranslatePair_measurable h) hB)]
  apply tsum_congr
  intro n
  rw [renewalWeightedTravelKernel_translate hC x n cost hCost hCov w h,
    Measure.map_apply (renewalTranslatePair_measurable h) hB]

/-- Literal stationary mass transport for all recorded actual weighted
release visits. The cost is evaluated at each actual release time. -/
theorem actual_release_visit_mass_transport {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hCost:Measurable (Function.uncurry cost))
    (hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t):
    (∫⁻w,renewalFullTravelKernel C hC x cost w (renewalUnitCell 0×ˢ univ)∂renewalClockMeasure)=
      ∫⁻w,renewalFullTravelKernel C hC x cost w (univ×ˢ renewalUnitCell 0)∂renewalClockMeasure:=
  renewal_stationary_time_mass_transport (renewalFullTravelKernel C hC x cost)
    (fun _ hB=>renewalFullTravelKernel_eval_measurable hC x cost hB)
    (renewalFullTravelKernel_translate hC x cost hCost hCov)

end Caloric.Actual
