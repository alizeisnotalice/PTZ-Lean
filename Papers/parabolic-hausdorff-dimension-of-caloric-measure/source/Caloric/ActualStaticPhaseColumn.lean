import Caloric.ActualNormalizedRowGlobal
import Caloric.ActualStaticColumnEnvelope
import Caloric.ActualStaticColumnTimeBudget

/-! True single-particle early-age column integration on one genuine
merged closure. The fixed restart killed law is actual Wiener measure,
and the complete static contact time includes the true compact gap
endpoints. The exact 32/5 weighted age integral is proved separately. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

def earlyPhaseTest (a b:ℝ):ℝ→ℝ≥0∞:=
  (Ioo a b∩Ioo a (a+1)).indicator (fun t=>ENNReal.ofReal ((t-a)^(-9/32:ℝ)))

lemma earlyPhaseTest_measurable (a b:ℝ):Measurable (earlyPhaseTest a b) :=
  by
    have hR:Measurable (fun r:ℝ=>r^(-9/32:ℝ)):=by fun_prop
    exact (ENNReal.measurable_ofReal.comp (hR.comp (measurable_id.sub measurable_const))).indicator
      (measurableSet_Ioo.inter measurableSet_Ioo)

lemma actual_static_column_commute (q:Spatial 1→ℝ≥0∞)(hq:Measurable q)
    (U:Set (Spatial 1)){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻y,q y*(∫⁻r,staticGroupEnvelope U y r*g r))=
    ∫⁻r,(∫⁻y,q y*staticGroupEnvelope U y r)*g r := by
  let F (w:Spatial 1×ℝ):ℝ≥0∞:=q w.1*staticGroupEnvelope U w.1 w.2*g w.2
  have hF:Measurable F:=((hq.comp measurable_fst).mul (staticGroupEnvelope_measurable U)).mul (hg.comp measurable_snd)
  calc
    _=∫⁻y,∫⁻r,F (y,r):=by
      apply lintegral_congr;intro y
      have hY:Measurable (fun r:ℝ=>staticGroupEnvelope U y r*g r):=
        ((staticGroupEnvelope_measurable U).comp (measurable_const.prodMk measurable_id)).mul hg
      rw [←lintegral_const_mul _ hY]
      apply lintegral_congr;intro r;unfold F;ac_rfl
    _=∫⁻r,∫⁻y,F (y,r):=by
      rw [←lintegral_prod _ hF.aemeasurable,lintegral_prod_symm _ hF.aemeasurable]
    _=_:=by
      apply lintegral_congr;intro r
      have hY:Measurable (fun y:Spatial 1=>q y*staticGroupEnvelope U y r):=
        hq.mul ((staticGroupEnvelope_measurable U).comp (measurable_id.prodMk measurable_const))
      change (∫⁻y,q y*staticGroupEnvelope U y r*g r)=_
      exact lintegral_mul_const (μ:=volume) (g r) hY

theorem actual_phase_column_density_inequality {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (s:ℝ)(x:Spatial 1){u v:ℝ≥0}(hu:0<u){g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (s+(u:ℝ)+(t:ℝ)))∉Ω↔y∈actualRescaledCantor ρ k):
    (∑e:Fin k→ Bool,∫⁻p,phaseGroupHitTest Ω (actualSpatialGroup ρ e) s x u v g p∂wienerMeasure 1)≤
      ∫⁻r,(∑e:Fin k→ Bool,∫⁻y,killedJointDensity .forward hΩ ((x,timeMake s),u) y*
        staticGroupEnvelope (actualSpatialGroup ρ e) y r)*g r := by
  let C:=actualRescaledCantor ρ k
  let w:KilledStart 1:=((x,timeMake s),u)
  let F (y:Spatial 1):KilledStart 1×Spatial 1:=(w,y)
  let Q (z:KilledStart 1×Spatial 1):ℝ≥0∞:=killedJointDensity .forward hΩ z.1 z.2
  let q:=Q∘F
  have hC:IsCompact C:=actualRescaledCantor_compact hρ (by linarith)
  trace "static-column compact"
  have hF:Measurable F:=measurable_const.prodMk measurable_id
  have hQ:Measurable Q:=killedJointDensity_measurable .forward hΩ
  have hq:Measurable q:=hQ.comp hF
  trace "static-column meas"
  have hK:volume.withDensity q=killedPositionLaw .forward Ω w:=
    killedJointDensity_exact .forward hΩ w hu
  trace "static-column exact"
  have hB(e:Fin k→ Bool):
      (∫⁻p,phaseGroupHitTest Ω (actualSpatialGroup ρ e) s x u v g p∂wienerMeasure 1)≤
        ∫⁻r,(∫⁻y,q y*staticGroupEnvelope (actualSpatialGroup ρ e) y r)*g r := by
    let U:=actualSpatialGroup ρ e
    have hU:MeasurableSet U:=(actualSpatialGroup_compact hρ (by linarith) e).isClosed.measurableSet
    apply (actual_phase_contact_bound hC hΩ hΩc hU s x u v hg hPhase).trans_eq
    let H (y:Spatial 1):=∫⁻r,staticGroupEnvelope U y r*g r
    have hH:Measurable H:=staticGroupEnvelope_action_measurable U hg
    rw [←hK,lintegral_withDensity_eq_lintegral_mul _ hq hH]
    change (∫⁻y,q y*(∫⁻r,staticGroupEnvelope U y r*g r))=_
    exact actual_static_column_commute q hq U hg
  trace "static-column individual"
  change (∑e:Fin k→Bool,∫⁻p,phaseGroupHitTest Ω (actualSpatialGroup ρ e) s x u v g p∂wienerMeasure 1)≤
    ∫⁻r,(∑e:Fin k→Bool,∫⁻y,q y*staticGroupEnvelope (actualSpatialGroup ρ e) y r)*g r
  apply (sum_le_sum fun e _=>hB e).trans_eq
  rw [←lintegral_finsetSum]
  · apply lintegral_congr;intro r;rw [Finset.sum_mul]
  · intro e he
    have hM:Measurable (fun z:ℝ×Spatial 1=>q z.2*staticGroupEnvelope (actualSpatialGroup ρ e) z.2 z.1):=
      (hq.comp measurable_snd).mul ((staticGroupEnvelope_measurable _).comp (measurable_snd.prodMk measurable_fst))
    exact hM.lintegral_prod_right'.mul hg

lemma killedJointDensity_domain_congr {Ω Ω':Set (SpaceTime 1)}
    (hΩ:IsOpen Ω)(hΩ':IsOpen Ω')(h:Ω=Ω')(w:KilledStart 1):
    killedJointDensity .forward hΩ w=killedJointDensity .forward hΩ' w := by
  subst Ω'
  rfl

def literalColumnFactor (L D:ℝ):ℝ:=
  if D<1 then 2^12*D^(-1/2:ℝ) else 2^54*L^2*D^(-19/16:ℝ)

lemma actual_weighted_column_short_integral (C:ℝ≥0∞) :
    (∫⁻r,(Ioc (0:ℝ) 1).indicator (fun r=>C*(ENNReal.ofReal (r^(-9/16:ℝ))*
      ENNReal.ofReal (r^(-9/32:ℝ)))) r)=C*(32/5) := by
  rw [lintegral_indicator measurableSet_Ioc]
  have h1:Measurable (fun r:ℝ=>ENNReal.ofReal (r^(-9/16:ℝ))):=ENNReal.measurable_ofReal.comp (by fun_prop)
  have h2:Measurable (fun r:ℝ=>ENNReal.ofReal (r^(-9/32:ℝ))):=ENNReal.measurable_ofReal.comp (by fun_prop)
  have hBoth:Measurable (fun r:ℝ=>ENNReal.ofReal (r^(-9/16:ℝ))*ENNReal.ofReal (r^(-9/32:ℝ))):=h1.mul h2
  rw [lintegral_const_mul C hBoth,actual_column_short_power_integral]

lemma fullGroupHitTest_fixed_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    {U:Set (Spatial 1)}(hU:MeasurableSet U)(s:ℝ)(x:Spatial 1)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g):
    Measurable (fullGroupHitTest Ω U s x g) := by
  let J(p:SpatialPath 1):UnitInputState×SpatialPath 1:=((s,x),p)
  have hJ:Measurable J:=measurable_const.prodMk measurable_id
  let F(w:UnitInputState×SpatialPath 1):=fullGroupHitTest Ω U w.1.1 w.1.2 g w.2
  have hF:Measurable F:=fullGroupHitTest_joint_measurable hΩ hU hg
  change Measurable (F∘J)
  exact hF.comp hJ

theorem actual_normalized_early_phase_column {K N k:ℕ}(hK:16≤K)(hN:0<N)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (w:ClockListPhase N)(s:ℝ)(x:Spatial 1)(hx:x∈actualRescaledCantor ρ k)
    (hs:s∈normalizedNewestOpen (B:=2*K) hN w)
    (a:MergedEnd (normalizedListLength (2*K) N) (normalizedListOnset (2*K) N w))(hsa:s<a.val):
    let len:=normalizedListLength (2*K) N
    let u:=normalizedListOnset (2*K) N w
    let C:=actualRescaledCantor ρ k
    let Ω:=actualListDomain C len (normalizedListOnset (2*K) N) w
    let L:=√(normalizedListScale (2*K) N:ℝ)
    (∫⁻p,fullGroupHitTest Ω C s x (earlyPhaseTest a.val (nextWindowStart u a.val)) p∂wienerMeasure 1)≤
      ENNReal.ofReal (literalColumnFactor L (a.val-s))*(32/5) := by
  dsimp
  let B:=2*K
  let len:=normalizedListLength B N
  let u:=normalizedListOnset B N w
  let C:=actualRescaledCantor ρ k
  let Ω:=actualListDomain C len (normalizedListOnset B N) w
  let L:=√(normalizedListScale B N:ℝ)
  let opened:=normalizedNewestOpen (B:=B) hN w
  let b:=nextWindowStart u a.val
  let v:ℝ≥0:=min 1 ((b-a.val).toNNReal)
  let D:ℝ≥0:=(a.val-s).toNNReal
  let g:=earlyPhaseTest a.val b
  let gRel(r:ℝ):=g (a.val+r)
  have hB:1≤B:=by unfold B;omega
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=actualRescaledCantor_compact hρ hρ1
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B N:ℝ) from normalizedListScale_ge_one hB)
  have hA:1≤normalizedListScale B N:=normalizedListScale_ge_one hB
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed len (normalizedListOnset B N) w
  have hDom:Ω=(compactAbsorbingTarget C B (normalizedListScale B N:ℝ) (normalizedListOnsetAll B N w) (some N))ᶜ :=
    normalizedListDomain_eq_source B N w
  have hΩc:Ωᶜ.Nonempty:=by
    rw [hDom,compl_compl]
    exact actual_list_target_nonempty hK (by linarith :0<normalizedListScale B N)
      _ (normalizedListOnsetAll_source_gap hB w) hC ⟨x,hx⟩
  have hGap(j:Fin N)(m n:ℤ)(hmn:m<n):((n-m:ℤ):ℝ)≤u j n-u j m:=
    normalizedListOnset_integer_gap hB w j hmn
  have hFuture:=normalizedList_future_starts hB hN w
  have hb:=nextWindowStart_isLeast u hGap hFuture a.val
  have hStrip:=actual_closed_phase_strip len u a.property hb
  have hD:0<D:=Real.toNNReal_pos.2 (sub_pos.2 hsa)
  have hDE:(D:ℝ)=a.val-s:=Real.coe_toNNReal _ (sub_nonneg.2 hsa.le)
  have hv:v≤1:=min_le_left _ _
  have hvb:a.val+(v:ℝ)≤b:=by
    unfold v;rw [NNReal.coe_min,NNReal.coe_one,Real.coe_toNNReal _ (sub_nonneg.2 hb.1.2)]
    linarith [min_le_right (1:ℝ) (b-a.val)]
  have hClosedD:Disjoint (Icc a.val (a.val+(v:ℝ))) (listWindowOpen len u):=hStrip.mono_left (Icc_subset_Icc le_rfl hvb)
  have hClosed:Disjoint (Icc a.val (a.val+(v:ℝ))) opened:=hClosedD.mono_right (normalizedNewestOpen_subset hN w)
  have hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (s+(D:ℝ)+(t:ℝ)))∉Ω↔y∈C:=by
    intro t ht y
    have ht':(t:ℝ)≤(v:ℝ):=by exact_mod_cast ht
    have hT:s+(D:ℝ)+(t:ℝ)=a.val+(t:ℝ):=by rw [hDE];ring
    rw [hT]
    have hClosedT:a.val+(t:ℝ)∉listWindowOpen len u:=fun h=>
      Set.disjoint_left.mp hClosedD ⟨by linarith [t.property],by linarith⟩ h
    change ¬(y∉C∨a.val+(t:ℝ)∈listWindowOpen len u)↔y∈C
    simp [hClosedT]
  have hg:Measurable gRel:=(earlyPhaseTest_measurable a.val b).comp (measurable_const.add measurable_id)
  have hSupp:∀t,t∉Ioc a.val (a.val+(v:ℝ))→ g t=0:=by
    intro t ht;unfold g earlyPhaseTest;apply indicator_of_notMem
    intro h;apply ht
    unfold v;rw [NNReal.coe_min,NNReal.coe_one,Real.coe_toNNReal _ (sub_nonneg.2 hb.1.2)]
    exact ⟨h.1.1,by linarith [show t-a.val≤min 1 (b-a.val) from le_min (by linarith [h.2.2]) (by linarith [h.1.2])]⟩
  have hRelSupp:∀r,r∉Ioc (0:ℝ) 1→ gRel r=0:=by
    intro r hr;unfold gRel g earlyPhaseTest;apply indicator_of_notMem
    intro h;apply hr;exact ⟨by linarith [h.2.1],by linarith [h.2.2]⟩
  have hRelBound(r:ℝ):gRel r≤ENNReal.ofReal (r^(-9/32:ℝ)):=by
    unfold gRel g earlyPhaseTest
    by_cases ht:a.val+r∈Ioo a.val b∩Ioo a.val (a.val+1)
    · rw [indicator_of_mem ht,show a.val+r-a.val=r by ring]
    · rw [indicator_of_notMem ht];exact zero_le
  change (∫⁻p,fullGroupHitTest Ω C s x g p∂wienerMeasure 1)≤
    ENNReal.ofReal (literalColumnFactor L (a.val-s))*(32/5)
  rw [show literalColumnFactor L (a.val-s)=literalColumnFactor L (D:ℝ) by rw [hDE]]
  have hLabels:(fun p:SpatialPath 1=>fullGroupHitTest Ω C s x g p)=
      (fun p=>∑e:Fin k→Bool,fullGroupHitTest Ω (actualSpatialGroup ρ e) s x g p):=by
    funext p
    exact fullGroupHitTest_sum_labels hρ hρ3 Ω s x g p
  rw [hLabels]
  have hAbs:Measurable g:=earlyPhaseTest_measurable a.val b
  have hPre(e:Fin k→Bool):Measurable (fun p:SpatialPath 1=>fullGroupHitTest Ω (actualSpatialGroup ρ e) s x g p):=
    fullGroupHitTest_fixed_measurable hΩ (actualSpatialGroup_compact hρ hρ1 e).isClosed.measurableSet s x hAbs
  rw [lintegral_finsetSum _ (fun e _=>hPre e)]
  have hEach(e:Fin k→ Bool):
      (∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ e) s x g p∂wienerMeasure 1)≤
        ∫⁻p,phaseGroupHitTest Ω (actualSpatialGroup ρ e) s x D v gRel p∂wienerMeasure 1 :=
    lintegral_mono fun p=>by
      simpa only [if_pos hsa] using fullGroupHitTest_closed_cell_le Ω (actualSpatialGroup ρ e) opened x p g hs hClosed hSupp
  apply (sum_le_sum fun e _=>hEach e).trans
  apply (actual_phase_column_density_inequality hρ hρ3 hΩ hΩc s x hD hg hPhase).trans
  let q:=killedJointDensity .forward hΩ ((x,timeMake s),D)
  have hCoeff:0≤literalColumnFactor L (D:ℝ):=by unfold literalColumnFactor;split_ifs <;> positivity
  have hSpatial(r:ℝ)(hr:0<r)(hr1:r≤1):
      (∑e:Fin k→ Bool,∫⁻y,q y*staticGroupEnvelope (actualSpatialGroup ρ e) y r)≤
        ENNReal.ofReal (literalColumnFactor L (D:ℝ)*r^(-9/16:ℝ)) := by
    unfold literalColumnFactor
    by_cases h:(D:ℝ)<1
    · rw [if_pos h]
      have hq:∀ᵐy∂volume,q y≤heatWeight (y-x) (D:ℝ):=actual_killed_free_density .forward hΩ s hD x
      apply (sum_le_sum fun e _=>lintegral_mono_ae (hq.mono fun y hy=>
        mul_le_mul' hy le_rfl)).trans
      exact actual_small_static_column hk hρ hSmall hSepρ (by exact_mod_cast hD) h.le hr hr1 x
    · rw [if_neg h]
      have hD1:1≤D:=by exact_mod_cast (le_of_not_gt h)
      let Ω':Set (SpaceTime 1):=(compactAbsorbingTarget C B (normalizedListScale B N:ℝ) (normalizedListOnsetAll B N w) (some N))ᶜ
      have hΩ':IsOpen Ω':=(compactAbsorbingTarget_closed hC.isClosed B (normalizedListScale B N:ℝ)
        (normalizedListOnsetAll B N w) (some N)).isOpen_compl
      have hq:=actual_list_survival_density hK hA (normalizedListOnsetAll B N w)
        (normalizedListOnsetAll_source_gap hB w) hC ⟨x,hx⟩ s x hx hD1
      change (∀ᵐy∂volume,killedJointDensity .forward hΩ' ((x,timeMake s),D) y≤_) at hq
      rw [killedJointDensity_domain_congr hΩ' hΩ hDom.symm ((x,timeMake s),D)] at hq
      have hq':∀ᵐy∂volume,q y≤ENNReal.ofReal
          (2^30*L^2*(1+infDist y C)^(3/4:ℝ)*(D:ℝ)^(-5/4:ℝ)*exp (-‖y-x‖^2/(16*(D:ℝ)))) := by
        filter_upwards [hq] with y hy
        simpa only [norm_sub_rev y x] using hy
      exact actual_large_static_column hk hρ hSmall (by exact_mod_cast hD1) hr hr1 hL x (u:=q) hq' 
  trace "static-column hSpatial"
  have hBound(r:ℝ):(∑e:Fin k→ Bool,∫⁻y,q y*staticGroupEnvelope (actualSpatialGroup ρ e) y r)*gRel r≤
      (Ioc (0:ℝ) 1).indicator (fun r=>ENNReal.ofReal (literalColumnFactor L (D:ℝ))*
        (ENNReal.ofReal (r^(-9/16:ℝ))*ENNReal.ofReal (r^(-9/32:ℝ)))) r := by
    by_cases hr:r∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem hr,←mul_assoc,←ENNReal.ofReal_mul hCoeff]
      exact mul_le_mul' (hSpatial r hr.1 hr.2) (hRelBound r)
    · rw [hRelSupp r hr,mul_zero,indicator_of_notMem hr]
  trace "static-column pointwise"
  exact (lintegral_mono hBound).trans_eq (actual_weighted_column_short_integral (ENNReal.ofReal (literalColumnFactor L (D:ℝ))))

end Caloric.Actual
