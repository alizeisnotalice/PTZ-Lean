import R248.ActualExtendedOscillation

/-! Genuine all bounded measurable inputs, not just the truncated L²
norm. Overlap invariance identifies all admissible cutoffs modulo a
constant in each coordinate. -/
namespace R248.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

def BoundedData (d:ℕ):Type:= {f:Space d→ℂ // Measurable f ∧ ∀ x,‖f x‖≤1}

def admissibleCutoffs {d:ℕ} (S:Set (Space d)):Type:={R:ℝ // 1≤R ∧ ∀ x∈S,2*‖x‖≤R}

def fullLocalRep {d:ℕ} (hd:0<d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0<r})
    (f:BoundedData d) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):L2Space d:=
  localLift (geometricRegion b c r.val) (geometricRegion_closed b c r.val).measurableSet
    (extendedLocalLp hd j R.property.1 (geometricRegion_closed b c r.val).measurableSet
      (region_volume_pos_finite b c r.val r.property).2 R.property.2 f.property.1 f.property.2)

def fullRieszNorm {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):ℝ≥0∞:=
  ⨆ (f:BoundedData d) (c:Space d) (r:{r:ℝ // 0<r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>fullLocalRep hd b c r f R j))

def fullRieszVectorNorm {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent):ℝ≥0∞:=
  ⨆ (f:BoundedData d) (c:Space d) (r:{r:ℝ // 0<r}) (R:admissibleCutoffs (geometricRegion b c r.val)),
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f R))

theorem fullLocalRep_ae {d:ℕ} (hd:0<d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0<r})
    (f:BoundedData d) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):
    fullLocalRep hd b c r f R j=ᵐ[volume.restrict (geometricRegion b c r.val)]
      localExtended j R.val f.property.1 f.property.2:=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hfin:volume S<∞:=(region_volume_pos_finite b c r.val r.property).2
  have H:=localLift_ae S hS (extendedLocalLp hd j R.property.1 hS hfin R.property.2 f.property.1 f.property.2)
  exact H.trans (localExtended_memLp hd j R.property.1 hS hfin R.property.2 f.property.1 f.property.2).coeFn_toLp

theorem admissibleCutoffs_nonempty {d:ℕ} (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0<r}):
    Nonempty (admissibleCutoffs (geometricRegion b c r.val)):=by
  refine ⟨⟨max 1 (2*(‖c‖+r.val*Real.sqrt d)),le_max_left _ _,?_⟩⟩
  intro x hx
  have H:‖x-c‖≤r.val*Real.sqrt d:=by
    simpa [Metric.mem_closedBall,dist_eq_norm] using geometricRegion_bounded b c r.property.le hx
  have Hn:=norm_add_le (x-c) c
  rw [sub_add_cancel] at Hn
  exact (by linarith : 2*‖x‖≤2*(‖c‖+r.val*Real.sqrt d)).trans (le_max_right _ _)

theorem fullLocalRep_overlap_osc {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent)
    (c:Space d) (r:{r:ℝ // 0<r}) (f:BoundedData d)
    (R T:admissibleCutoffs (geometricRegion b c r.val)):
    localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f T)=
      localOscillation p (geometricRegion b c r.val) (fullLocalRep hd b c r f R):=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  have hOrdered (U V:admissibleCutoffs S) (hUV:U.val≤V.val):
      localOscillation p S (fullLocalRep hd b c r f V)=localOscillation p S (fullLocalRep hd b c r f U):=by
    apply localOscillation_ae_add_constant S hP.1 hP.2 p _ _
      (fun j=>originRingConstant j U.val V.val f.val)
    intro i
    have hE:=ae_restrict_of_ae (s:=S) (localExtended_ae_overlap hd i U.property.1 hUV f.property.1 f.property.2)
    filter_upwards [hE,ae_restrict_mem hS,fullLocalRep_ae hd b c r f U i,fullLocalRep_ae hd b c r f V i] with x he hx hu hv
    rw [hv,hu]
    have H:=he (U.property.2 x hx)
    unfold originRingConstant
    linear_combination H
  rcases le_total R.val T.val with h|h
  · exact hOrdered R T h
  · exact (hOrdered T R h).symm

theorem full_scalar_le_vector {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d):
    fullRieszNorm hd b p j≤fullRieszVectorNorm hd b p:=by
  unfold fullRieszNorm fullRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  apply iSup_le;intro R
  have H:=finite_local_coordinate_le p (geometricRegion b c r.val) (region_volume_pos_finite b c _ r.property).2
    (fullLocalRep hd b c r f R) j
  exact (ENNReal.ofReal_le_ofReal H).trans (le_iSup_of_le f (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl))))

theorem full_vector_of_truncated_two_bound {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent)
    {L:ℝ} (hL:0≤L) (h:truncatedRieszVectorNorm d b .two≤ENNReal.ofReal L):
    fullRieszVectorNorm hd b p≤ENNReal.ofReal L:=by
  unfold fullRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  apply iSup_le;intro R
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  let μ:Measure (Space d):=volume.restrict S
  let F:ℕ→Fin d→Lp ℂ 2 μ:=fun n j=>correctedLocalLp j R.val (R.val+n) hP.2 f.property.1 f.property.2
  let G:Fin d→Lp ℂ 2 μ:=fun j=>extendedLocalLp hd j R.property.1 hS hP.2 R.property.2 f.property.1 f.property.2
  have hT:Tendsto F atTop (𝓝 G):=tendsto_pi_nhds.mpr (fun j=>extendedLocalLp_tendsto hd j R.property.1 hS hP.2 R.property.2 f.property.1 f.property.2)
  have hOsc:Tendsto (fun n=>localOscillation .two S (fun j=>localLift S hS (F n j))) atTop
      (𝓝 (localOscillation .two S (fullLocalRep hd b c r f R))):=
    ((localLift_osc_two_continuous S hS hP.2).continuousAt.tendsto.comp hT)
  have hN:∀ n,localOscillation .two S (fun j=>localLift S hS (F n j))≤L:=by
    intro n
    let g:=cutoffL2 (R.val+n) f.property.1 f.property.2
    have hgb:g∈boundedL2Inputs d:=cutoffL2_bounded _ f.property.1 f.property.2
    have hEq:=localOscillation_ae_add_constant S hP.1 hP.2 .two
        (fun j=>localLift S hS (F n j)) (fun j:Fin d=>riesz j g)
        (fun j=> -originRingConstant j R.val (R.val+n) f.val)
        (by
          intro i
          have H:=localLift_ae S hS (F n i)
          have hF: F n i=ᵐ[μ] correctedCutoff i R.val (R.val+n) f.property.1 f.property.2:=
             (correctedCutoff_memLp i R.val (R.val+n) hP.2 f.property.1 f.property.2).coeFn_toLp
          exact (H.trans hF).mono (fun x hx=>by rw [hx];rfl))
    rw [hEq]
    have hSup:ENNReal.ofReal (localOscillation .two S (fun j:Fin d=>riesz j g))≤truncatedRieszVectorNorm d b .two:=
      le_iSup_of_le (⟨g,hgb⟩:boundedL2Inputs d) (le_iSup_of_le c (le_iSup_of_le r le_rfl))
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (hSup.trans h)
  have hTwo:=le_of_tendsto hOsc (Eventually.of_forall hN)
  apply ENNReal.ofReal_le_ofReal
  cases p with
  | two=>exact hTwo
  | one=>exact (finite_local_osc_one_le_two S hP.1 hP.2 _).trans hTwo

theorem supported_L2_actual_extension {d:ℕ} (hd:0<d) (b:GeometricBasis) (p:OscExponent) (j:Fin d)
    (c:Space d) (r:{r:ℝ // 0<r}) (f:L2Space d) (hf:f∈boundedL2Inputs d)
    {B:ℝ} (hSupp:∀ᵐ x ∂volume,B<‖x‖→f x=0):
    ENNReal.ofReal (localOscillation p (geometricRegion b c r.val) (fun _:Fin 1=>riesz j f))≤fullRieszNorm hd b p j:=by
  let S:=geometricRegion b c r.val
  have hS:MeasurableSet S:=(geometricRegion_closed b c r.val).measurableSet
  have hP:=region_volume_pos_finite b c r.val r.property
  let g:Space d→ℂ:=(cutoffRegion B ∩ {x|‖f x‖≤1}).indicator f
  have hgM:Measurable g:=(Lp.stronglyMeasurable f).measurable.indicator
      ((cutoffRegion_measurable B).inter (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const))
  have hgB:∀ x,‖g x‖≤1:=by
    intro x
    unfold g
    by_cases hx:x∈cutoffRegion B ∩ {x:Space d|‖f x‖≤1}
    · rw [indicator_of_mem hx]
      exact hx.2
    · simp [hx]
  have hfg:g=ᵐ[volume] f:=by
    filter_upwards [hf,hSupp] with x hx hs
    unfold g
    by_cases h:‖x‖≤B
    · exact indicator_of_mem (show x∈cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from ⟨h,hx⟩) _
    · rw [indicator_of_notMem (show x∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>h H.1),hs (lt_of_not_ge h)]
  let G:BoundedData d:=⟨g,hgM,hgB⟩
  obtain ⟨R₀⟩:=admissibleCutoffs_nonempty b c r
  let R:admissibleCutoffs S:=⟨max R₀.val B,R₀.property.1.trans (le_max_left _ _),fun x hx=>(R₀.property.2 x hx).trans (le_max_left _ _)⟩
  have hCut:cutoffL2 R.val hgM hgB=f:=by
    apply Lp.ext
    filter_upwards [cutoffL2_ae R.val hgM hgB,hfg] with x hx hgf
    rw [hx]
    unfold cutoff
    by_cases h:x∈cutoffRegion R.val
    · rw [indicator_of_mem h,hgf]
    · have hOut:x∉cutoffRegion B:=fun H=>h (show ‖x‖≤R.val from (show ‖x‖≤B from H).trans (le_max_right _ _))
      have hz:g x=0:=indicator_of_notMem (show x∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>hOut H.1) _
      rw [indicator_of_notMem h,←hgf,hz]
  have hTail:∀ x,tailCorrection j R.val g x=0:=by
    intro x
    unfold tailCorrection
    rw [integral_eq_zero_of_ae]
    filter_upwards [ae_restrict_mem (outerRegion_measurable (d:=d) R.val)] with y hy
    have hOut:y∉cutoffRegion B:=fun H=>not_lt_of_ge ((show ‖y‖≤B from H).trans (le_max_right _ _)) hy
    have hz:g y=0:=indicator_of_notMem (show y∉cutoffRegion B ∩ {x:Space d|‖f x‖≤1} from fun H=>hOut H.1) _
    rw [hz,mul_zero]
    rfl
  have hAE:fullLocalRep hd b c r G R j=ᵐ[volume.restrict S] riesz j f:=by
    filter_upwards [fullLocalRep_ae hd b c r G R j] with x hx
    change _=localExtended j R.val hgM hgB x at hx
    rw [hx]
    unfold localExtended
    rw [hCut,hTail,add_zero]
  have hEq:=localOscillation_ae_add_constant S hP.1 hP.2 p (fun _:Fin 1=>fullLocalRep hd b c r G R j)
      (fun _:Fin 1=>riesz j f) (fun _=>0) (fun _=>hAE.mono (fun x hx=>by dsimp only;rw [hx,add_zero]))
  unfold fullRieszNorm
  rw [←hEq]
  exact le_iSup_of_le G (le_iSup_of_le c (le_iSup_of_le r (le_iSup_of_le R le_rfl)))

end
end R248.Actual
