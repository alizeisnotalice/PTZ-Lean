import Caloric.ActualRenewalPastReconstruct
import Mathlib.Topology.Compactness.Compact

/-! Actual older-clock contact-time event, with all external path
and other clocks fixed. The preassigned closed time gate can be
the set of Brownian/Cantor contacts at which every other listed
clock is closed. Borel measurability uses compact projection of the
genuine joint closed set, including tangencies and window endpoints;
past observability uses reconstruction only of already elapsed
onsets. Source-only draft, not accepted before kernel validation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

theorem renewalGap_continuous (k:ℤ):Continuous (fun ω:RenewalSample=>renewalGap ω k):=by
  change Continuous (fun ω:RenewalSample=>(26:ℝ)+max 0 (ω k))
  have hE:Continuous (fun ω:RenewalSample=>ω k):=continuous_apply k
  exact (continuous_const:Continuous (fun _:RenewalSample=>(26:ℝ))).add
    ((continuous_const:Continuous (fun _:RenewalSample=>(0:ℝ))).max hE)

theorem palmOnset_continuous (k:ℤ):Continuous (fun ω:RenewalSample=>palmOnset ω k):=by
  cases k with
  | ofNat n=>
    change Continuous (fun ω=>∑ i∈Finset.range n,renewalGap ω (i:ℤ))
    exact continuous_finsetSum _ (fun i _=>renewalGap_continuous _)
  | negSucc n=>
    change Continuous (fun ω=>-(∑ i∈Finset.range (n+1),renewalGap ω (-(i:ℤ)-1)))
    exact (continuous_finsetSum _ (fun i _=>renewalGap_continuous _)).neg

theorem renewalOnset_continuous (j:ℤ):Continuous (fun w:RenewalPhase=>renewalOnset w j):=
  ((palmOnset_continuous j).comp continuous_fst).sub continuous_snd

/-- The actual open windows are jointly OPEN in phase and physical
time, independently of phase-flow discontinuities at renewals. -/
theorem renewalActualOpenAt_joint_open:
    IsOpen {v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1}:=by
  have he:{v:RenewalPhase×ℝ|renewalActualOpenAt v.2 v.1}=
      ⋃j:ℤ,{v|renewalOnset v.1 j<v.2∧v.2<renewalOnset v.1 j+1}:=by
    ext v
    simp [renewalActualOpenAt,clockOpenWindows,Set.mem_Ioo]
  rw [he]
  exact isOpen_iUnion fun j=>
    (isOpen_lt ((renewalOnset_continuous j).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (((renewalOnset_continuous j).comp continuous_fst).add continuous_const))

/-- Actual physical closed-contact event with a fixed continuous-path
closed external time gate A. No measurability of future proposals is
assumed. The λ=1 units are used here; arbitrary scale by replacing
physical time s by s/r, with r>0. -/
def renewalHitBy (A:Set ℝ)(t0 t r:ℝ):Set RenewalPhase:=
  {w|∃s∈A,s∈Icc t0 t∧¬renewalActualOpenAt (s/r) w}

theorem renewalHitBy_closed {A:Set ℝ}(hA:IsClosed A)(t0 t r:ℝ):
    IsClosed (renewalHitBy A t0 t r):=by
  let I:=Icc t0 t
  letI:CompactSpace I:=isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let B:Set (RenewalPhase×I):={v|v.2.val∈A∧¬renewalActualOpenAt (v.2.val/r) v.1}
  have hC:IsClosed {v:RenewalPhase×I|v.2.val∈A}:=
    hA.preimage (continuous_subtype_val.comp continuous_snd)
  have hN:IsClosed {v:RenewalPhase×I|¬renewalActualOpenAt (v.2.val/r) v.1}:=by
    let f:RenewalPhase×I→RenewalPhase×ℝ:=fun v=>(v.1,v.2.val/r)
    have hf:Continuous f:=continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).div_const r)
    exact (renewalActualOpenAt_joint_open.preimage hf).isClosed_compl
  have hB:IsClosed B:=hC.inter hN
  have he:renewalHitBy A t0 t r=Prod.fst '' B:=by
    ext w
    constructor
    · rintro ⟨s,hs,hI,hc⟩
      exact ⟨(w,⟨s,hI⟩),⟨hs,hc⟩,rfl⟩
    · rintro ⟨⟨v,s⟩,hv,rfl⟩
      exact ⟨s.val,hv.1,s.property,hv.2⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hB

/-- Genuine stop-event measurability at the physical time t, after
rescaling the observed older clock into its unit-gap clock. -/
theorem renewalHitBy_adapted {A:Set ℝ}(hA:IsClosed A)(t0 t:ℝ){r:ℝ}(hr:0<r):
    MeasurableSet[renewalPastFiltration (t/r)] (renewalHitBy A t0 t r):=by
  let B:=renewalPastReconstruct (t/r) ⁻¹' renewalHitBy A t0 t r
  refine ⟨B,(renewalPastReconstruct_measurable _)
    (renewalHitBy_closed hA t0 t r).measurableSet,?_⟩
  ext w
  change renewalPastReconstruct (t/r) (renewalHistory (t/r) w)∈renewalHitBy A t0 t r↔
    w∈renewalHitBy A t0 t r
  unfold renewalHitBy
  constructor
  · rintro ⟨s,hs,hI,hN⟩
    have hle:s/r≤t/r:=div_le_div_of_nonneg_right hI.2 hr.le
    exact ⟨s,hs,hI,fun ho=>hN ((renewalPastReconstruct_windows hle w).mpr ho)⟩
  · rintro ⟨s,hs,hI,hN⟩
    have hle:s/r≤t/r:=div_le_div_of_nonneg_right hI.2 hr.le
    exact ⟨s,hs,hI,fun ho=>hN ((renewalPastReconstruct_windows hle w).mp ho)⟩

end Caloric.Actual
