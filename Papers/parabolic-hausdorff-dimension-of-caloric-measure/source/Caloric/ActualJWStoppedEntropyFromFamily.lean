import Caloric.ActualJWStoppedContourLocal
import Caloric.ActualJWStoppedEntropyInterface
/-! Final finite entropy arithmetic on the genuine stopped
configuration and its actual level curves. The signed lower bound
on the same curves is supplied by the true Green/critical/Stokes
proof; no comparison to a surrogate measure. Source-only receiver
pending that independently proved theorem. -/
noncomputable section
open scoped Classical ENNReal BigOperators Topology
namespace Caloric.Actual
open Set Metric MeasureTheory Filter
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

theorem contourCarrier_zero_bound (C:JWStoppingState N k O A)
    (hBound:gridComplexHomeomorph N '' C.actualObstacle⊆ball (0:ℂ) (1/2:ℝ)):
    C.contourCarrier 0⊆closedBall (0:ℂ) (1/2:ℝ):=by
  rintro z ⟨x,hx,rfl⟩
  have h:=hBound (mem_image_of_mem (gridComplexHomeomorph N) hx)
  apply ball_subset_closedBall
  simpa [contourChart_apply,gridComplexHomeomorph_apply] using h

theorem stoppedContour_typeII_sum_transfer (D:JWStoppingState N k O A)(b:ℂ)(e:ℝ):
    ∑i∈(Finset.univ.filter (fun i:↥D.active=>i.val∈jwStoppedTypeII D e)),
      (D.contourLaw b (D.contourDisk b i.val)).toReal=
      ∑P∈jwStoppedTypeII D e,(D.actualStateLaw P.cell).toReal:=by
  have hMem(P:JWGridSquare N)(hP:P∈jwStoppedTypeII D e):P∈D.active:=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
  apply Finset.sum_bij (fun i _=>i.val)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj h
    exact Subtype.ext h
  · intro P hP
    refine ⟨⟨P,hMem P hP⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩,rfl⟩
  · intro i hi
    rw [D.contourLaw_measure_disk b i.property]

end JWStoppingState

def jwContourEntropyConstant:ℝ:=max 1 (3*jwAllGradientFactor/Real.log 2)

def jwContourBadMassConstant:ℝ:=4*(Real.log jwContourEntropyConstant+2+Real.log 2)

theorem jwContourBadMassConstant_nonneg:0≤jwContourBadMassConstant:=by
  have hC:1≤jwContourEntropyConstant:=le_max_left _ _
  have h1:=Real.log_nonneg hC
  have h2:=Real.log_nonneg (by norm_num:1≤(2:ℝ))
  unfold jwContourBadMassConstant
  linarith

theorem jw_actual_stopped_entropy_from_family {e:ℝ}(he:0<e):
    ∀ᶠN:ℕ in atTop,∀{k:ℕ}{O A:Finset (JWGridSquare N)}
      (D:JWStoppingState N k O A),(hNe:D.active.Nonempty)→
      ∀(hBound:D.contourCarrier 0⊆closedBall (0:ℂ) (1/2:ℝ))
      {M:ℝ},1≤M→M^2≤Real.log (1/jwMesh N)→
      ∀(q:∀i:↥D.active,JWStoppingState.StoppedContourData D 0 M i.val),
      -(Real.log 2)≤∑i,D.stoppedContourSigned 0 q i→
      ∑P∈jwStoppedTypeII D e,(D.actualStateLaw P.cell).toReal≤
        jwContourBadMassConstant*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e:=by
  have hC:1≤jwContourEntropyConstant:=le_max_left _ _
  filter_upwards [jw_entropy_bad_mass_eventually he jwBoundaryGradientFactor_nonneg hC,
    eventually_ge_atTop (1:ℕ)] with N hNum hN
  have hN':0<N:=by omega
  intro k O A D hNe hBound M hM hM2 q hSigned
  let I:=↥D.active
  let V:Finset I:=Finset.univ.filter (fun i=>i.val∈jwStoppedTypeII D e)
  let m:I→ℝ:=fun i=>(D.contourLaw 0 (D.contourDisk 0 i.val)).toReal
  let E:I→ℝ:=D.stoppedContourSigned 0 q
  let P:I→ℝ:=D.stoppedContourPositive 0 q
  let g:I→ℝ:=fun i=>(q i).bound
  have hBad:∀i∈V,0<g i∧g i≤jwBoundaryGradientFactor*(jwMesh N)^(e/2)∧
      E i≤m i*Real.log (g i):=by
    intro i hi
    have hiType:i.val∈jwStoppedTypeII D e:=(Finset.mem_filter.mp hi).2
    obtain ⟨_,hSmall⟩:=Finset.mem_filter.mp hiType
    have hSmall':(D.actualStateLaw i.val.cell).toReal≤D.contourRadius i.val*(jwMesh N)^(e/2):=
      hSmall.le
    have hGrad:=D.stoppedContour_small_gradient 0 q i
      (jwMesh_pos N) (jwMesh_lt_one hN').le (by positivity:0<e/2) hSmall'
    exact ⟨(q i).localContour.bound_pos,hGrad,(q i).localContour.signed_entropy_bound⟩
  have hTotal:∑i:I,P i≤Real.log (jwContourEntropyConstant*M^2*Real.log (1/jwMesh N)):=by
    exact D.stoppedContour_positive_total 0 q hN' hM hNe hBound
  have hh:=hNum (Finset.univ:Finset I) V (Finset.subset_univ V) m E P g M
    (by linarith:0<M) hM2 (fun _ _=>ENNReal.toReal_nonneg)
    (fun i _=>(q i).localContour.positive_entropy_nonneg)
    (fun i _=>(q i).localContour.entropy_le_positive)
    hBad hSigned hTotal
  rw [←D.stoppedContour_typeII_sum_transfer 0 e]
  exact hh

/-- Converts the exact eventually finite arithmetic receiver to the
source's uniform stopped entropy statement. The remaining two
genuine proof inputs are a constructed simultaneous physical contour
family and the lower bound for that same family's normalized signed
entropy, not a hypothesized final dimension or mass theorem. -/
theorem jw_actual_stoppedEntropy_of_contours
    (hContours:∀{N k:ℕ}{O A:Finset (JWGridSquare N)}
      (D:JWStoppingState N k O A),D.active.Nonempty→
      D.contourCarrier 0⊆closedBall (0:ℂ) (1/2:ℝ)→
      ∀{M:ℝ},1≤M→2≤k→
      (∀P∈D.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
        D.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))→
      ∃q:∀i:↥D.active,JWStoppingState.StoppedContourData D 0 M i.val,
        -(Real.log 2)≤∑i,D.stoppedContourSigned 0 q i):
    JWActualStoppedEntropyAll:=by
  intro e he he8
  obtain ⟨N0,hN0⟩:=eventually_atTop.1 (jw_actual_stopped_entropy_from_family he)
  refine ⟨jwContourBadMassConstant,jwContourBadMassConstant_nonneg,N0,2,1,?_⟩
  intro N k hN hk O A D hNe hB M hM0 hM hM2 hGrowth
  have hBound:=D.contourCarrier_zero_bound hB
  obtain ⟨q,hQ⟩:=hContours D hNe hBound hM hk hGrowth
  exact hN0 N hN D hNe hBound hM hM2 q hQ

#print axioms JWStoppingState.contourCarrier_zero_bound
#print axioms JWStoppingState.stoppedContour_typeII_sum_transfer
#print axioms jw_actual_stopped_entropy_from_family
#print axioms jw_actual_stoppedEntropy_of_contours
end Caloric.Actual
