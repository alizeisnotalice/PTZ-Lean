import Caloric.ActualJWOriginalCellContent
/-! Complete actual finite stopped configuration for each separated
padded original color class, after zero-capacity disposal and the
initial compact-to-disks conversion. This delivers the true §2
geometric/measure conclusions and the Type I compact content
estimate. The later level-curve entropy estimate is separate.
Source-only. -/
noncomputable section
open scoped Classical NNReal ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory
open Caloric.JWFrostman JWGridSquare
namespace JWStoppingState

theorem actual_JW_class_stopped {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→
      ∀(O:Finset (JWGridSquare N))(hFine:∀P∈O,(P.level:ℕ)=N)
      (K:JWGridSquare N→Set (Fin 2→ℝ)),
      (∀P∈O,IsCompact (K P)∧K P⊆P.closedSquare 0)→
      (∀P∈O,2*P.side≤1)→
      (∀P∈O,∀Q∈O,P≠Q→Disjoint (P.closedSquare k) (Q.closedSquare 0))→
      (∃T∈O,HasGridInnerBall N (K T))→
      ∀M:ℝ,2≤M→
      let S:=initialPositiveCells O K
      let r:=initialRadius ε K
      let μ:=gridInfinityLaw N (⋃P∈O,K P)
      ∃D:JWStoppingState N k S (allAncestors S),
        D.active.Nonempty∧
        (∀Q,¬D.heavy D.actualStateLaw M Q)∧
        (∀Q∈O,Q∉S→μ (K Q)=0)∧
        (∑P∈D.retainedHeavy,P.side)≤16/M∧
        (∀P∈D.retainedOriginal,(1/16:ℝ)*(μ (K P)).toReal≤(D.actualStateLaw P.cell).toReal)∧
        (∀P∈D.retainedOriginal,D.radius P=r P)∧
        (∀P∈D.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
          D.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))∧
        (∀p>0,∀s:NNReal,0<s→(1+ε)*p≤(s:ℝ)→∀P∈D.retainedOriginal,
          (jwHausdorffContent (s:ℝ) (physicalPoint N '' K P)).toReal≤
            jwOriginalContentConstant s p*(physicalMesh N*D.radius P)^p):=by
  obtain ⟨R₁,hR₁,H₁⟩:=actualInitial_conversion hε hε1
  obtain ⟨R₂,hR₂,H₂⟩:=actual_JW_terminated_state hε hε1
  refine ⟨max R₁ R₂,hR₁.trans (le_max_left _ _),?_⟩
  intro R hR N k hRk O hFine K hK hSide hAnn hAnchor M hM
  let S:=initialPositiveCells O K
  let r:=initialRadius ε K
  let L:=⋃P∈O,K P
  let μ:=gridInfinityLaw N L
  let LS:=⋃P∈S,K P
  let μS:=gridInfinityLaw N LS
  have hSO:S⊆O:=Finset.filter_subset _ _
  have hSC:∀P∈S,0<jwLogCapacity (P.normalizedPoint '' K P):=fun P hP=>
    (Finset.mem_filter.mp hP).2
  have hSN:∀P∈S,(K P).Nonempty:=by
    intro P hP
    by_contra H
    have hE:K P=∅:=Set.not_nonempty_iff_eq_empty.mp H
    have h:=hSC P hP
    rw [hE,image_empty,jwLogCapacity_empty] at h
    exact (lt_irrefl _ h)
  have hSComp:∀P∈S,IsCompact (K P)∧(K P).Nonempty∧K P⊆P.closedSquare 0:=
    fun P hP=>⟨(hK P (hSO hP)).1,hSN P hP,(hK P (hSO hP)).2⟩
  have hClosed:∀P∈O,∀Q∈O,P≠Q→Disjoint (P.closedSquare 0) (Q.closedSquare 0):=
    fun P hP Q hQ hne=>(hAnn P hP Q hQ hne).mono_left (closed_mono P (by omega))
  have hHalf:∀P∈S,∀Q∈S,P≠Q→Disjoint (P.expanded k) (Q.closedSquare 0):=
    fun P hP Q hQ hne=>(hAnn P (hSO hP) Q (hSO hQ) hne).mono_left (expanded_subset_closed P k)
  have hSAnchor:=initial_positivePieces_nonempty O K hK hSide hAnchor
  have hSNe:S.Nonempty:=by obtain ⟨T,hT,_⟩:=hSAnchor;exact ⟨T,hT⟩
  obtain ⟨hr,hInitMass⟩:=H₁ R ((le_max_left _ _).trans hR) hRk S K
    hSComp hSC hHalf hSAnchor
  have hAnn':∀P∈S,∀Q∈S,P≠Q→Disjoint (P.expanded k) Q.cell:=
    fun P hP Q hQ hne=>(hHalf P hP Q hQ hne).mono_right (expanded_subset_closed Q 0)
  have hSF:∀P∈S,(P.level:ℕ)=N:=fun P hP=>hFine P (hSO hP)
  have hInit:∀P∈S,(1/16:ℝ)*(μ (K P)).toReal≤
      ((actualInitialState (A:=allAncestors S) r hAnn' hr).actualStateLaw P.cell).toReal:=by
    intro P hP
    have hOld:=initial_positive_piece_mass_order O K hK hSide hClosed hAnchor hP
    have hLSc:IsCompact LS:=S.finite_toSet.isCompact_biUnion (fun P hP=>(hSComp P hP).1)
    have hLSI:HasGridInnerBall N LS:=by
      obtain ⟨T,hTS,a,s,hs,hA⟩:=hSAnchor
      exact ⟨a,s,hs,hA.trans (image_mono (fun x hx=>Set.mem_iUnion.mpr
        ⟨T,Set.mem_iUnion.mpr ⟨hTS,hx⟩⟩))⟩
    letI:IsProbabilityMeasure μS:=gridInfinityLaw_probability hLSc hLSI
    have hh:μ (K P)≤μS (K P):=hOld
    have hM:=ENNReal.toReal_mono (measure_ne_top μS _) hh
    have hDisk:=hInitMass P hP
    let C:=actualInitialState (A:=allAncestors S) r hAnn' hr
    have hCell:C.actualStateLaw P.cell=C.actualStateLaw (P.actualDisk (r P)):=
      C.actualStateLaw_disk_mass hP
    rw [hCell]
    exact (mul_le_mul_of_nonneg_left hM (by norm_num)).trans hDisk
  obtain ⟨D,_,hDNe,hStop,hHeavy,hOrig,hRad,hGrow⟩:=H₂ R ((le_max_right _ _).trans hR) hRk
    S hSF hSNe r (fun P=>(μ (K P)).toReal) hAnn' hr hM hInit
  refine ⟨D,hDNe,hStop,?_,hHeavy,hOrig,hRad,hGrow,?_⟩
  · intro P hPO hPNot
    have hZ:P∈initialZeroCells O K:=Finset.mem_filter.mpr ⟨hPO,fun h=>hPNot
      (Finset.mem_filter.mpr ⟨hPO,h⟩)⟩
    exact initial_zero_piece_mass O K hK hSide hAnchor hZ
  · intro p hp s hs hsp P hP
    have hPS:P∈S:=(Finset.mem_filter.mp hP).2.1
    rw [hRad P hP]
    exact original_piece_content_cost K P (hSComp P hPS).1 (hSN P hPS)
      (hSComp P hPS).2.2 (hSide P (hSO hPS)) hε.le hp s hs hsp

end JWStoppingState
#print axioms JWStoppingState.actual_JW_class_stopped
end Caloric.Actual
