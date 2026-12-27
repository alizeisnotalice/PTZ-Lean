import Caloric.ActualJWStateTermination
import Caloric.ActualJWInitialMassLedger
/-! Actual initial finite compact-to-disk conversion, including
arbitrary compact pieces in CLOSED original ownership squares.
The genuinely padded class provides one interior piece; every
mixed intermediate configuration continues to contain an actual
interior ball. Each old compact's mass incurs the Main Lemma
factor exactly once. No half-open-boundary mass assumption.
Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWGridSquare
variable {N:ℕ}

def initialRadius (ε:ℝ)(K:JWGridSquare N→Set (Fin 2→ℝ))(P:JWGridSquare N):ℝ:=
  jwReplacementRadius (P.unitSide:ℝ) (jwLogCapacity (P.normalizedPoint '' K P)) (1+ε)

theorem initialRadius_valid {ε:ℝ}(hε:0≤ε)
    (K:JWGridSquare N→Set (Fin 2→ℝ))(P:JWGridSquare N)
    (hK:K P⊆P.closedSquare 0)(hC:0<jwLogCapacity (P.normalizedPoint '' K P)):
    0 < initialRadius ε K P∧initialRadius ε K P<(P.unitSide:ℝ)/2:=by
  have hs:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
  exact ⟨jwReplacementRadius_pos hs hC,
    (jwReplacementRadius_small hs hC.le (jwLogCapacity_le_one' _) (by linarith)).trans_lt
      (by linarith)⟩

theorem initialMixedObstacle_hasInner
    (O J:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ))(r:JWGridSquare N→ℝ)
    {P:JWGridSquare N}(hP:P∈O)(hAnchor:HasGridInnerBall N (K P))
    (hr:0<r P):HasGridInnerBall N (initialMixedObstacle O J K r):=by
  have hSub:initialCellPiece J K r P⊆initialMixedObstacle O J K r:=by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hx⟩⟩
  by_cases h:P∈J
  · exact actualDisk_gridInner P hr (by simpa [initialCellPiece,h] using hSub)
  · obtain ⟨a,s,hs,hS⟩:=hAnchor
    exact ⟨a,s,hs,hS.trans (image_mono (by simpa [initialCellPiece,h] using hSub))⟩

theorem actualInitial_conversion
    {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→
      ∀(O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ)),
      (∀P∈O,IsCompact (K P)∧(K P).Nonempty∧K P⊆P.closedSquare 0)→
      (∀P∈O,0<jwLogCapacity (P.normalizedPoint '' K P))→
      (∀P∈O,∀Q∈O,P≠Q→Disjoint (P.expanded k) (Q.closedSquare 0))→
      (∃P∈O,HasGridInnerBall N (K P))→
      let r:=initialRadius ε K
      let μ:=gridInfinityLaw N (⋃P∈O,K P)
      let ν:=gridInfinityLaw N (obstacle O r)
      (∀P∈O,0<r P∧r P<(P.unitSide:ℝ)/2)∧
      (∀P∈O,(1/16:ℝ)*(μ (K P)).toReal≤(ν (P.actualDisk (r P))).toReal):=by
  obtain ⟨R₀,hR₀,H⟩:=gridInfinity_main_replacement hε hε1
  refine ⟨R₀,hR₀,?_⟩
  intro R hRR N k hRk O K hComp hCap hAnn hInner
  let r:=initialRadius ε K
  have hr:∀P∈O,0<r P∧r P<(P.unitSide:ℝ)/2:=fun P hP=>
    initialRadius_valid hε.le K P (hComp P hP).2.2 (hCap P hP)
  obtain ⟨T,hTO,hT⟩:=hInner
  let μ(J:Finset (JWGridSquare N)):=gridInfinityLaw N (initialMixedObstacle O J K r)
  let w(J:Finset (JWGridSquare N))(P:JWGridSquare N):ℝ:=
    (μ J (initialCellPiece J K r P)).toReal
  have hStep:∀J⊆O,∀Q∈O,Q∉J→
      (1/16:ℝ)*w J Q≤w (insert Q J) Q∧
      ∀P∈O,P≠Q→w J P≤w (insert Q J) P:=by
    intro J hJ Q hQ hQNot
    let G:=initialMixedObstacle (O.erase Q) J K r
    let B:=Q.actualDisk (r Q)
    obtain ⟨hOld,hNew⟩:=initialMixedObstacle_insert O J K r hQ hQNot
    have hCompG:IsCompact G:=initialMixedObstacle_compact _ _ _ _
      (fun P hP=>(hComp P (Finset.mem_erase.mp hP).2).1)
    have hGQ:G⊆(Q.expanded k)ᶜ:=by
      intro x hxG hxQ
      obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxG
      obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
      obtain ⟨hne,hPO⟩:=Finset.mem_erase.mp hPa
      have hxC:=initialCellPiece_subset_closed J K r (hComp P hPO).2.2 (hr P hPO).2 hxP
      exact Set.disjoint_left.mp (hAnn Q hQ P hPO hne.symm) hxQ hxC
    have hOldInner:HasGridInnerBall N (K Q∪G):=by
      rw [←hOld]
      exact initialMixedObstacle_hasInner O J K r hTO hT (hr T hTO).1
    have hNewInner:HasGridInnerBall N (B∪G):=by
      rw [←hNew]
      exact initialMixedObstacle_hasInner O (insert Q J) K r hTO hT (hr T hTO).1
    obtain ⟨hMono,hSel⟩:=H R hRR hRk Q (hComp Q hQ).1 (hComp Q hQ).2.1
      hCompG (hComp Q hQ).2.2 hGQ (hCap Q hQ) hOldInner hNewInner
    change (gridInfinityLaw N (K Q∪G)).restrict G≤
      (gridInfinityLaw N (B∪G)).restrict G at hMono
    change (1/16:ℝ)*(gridInfinityLaw N (K Q∪G) (K Q)).toReal≤
      (gridInfinityLaw N (B∪G) B).toReal at hSel
    have hMμ:μ J=gridInfinityLaw N (K Q∪G):=by unfold μ;rw [hOld]
    have hNμ:μ (insert Q J)=gridInfinityLaw N (B∪G):=by unfold μ;rw [hNew]
    rw [←hMμ,←hNμ] at hMono hSel
    letI:IsProbabilityMeasure (μ J):=gridInfinityLaw_probability
      (initialMixedObstacle_compact O J K r (fun P hP=>(hComp P hP).1))
      (initialMixedObstacle_hasInner O J K r hTO hT (hr T hTO).1)
    letI:IsProbabilityMeasure (μ (insert Q J)):=gridInfinityLaw_probability
      (initialMixedObstacle_compact O (insert Q J) K r (fun P hP=>(hComp P hP).1))
      (initialMixedObstacle_hasInner O (insert Q J) K r hTO hT (hr T hTO).1)
    constructor
    · simpa [w,initialCellPiece,hQNot,B] using hSel
    · intro P hP hne
      let E:=initialCellPiece J K r P
      have hE:IsCompact E:=initialCellPiece_compact (hComp P hP).1
      have hEG:E⊆G:=by
        intro x hx
        exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hne,hP⟩,hx⟩⟩
      have h:=JWStoppingState.le_restrict_real (μ J) (μ (insert Q J)) hE.measurableSet
        hEG (hMono.trans Measure.restrict_le_self)
      simpa [w,E,initialCellPiece,hne] using h
  refine ⟨hr,?_⟩
  intro P hP
  have h:=initial_mass_ledger O w (by norm_num:0≤(1/16:ℝ)) (by norm_num)
    (fun _ _=>ENNReal.toReal_nonneg) hStep P hP
  simpa [w,μ,initialCellPiece,hP,initialMixedObstacle_empty,initialMixedObstacle_full] using h

end JWGridSquare
#print axioms JWGridSquare.actualInitial_conversion
end Caloric.Actual
