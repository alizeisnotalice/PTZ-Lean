import Caloric.ActualJWStateRealization
/-! The genuine analytic Main Lemma now discharges the actual local
mass-comparison premise of the finite stopping algorithm. The old
state, state after annulus deletion, and state after disk replacement
are each genuine compact-domain harmonic measures. All surviving
disk masses and the selected square mass are identified using
actual compact support and disjoint ownership cells. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def actualRadiusRule (ε:ℝ)(C:JWStoppingState N k O A)(Q:JWGridSquare N):ℝ:=
  Q.capacityRadius C.actualObstacle (1+ε)

theorem actualRadiusRule_valid {ε M:ℝ}(hε:0≤ε)(hM:2≤M)
    (C:JWStoppingState N k O A)(Q:JWGridSquare N)
    (hQ:C.largestHeavy C.actualStateLaw M Q):
    0<actualRadiusRule ε C Q∧actualRadiusRule ε C Q<(Q.unitSide:ℝ)/2:=by
  have hn:=C.heavyState_nonempty (by linarith) hQ.1
  letI:=C.actualStateLaw_probability hn
  exact C.heavy_capacityRadius_valid C.actualStateLaw C.actualStateLaw_supported
    (C.actualStateLaw_energy hn) hM hQ.1 (by linarith)

theorem le_restrict_real (μ ν:Measure (Fin 2→ℝ))[IsFiniteMeasure μ][IsFiniteMeasure ν]
    {S E:Set (Fin 2→ℝ)}(hE:MeasurableSet E)(hSub:E⊆S)
    (h:(μ.restrict S)≤ν): (μ E).toReal≤(ν E).toReal:=by
  have hh:=Measure.le_iff.mp h E hE
  rw [Measure.restrict_apply hE,inter_eq_left.mpr hSub] at hh
  exact ENNReal.toReal_mono (measure_ne_top ν E) hh

theorem actual_radius_localMassComparison {ε:ℝ}(hε:0<ε)(hε1:ε≤1):
    ∃R₀:ℝ,8≤R₀∧∀R≥R₀,∀{N k:ℕ},R≤k→
      ∀{O A:Finset (JWGridSquare N)}{M:ℝ},2≤M→
      ∀hFine:∀P∈O,(P.level:ℕ)=N,
      localMassComparison (N:=N) (k:=k) (O:=O) (A:=A)
        actualStateLaw (actualRadiusRule ε) M (1/16) hFine:=by
  obtain ⟨R₀,hR₀,H⟩:=gridInfinity_main_replacement hε hε1
  refine ⟨R₀,hR₀,?_⟩
  intro R hRR N k hRk O A M hM hFine C Q hQ hx hr hrSmall
  let D:=C.replace hFine Q hQ.1.1 hx (actualRadiusRule ε C Q) hr hrSmall
  let K:=C.innerObstacle Q
  let G:=C.outerObstacle Q
  let B:=Q.actualDisk (actualRadiusRule ε C Q)
  let μ:=C.actualStateLaw
  let ν:=gridInfinityLaw N (K∪G)
  let ω:=D.actualStateLaw
  have hK:IsCompact K:=obstacle_isCompact _ _
  have hG:IsCompact G:=obstacle_isCompact _ _
  have hInner:C.active.Nonempty:=C.heavyState_nonempty (by linarith) hQ.1
  letI:IsProbabilityMeasure μ:=C.actualStateLaw_probability hInner
  have hKInner:HasGridInnerBall N K:=C.innerObstacle_innerBall hFine hQ.1.1 hx
  have hKNe:K.Nonempty:=by
    obtain ⟨a,s,hs,hS⟩:=hKInner
    obtain ⟨x,hx,_⟩:=hS (mem_ball_self hs)
    exact ⟨x,hx⟩
  have hOldInner:HasGridInnerBall N (K∪G):=by
    obtain ⟨a,s,hs,hS⟩:=hKInner
    exact ⟨a,s,hs,hS.trans (image_mono subset_union_left)⟩
  have hNewInner:HasGridInnerBall N (B∪G):=
    actualDisk_gridInner Q hr subset_union_left
  letI:IsProbabilityMeasure ν:=gridInfinityLaw_probability (hK.union hG) hOldInner
  have hDNe:D.active.Nonempty:=⟨Q,Finset.mem_insert_self _ _⟩
  letI:IsProbabilityMeasure ω:=D.actualStateLaw_probability hDNe
  have hKQ:K⊆Q.closedSquare 0:=(C.innerObstacle_subset_cell Q).trans (expanded_subset_closed Q 0)
  have hGQ:G⊆(Q.expanded k)ᶜ:=by
    intro x hxG hxQ
    exact Set.disjoint_left.mp (C.outerObstacle_disjoint_closed_annulus hFine hQ.1.1 hx)
      (expanded_subset_closed Q k hxQ) hxG
  have hKE:K=C.actualObstacle∩Q.closedSquare 0:=C.innerObstacle_eq_compact_piece hFine hQ.1.1
  have hCap:0<jwLogCapacity (Q.normalizedPoint '' K):=by
    rw [hKE]
    exact C.heavy_normalized_capacity_pos μ C.actualStateLaw_supported
      (C.actualStateLaw_energy hInner) hM hQ.1
  have hBE:B=Q.actualDisk (jwReplacementRadius (Q.unitSide:ℝ)
      (jwLogCapacity (Q.normalizedPoint '' K)) (1+ε)):=by
    unfold B actualRadiusRule capacityRadius normalizedCompact
    rw [hKE]
  have hDObs:D.actualObstacle=B∪G:=C.actual_replacement_obstacle_eq hFine hQ.1.1 hx hr hrSmall
  have hW:ω=gridInfinityLaw N (B∪G):=by unfold ω actualStateLaw;rw [hDObs]
  have hDel:μ.restrict (K∪G)≤ν:=C.actual_deletion_infinity_order hFine hQ.1.1 hx
  obtain ⟨hSurv,hSel⟩:=H R hRR hRk Q hK hKNe hG hKQ hGQ hCap hOldInner
    (by rwa [←hBE])
  rw [←hBE,←hW] at hSurv hSel
  have hOldCell:μ Q.cell=μ K:=supported_measure_cell_eq μ C.actualStateLaw_supported Q.cell_measurable
    (C.innerObstacle_eq_cell_piece hFine hQ.1.1)
  have hNewQ:Q∈D.active:=Finset.mem_insert_self _ _
  have hNewCell:ω Q.cell=ω B:=by
    change D.actualStateLaw Q.cell=D.actualStateLaw B
    have h:=D.actualStateLaw_disk_mass hNewQ
    change D.actualStateLaw Q.cell=D.actualStateLaw
      (Q.actualDisk (Function.update C.radius Q (actualRadiusRule ε C Q) Q)) at h
    simpa [B] using h
  have hOldDel:(μ K).toReal≤(ν K).toReal:=
    le_restrict_real μ ν hK.measurableSet subset_union_left hDel
  constructor
  · change (1/16:ℝ)*(μ Q.cell).toReal≤(ω Q.cell).toReal
    rw [hOldCell,hNewCell]
    exact (mul_le_mul_of_nonneg_left hOldDel (by norm_num)).trans hSel
  · intro P hP
    let J:=P.actualDisk (C.radius P)
    have hPa:P∈C.active:=survivors_subset _ _ _ hP
    have hPD:P∈D.active:=Finset.mem_insert_of_mem hP
    have hne:P≠Q:=fun h=>survivor_not_selected C.active Q k (h ▸ hP)
    have hJG:J⊆G:=by
      intro y hy
      exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hy⟩⟩
    have hJ:IsCompact J:=P.actualDisk_isCompact _
    have hOldP:μ P.cell=μ J:=C.actualStateLaw_disk_mass hPa
    have hNewP:ω P.cell=ω J:=by
      have h:=D.actualStateLaw_disk_mass hPD
      change D.actualStateLaw P.cell=D.actualStateLaw
        (P.actualDisk (Function.update C.radius Q (actualRadiusRule ε C Q) P)) at h
      simpa [Function.update_of_ne hne,J] using h
    have hDelP:(μ J).toReal≤(ν J).toReal:=
      le_restrict_real μ ν hJ.measurableSet (hJG.trans subset_union_right) hDel
    have hMonoP:(ν J).toReal≤(ω J).toReal:=
      le_restrict_real ν ω hJ.measurableSet hJG (hSurv.trans Measure.restrict_le_self)
    change (μ P.cell).toReal≤(ω P.cell).toReal
    rw [hOldP,hNewP]
    exact hDelP.trans hMonoP

end JWStoppingState
#print axioms JWStoppingState.actualRadiusRule_valid
#print axioms JWStoppingState.actual_radius_localMassComparison
end Caloric.Actual
