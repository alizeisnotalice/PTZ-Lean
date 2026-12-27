import Caloric.ActualJWPhysicalGridChart
import Caloric.ActualJWInfinityPaddedPooling

/-! Actual original compact chart boundary lies away from the
reference inner disk. At every sufficiently fine physical mesh,
a finite canonical B² family of compact padded classes covers
the true boundary, lies in the original compact and contains a
genuine interior disk. True finite normalized grid annuli follow.
Source-only. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Complex
set_option maxHeartbeats 1400000

def jwBoundaryImage (K:Set ℂ):Set ℂ:=
  (Inv.inv:ℂ→ℂ) '' frontier (jwInfinityChart K)

theorem jw_chart_subset_closedBall {K:Set ℂ}{r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K):jwInfinityChart K⊆closedBall 0 (1/r):=by
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  have hz0:z≠0:=by
    intro he
    rw [he,norm_zero] at h
    linarith [one_div_pos.mpr hr]
  have hn:z⁻¹∉K:=hz.resolve_left hz0
  apply hn
  apply hInner
  rw [mem_ball,dist_zero_right,norm_inv,inv_lt_iff_one_lt_mul₀ (norm_pos_iff.mpr hz0)]
  have hh:1<‖z‖*r:=(div_lt_iff₀ hr).mp h
  simpa only [mul_comm r] using hh

theorem jw_boundary_image_compact {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K):IsCompact (jwBoundaryImage K):=by
  have hD:=jwInfinityChart_open_compact hK
  have hB:=jwInfinityChart_bounded_of_inner_ball hr hInner
  have hC:IsCompact (frontier (jwInfinityChart K)):=
    (isCompact_iff_isClosed_bounded).2 ⟨isClosed_frontier,hB.closure.subset frontier_subset_closure⟩
  have h0:(0:ℂ)∉frontier (jwInfinityChart K):=by
    intro h
    rw [frontier,hD.interior_eq] at h
    exact h.2 (Or.inl rfl)
  exact jw_inverse_compact hC h0

theorem jw_boundary_image_separated_inner {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K):∀w∈jwBoundaryImage K,r≤‖w‖:=by
  have hD:=jwInfinityChart_open_compact hK
  rintro w ⟨z,hz,rfl⟩
  have hz0:z≠0:=by
    intro he
    subst z
    rw [frontier,hD.interior_eq] at hz
    exact hz.2 (Or.inl rfl)
  have hSub:closure (jwInfinityChart K)⊆closedBall 0 (1/r):=
    closure_minimal (jw_chart_subset_closedBall hr hInner) isClosed_closedBall
  have hN:‖z‖≤1/r:=by
    simpa [mem_closedBall,dist_zero_right] using hSub (frontier_subset_closure hz)
  rw [norm_inv,←one_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hz0)).2
  have H:‖z‖*r≤1:=(le_div_iff₀ hr).mp hN
  simpa [mul_comm] using H

def jwPaddedPhysicalClass (ρ:ℝ){N B:ℕ}(hB:0<B)(S:Finset (JWGridSquare N))
    (K:Set ℂ)(c:Fin 2→Fin B):Set ℂ:=
  jwGridUnchart ρ '' JWGridSquare.paddedColorCarrier hB S
    (jwGridChart ρ '' jwBoundaryImage K)
    (jwGridChart ρ '' closedBall 0 (ρ/4)) c

theorem jw_padded_physical_classes_exist {K:Set ℂ}(hK:IsCompact K){r ρ:ℝ}
    (hr:0<r)(hρ:0<ρ)(hInner:ball 0 r⊆K){N B k:ℕ}(hB:0<B)(hk:k+1≤B)
    (hSmall:2*((k:ℝ)+2)*ρ≤r):
    ∃S:Finset (JWGridSquare N),
      (∀Q∈S,Q.level.val=N)∧
      jwBoundaryImage K⊆⋃c:(Fin 2→Fin B),jwPaddedPhysicalClass ρ hB S K c∧
      ∀c:Fin 2→Fin B,
        IsCompact (jwPaddedPhysicalClass ρ hB S K c)∧
        jwPaddedPhysicalClass ρ hB S K c⊆K∧
        closedBall 0 (ρ/4)⊆jwPaddedPhysicalClass ρ hB S K c∧
        (∀P∈JWGridSquare.paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
         ∀Q∈JWGridSquare.paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
         P≠Q→Disjoint (P.expanded k) Q.cell):=by
  let E:=jwGridChart ρ '' jwBoundaryImage K
  let T:=jwGridChart ρ '' closedBall 0 (ρ/4)
  have hE:IsCompact E:=(jw_boundary_image_compact hK hr hInner).image (jwGridChart_continuous ρ)
  have hT:IsCompact T:=(isCompact_closedBall (0:ℂ) (ρ/4)).image (jwGridChart_continuous ρ)
  obtain ⟨S,hS,hCov⟩:=JWGridSquare.finite_fine_cover hE.isBounded N
  have hFar:∀x∈E,∃i:Fin 2,(k:ℝ)+2≤|x i-(1/2:ℝ)|:=by
    rintro x ⟨z,hz,rfl⟩
    exact jwGridChart_far hρ z (jw_boundary_image_separated_inner hK hr hInner z hz) k hSmall
  have hCover:=JWGridSquare.paddedColorCarrier_covers hB S hS (T:=T) hCov hFar
  have hPad:closedBall (0:ℂ) (ρ/4)⊆K:=by
    apply Subset.trans _ hInner
    apply closedBall_subset_ball
    have hk0:0≤(k:ℝ):=Nat.cast_nonneg _
    nlinarith [mul_nonneg hk0 hρ.le]
  have hBnd: jwBoundaryImage K⊆K:=jwInfinityChart_boundary_image_subset (jwInfinityChart_open_compact hK)
  refine ⟨S,hS,?_,?_⟩
  · intro w hw
    obtain ⟨c,hc⟩:=mem_iUnion.mp (hCover (mem_image_of_mem (jwGridChart ρ) hw))
    exact mem_iUnion.mpr ⟨c,⟨jwGridChart ρ w,hc,jwGridUnchart_chart hρ.ne' w⟩⟩
  · intro c
    refine ⟨?_,?_,?_,?_⟩
    · exact (JWGridSquare.paddedColorCarrier_compact hB S hE hT c).image (jwGridUnchart_continuous ρ)
    · apply (image_mono (JWGridSquare.paddedColorCarrier_subset hB S
        (image_mono hBnd) (image_mono hPad) c)).trans
      rw [jwGridChartImage_back hρ.ne']
    · intro w hw
      have hTmem:jwGridChart ρ w∈T:=mem_image_of_mem _ hw
      have hF:=JWGridSquare.paddedColorCarrier_contains_anchor hB S E T c hTmem
      exact ⟨jwGridChart ρ w,hF,jwGridUnchart_chart hρ.ne' w⟩
    · exact JWGridSquare.paddedColorCells_annuli hB hk S hS E hFar c

end Caloric.Actual
