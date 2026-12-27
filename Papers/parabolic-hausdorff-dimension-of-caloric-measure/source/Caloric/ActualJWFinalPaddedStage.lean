import Caloric.ActualJWStoppedEntropyInterface
import Caloric.ActualJWNormalizedFinalReceiver
import Caloric.ActualJWClassStopped

/-! Final actual padded-grid stage integration. All local replacement,
zero-capacity deletion, stopping, growth and content are furnished by
the verified actual class algorithm. Only the actual stopped contour
entropy estimate is still supplied as an explicit premise.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Caloric.JWFrostman
open JWGridSquare
set_option maxHeartbeats 1800000

theorem jwPaddedGridPiece_small {N:ℕ}{K:Set ℂ}(hK:IsCompact K)
    (hKsmall:K⊆closedBall (0:ℂ) (1/4))(hMesh:jwMesh N≤1)(P:JWGridSquare N):
    jwGridCentered N '' jwPaddedGridPiece N K P⊆closedBall (0:ℂ) (1/4):=by
  unfold jwPaddedGridPiece paddedColorPiece
  split
  · change jwGridUnchart (jwMesh N) '' (jwGridChart (jwMesh N) '' closedBall 0 (jwMesh N/4))⊆_
    rw [jwGridChartImage_back (jwMesh_pos N).ne']
    exact closedBall_subset_closedBall (by linarith)
  · apply (image_mono (inter_subset_left: (jwPaddedGridBoundary N K∩P.closedSquare 0)⊆
      jwPaddedGridBoundary N K)).trans
    change jwGridUnchart (jwMesh N) '' (jwGridChart (jwMesh N) '' jwBoundaryImage K)⊆_
    rw [jwGridChartImage_back (jwMesh_pos N).ne']
    exact (jwInfinityChart_boundary_image_subset (jwInfinityChart_open_compact hK)).trans hKsmall

theorem jwPaddedGridPiece_anchor_inner (N:ℕ)(K:Set ℂ):
    HasGridInnerBall N (jwPaddedGridPiece N K (anchor N)):=by
  refine ⟨jwGridShift N,jwMesh N/4,div_pos (jwMesh_pos N) (by norm_num),
    jwGridCenteredImage_closedBall N ?_⟩
  unfold jwPaddedGridPiece paddedColorPiece
  rw [if_pos rfl]
  change ball 0 (jwMesh N/4)⊆jwGridUnchart (jwMesh N) '' (jwGridChart (jwMesh N) ''
    closedBall 0 (jwMesh N/4))
  rw [jwGridChartImage_back (jwMesh_pos N).ne']
  exact ball_subset_closedBall

theorem jw_normalized_actual_local_after_entropy
    (hEntropy:JWActualStoppedEntropyAll)
    {K:Set ℂ}(hK:IsCompact K)(hKsmall:K⊆closedBall 0 (1/4)){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K):
    ∃E:Set ℂ,MeasurableSet E∧jwInfinityChartLaw K Eᶜ=0∧dimH E≤1:=by
  apply jw_actual_dim_one_grid_receiver hK hr hInner
  intro s hs
  have hsR:1<(s:ℝ):=by exact_mod_cast hs
  obtain ⟨e,he,he1,hExp,hsE⟩:=jw_stage_exponents hsR
  obtain ⟨CE,hCE,Nₑ,kₑ,Mₑ,hEnt⟩:=hEntropy e he he1
  obtain ⟨R,hR,hAlg⟩:=JWStoppingState.actual_JW_class_stopped
    (ε:=2*e) (by positivity) (by linarith)
  obtain ⟨k,hk⟩:=exists_nat_ge (max R (kₑ:ℝ))
  have hkR:R≤(k:ℝ):=(le_max_left _ _).trans hk
  have hkE:kₑ≤k:=by exact_mod_cast ((le_max_right R (kₑ:ℝ)).trans hk)
  let B:=k+2
  have hB:0<B:=by unfold B;omega
  let M₀:=max Mₑ 256
  obtain ⟨N₁,hN₁⟩:=eventually_atTop.mp
    (jwMesh_tendsto.eventually_le_const (by norm_num:0<(1/32:ℝ)))
  let N₀:=max Nₑ N₁
  let C₀:=jwOriginalContentConstant (s:ℝ) (1+e)
  let Bh:ℝ:=2*(4*(k:ℝ)+1)
  let C:ℝ:=16*CE+16*Bh^(s:ℝ)+C₀+1
  have hC₀:0≤C₀:=by unfold C₀ jwOriginalContentConstant;positivity
  have hBh:0≤Bh:=by unfold Bh;positivity
  have hC:0≤C:=by unfold C;positivity
  have hC₁:16*CE≤C:=by dsimp [C];nlinarith [Real.rpow_nonneg hBh (s:ℝ)]
  have hC₂:16*Bh^(s:ℝ)≤C:=by dsimp [C];nlinarith
  have hC₃:C₀+1≤C:=by dsimp [C];nlinarith [Real.rpow_nonneg hBh (s:ℝ)]
  refine ⟨e,C,1,he,hC,by norm_num,B,k,M₀,N₀,hB,by unfold B;omega,?_⟩
  intro M N hM₀ hN₀ hMn hNn hM2 hLog hSmall
  have hMbig:256≤(M:ℝ):=by exact_mod_cast ((le_max_right Mₑ 256).trans hM₀)
  have hMp:0<(M:ℝ):=by linarith
  have hME:Mₑ≤M:=(le_max_left _ _).trans hM₀
  have hNE:Nₑ≤N:=(le_max_left _ _).trans hN₀
  have hMesh:jwMesh N≤1/32:=hN₁ N ((le_max_right Nₑ N₁).trans hN₀)
  intro T hT c
  let O:=jwPaddedGridCells hB T K c
  let J:=jwPaddedGridPiece N K
  let F:=jwPaddedGridOriginal hB T K c
  let μ:=gridInfinityLaw N F
  have hFine:∀P∈O,P.level.val=N:=jwPaddedGridCells_fine hB T hT K c
  have hJ:∀P∈O,IsCompact (J P)∧J P⊆P.closedSquare 0:=
    fun P hP=>⟨jwPaddedGridPiece_compact hK hr hInner P,jwPaddedGridPiece_closed K P⟩
  have hSide:∀P∈O,2*P.side≤1:=by
    intro P hP
    unfold side
    rw [side_of_level_max P (hFine P hP),Int.cast_one,one_mul,←jwMesh_physicalMesh]
    linarith
  have hAnn:=jwPaddedGridCells_closed_annuli hB (show k+2≤B from le_rfl) T hT hK hr hInner hSmall c
  have hAnchor:∃P∈O,HasGridInnerBall N (J P):=
    ⟨anchor N,Finset.mem_insert_self _ _,jwPaddedGridPiece_anchor_inner N K⟩
  obtain ⟨D,hD,hStop,hZero,hHeavy,hOld,hRad,hGrowth,hContent⟩:=
    hAlg R le_rfl hkR O hFine J hJ hSide hAnn hAnchor (M:ℝ) (by linarith)
  let S:=initialPositiveCells O J
  have hSO:S⊆O:=Finset.filter_subset _ _
  have hSF:∀P∈S,P.level.val=N:=fun P hP=>hFine P (hSO hP)
  have hSN:∀P∈S,(J P).Nonempty:=by
    intro P hP
    by_contra H
    have hz:J P=∅:=Set.not_nonempty_iff_eq_empty.mp H
    have hp:0<jwLogCapacity (P.normalizedPoint '' J P):=(Finset.mem_filter.mp hP).2
    rw [hz,image_empty,jwLogCapacity_empty] at hp
    exact (lt_irrefl _) hp
  have hSize:∀P∈D.active,P.side≤1/16:=by
    intro P hP
    apply (jw_stopped_side_le_from_sum D hMp hSF hHeavy P hP).trans
    apply max_le (by linarith)
    apply (div_le_iff₀ hMp).2
    linarith
  have hEnv:=jw_stopped_obstacle_enclosed D J hSF hSN
    (fun P hP=>(hJ P (hSO hP)).2)
    (fun P hP=>jwPaddedGridPiece_small hK hKsmall (by linarith) P)
    hMesh hSize
  have hBad:=hEnt hNE hkE D hD hEnv (M:ℝ) (by exact_mod_cast hME) (by linarith) hM2 hGrowth
  let L:=Real.log (1/jwMesh N)
  let rate:=Real.log L/L/e
  let η:ℝ:=(jwMesh N)^(e/2)
  have hRate:0≤rate:=div_nonneg (div_nonneg (Real.log_nonneg hLog.le) (by linarith)) he.le
  have hη:0<η:=Real.rpow_pos_of_pos (jwMesh_pos N) _
  have hFcompact:IsCompact F:=O.finite_toSet.isCompact_biUnion (fun P hP=>(hJ P hP).1)
  letI:=gridInfinityLaw_probability hFcompact (jwPaddedGridOriginal_has_inner hB T K c)
  have hFull:μ (⋃P∈O,J P)ᶜ=0:=gridInfinityLaw_supported hFcompact
  obtain ⟨G,hG,hMass,hCst⟩:=jw_stopped_budget_physical D hD J μ hSO hJ hFull
    hZero hSF hMp he hsE hC₀ (mul_nonneg hCE hRate) hη hNn hHeavy hOld
    (hContent (1+e) (by linarith) s (by linarith) hExp) (by simpa [rate,L,mul_div_assoc] using hBad)
  refine ⟨G,hG,?_,?_⟩
  · exact hMass.trans (ENNReal.ofReal_le_ofReal (by
      change 16*(CE*rate)≤C*(Real.log L/L)/e
      calc
        _=(16*CE)*rate:=by ring
        _≤C*rate:=mul_le_mul_of_nonneg_right hC₁ hRate
        _=_:=by unfold rate;ring))
  · exact hCst.trans (ENNReal.ofReal_le_ofReal (by
      change Bh^(s:ℝ)/((1/16:ℝ)*(M:ℝ))+C₀*η+η≤C*1/(M:ℝ)+C*η
      calc
        _=(16*Bh^(s:ℝ))/(M:ℝ)+(C₀+1)*η:=by ring
        _≤C/(M:ℝ)+C*η:=add_le_add (div_le_div_of_nonneg_right hC₂ hMp.le)
          (mul_le_mul_of_nonneg_right hC₃ hη.le)
        _=_:=by ring))

theorem jw_actual_normalized_dimension_after_entropy
    (hEntropy:JWActualStoppedEntropyAll):JWNormalizedInfinityDimension:=by
  intro K hK hSmall hInner
  obtain ⟨r,hr,hR⟩:=hInner
  exact jw_normalized_actual_local_after_entropy hEntropy hK hSmall hr hR

theorem actual_elliptic_gap_after_stopped_entropy
    (hEntropy:JWActualStoppedEntropyAll):
    (bgAnalyticBourgainGap 1<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 1∧harmonicGap 1=1)∧
    (bgAnalyticBourgainGap 2<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 2∧harmonicGap 2=1):=
  actual_elliptic_gap_corollary_from_normalized (jw_actual_normalized_dimension_after_entropy hEntropy)

end Caloric.Actual
