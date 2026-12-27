import Caloric.ActualJWPaddedGridData
import Caloric.ActualJWStageRobustScalars

/-! Literal finite-color local-to-global assembly using the *actual*
normalized-grid infinity law and physical Hausdorff content. The
only remaining input is the finite local algorithm estimate, to be
discharged by the independently checked stopping and entropy
theorems. In particular no dimension conclusion is an input.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Caloric.JWFrostman
open JWGridSquare
set_option maxHeartbeats 1600000

/-- The retained sets are actual grid sets, with genuine physical
content, and their complement uses the original, unmodified padded
class infinity law. -/
def jwGridClassLocalBudget (K:Set ℂ)(e s C H:ℝ)(B k M N:ℕ)(hB:0<B):Prop:=
  ∀S:Finset (JWGridSquare N),(∀P∈S,P.level.val=N)→
  ∀c:Fin 2→Fin B,
    ∃E:Set (Fin 2→ℝ),MeasurableSet E∧
      gridInfinityLaw N (jwPaddedGridOriginal hB S K c) Eᶜ≤
        ENNReal.ofReal (C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)∧
      jwHausdorffContent s (physicalPoint N '' E)≤
        ENNReal.ofReal (C*H/(M:ℝ)+C*(jwMesh N)^(e/2))

theorem jw_grid_class_pool_budget {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball (0:ℂ) r⊆K){e s C H:ℝ}(he:0<e)(hs:0<s)(hC:0≤C)(hH:0≤H)
    {B k M N:ℕ}(hB:0<B)(hk:k+2≤B)(hM:0<M)
    (hLog:1<Real.log (1/jwMesh N))
    (hSmall:2*((k:ℝ)+3)*jwMesh N≤r)
    (hStep:jwGridClassLocalBudget K e s C H B k M N hB):
    ∃G:Set ℂ,MeasurableSet G∧
      jwInfinityChartLaw K Gᶜ≤ENNReal.ofReal
        (((B:ℝ)^2*(C+1))*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e)∧
      jwHausdorffContent s G≤ENNReal.ofReal
        (((B:ℝ)^2*(C+1))*H/(M:ℝ)+((B:ℝ)^2*(C+1))*(jwMesh N)^(e/2)):=by
  let ρ:=jwMesh N
  let L:=Real.log (Real.log (1/ρ))/Real.log (1/ρ)
  let η:=ρ^(e/2)
  have hL:0≤L:=div_nonneg (Real.log_nonneg hLog.le) (by linarith)
  have hMc:0<(M:ℝ):=by exact_mod_cast hM
  have hη:0<η:=Real.rpow_pos_of_pos (jwMesh_pos N) _
  have hD:0≤C*H/(M:ℝ)+C*η:=add_nonneg
    (div_nonneg (mul_nonneg hC hH) hMc.le) (mul_nonneg hC hη.le)
  have hL':0≤C*L/e:=div_nonneg (mul_nonneg hC hL) he.le
  have hSmall':2*((k:ℝ)+2)*ρ≤r:=by
    apply le_trans _ hSmall
    nlinarith [jwMesh_pos N]
  have Hstep:∀S:Finset (JWGridSquare N),(∀Q∈S,Q.level.val=N)→
    ∀c:Fin 2→Fin B,
      IsCompact (jwPaddedPhysicalClass ρ hB S K c)→
      jwPaddedPhysicalClass ρ hB S K c⊆K→
      closedBall 0 (ρ/4)⊆jwPaddedPhysicalClass ρ hB S K c→
      (∀P∈paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
       ∀Q∈paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
       P≠Q→Disjoint (P.expanded k) Q.cell)→
      ∃A:Set ℂ,MeasurableSet A∧
        jwInfinityChartLaw (jwPaddedPhysicalClass ρ hB S K c) Aᶜ≤ENNReal.ofReal (C*L/e)∧
        jwHausdorffContent s A≤ENNReal.ofReal (C*H/(M:ℝ)+C*η):=by
    intro S hS c hF hFK hFi hSep
    obtain ⟨E,hE,hM,hCst⟩:=hStep S hS c
    let F:=jwPaddedGridOriginal hB S K c
    have hFc:IsCompact F:=by
      unfold F jwPaddedGridOriginal
      exact paddedColorCarrier_compact hB S
        ((jw_boundary_image_compact hK hr hInner).image (jwGridChart_continuous ρ))
        ((isCompact_closedBall (0:ℂ) (ρ/4)).image (jwGridChart_continuous ρ)) c
    have hInnerF:ball (0:ℂ) (ρ/4)⊆jwGridCentered N '' F:=
      ball_subset_closedBall.trans (jwPaddedGridOriginal_inner hB S K c)
    obtain ⟨hA,hAeq,hCost⟩:=jw_grid_centered_candidate hFc
      (div_pos (jwMesh_pos N) (by norm_num) : 0<ρ/4) hInnerF hE hs.le
    have hLaw:jwGridCentered N '' F=jwPaddedPhysicalClass ρ hB S K c:=rfl
    refine ⟨jwGridCentered N '' E,hA,?_,?_⟩
    · rw [←hLaw,hAeq]
      exact hM
    · rw [hCost]
      exact hCst
  obtain ⟨G,hG,hMass,hCost⟩:=jw_padded_color_budget hK hr (jwMesh_pos N) hInner hB
    (show k+1≤B by omega) hSmall' hs hL' hD hη Hstep
  refine ⟨G,hG,?_,?_⟩
  · exact hMass.trans (ENNReal.ofReal_le_ofReal (by
      have hh:= (jw_color_budget_constants (B:=B) hC hH hMc (jwMesh_pos N) he hL).2
      change (B:ℝ)^2*(C*L/e)≤((B:ℝ)^2*(C+1))*L/e
      calc
        _=((B:ℝ)^2*(C*L))/e:=by ring
        _≤_:=div_le_div_of_nonneg_right hh he.le))
  · exact hCost.trans (ENNReal.ofReal_le_ofReal
      (jw_color_budget_constants (B:=B) hC hH hMc (jwMesh_pos N) he hL).1)

/-- Once the actual local grid estimate is available at all large
scales and every s>1, this is the exact infinity-law full carrier,
not a merely subsequential finite test. -/
theorem jw_actual_dim_one_grid_receiver {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball (0:ℂ) r⊆K)
    (hLocal:∀s:ℝ≥0,1<s→∃e C H:ℝ,0<e∧0≤C∧0≤H∧
      ∃B k M0 N0:ℕ,∃hB:0<B,k+2≤B∧
        ∀M N:ℕ,M0≤M→N0≤N→0<M→0<N→
          (M:ℝ)^2≤Real.log (1/jwMesh N)→1<Real.log (1/jwMesh N)→
          2*((k:ℝ)+3)*jwMesh N≤r→
          jwGridClassLocalBudget K e (s:ℝ) C H B k M N hB):
    ∃E:Set ℂ,MeasurableSet E∧jwInfinityChartLaw K Eᶜ=0∧dimH E≤1:=by
  apply actual_JW_dim_one_from_eventual_stages (jwInfinityChartLaw K)
  intro s hs
  obtain ⟨e,C,H,he,hC,hH,B,k,M0,N0,hB,hk,hLocal⟩:=hLocal s hs
  have hSmallT:Tendsto (fun N:ℕ=>2*((k:ℝ)+3)*jwMesh N) atTop (𝓝 0):=by
    simpa using jwMesh_tendsto.const_mul (2*((k:ℝ)+3))
  obtain ⟨N1,hN1⟩:=eventually_atTop.mp (hSmallT.eventually_le_const hr)
  refine ⟨e,(B:ℝ)^2*(C+1),H,he,by positivity,hH,M0,max N0 N1,?_⟩
  intro M N hM0 hN0 hM hN hM2 hLog
  have hSmall:=hN1 N ((le_max_right N0 N1).trans hN0)
  have hs':1<(s:ℝ):=by exact_mod_cast hs
  exact jw_grid_class_pool_budget hK hr hInner he (by linarith) hC hH hB hk hM hLog hSmall
    (hLocal M N hM0 ((le_max_left N0 N1).trans hN0) hM hN hM2 hLog hSmall)

end Caloric.Actual
