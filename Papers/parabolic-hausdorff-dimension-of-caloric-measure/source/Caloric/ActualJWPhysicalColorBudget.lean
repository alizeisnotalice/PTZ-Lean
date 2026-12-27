import Caloric.ActualJWPhysicalPaddedFamily
import Caloric.ActualJWEventualStage

/-! Exact physical padded-color pooling of the local realized
mass/content budgets. The number of classes is B², fixed before
choosing the fine scale N. No local disk/flux bound is asserted.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real Caloric.JWFrostman

theorem jw_padded_color_budget {K:Set ℂ}(hK:IsCompact K){r ρ:ℝ}(hr:0<r)(hρ:0<ρ)
    (hInner:ball 0 r⊆K){N B k:ℕ}(hB:0<B)(hk:k+1≤B)
    (hSmall:2*((k:ℝ)+2)*ρ≤r){s L D η:ℝ}(hs:0<s)(hL:0≤L)(hD:0≤D)(hη:0<η)
    (hStep:∀S:Finset (JWGridSquare N),(∀Q∈S,Q.level.val=N)→
      ∀c:Fin 2→Fin B,
      IsCompact (jwPaddedPhysicalClass ρ hB S K c)→
      jwPaddedPhysicalClass ρ hB S K c⊆K→
      closedBall 0 (ρ/4)⊆jwPaddedPhysicalClass ρ hB S K c→
      (∀P∈JWGridSquare.paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
       ∀Q∈JWGridSquare.paddedColorCells hB S (jwGridChart ρ '' jwBoundaryImage K) c,
       P≠Q→Disjoint (P.expanded k) Q.cell)→
      ∃A:Set ℂ,MeasurableSet A∧
        jwInfinityChartLaw (jwPaddedPhysicalClass ρ hB S K c) Aᶜ≤ENNReal.ofReal L∧
        jwHausdorffContent s A≤ENNReal.ofReal D):
    ∃G:Set ℂ,MeasurableSet G∧
      jwInfinityChartLaw K Gᶜ≤ENNReal.ofReal ((B:ℝ)^2*L)∧
      jwHausdorffContent s G≤ENNReal.ofReal ((B:ℝ)^2*(D+η)):=by
  obtain ⟨S,hS,hCover,hF⟩:=jw_padded_physical_classes_exist hK hr hρ hInner hB hk hSmall
  let I:=Fin 2→Fin B
  let F:I→Set ℂ:=jwPaddedPhysicalClass ρ hB S K
  choose A hA hLoss hCost using fun c:I=>
    hStep S hS c (hF c).1 (hF c).2.1 (hF c).2.2.1 (hF c).2.2.2
  have hC(c:I):jwHausdorffContent s (A c)<ENNReal.ofReal (D+η):=
    (hCost c).trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).2 (by linarith))
  obtain ⟨G,hG,hGmass,hGcontent⟩:=actual_JW_pool_infinity_padded_classes
    (jwInfinityChart_open_compact hK) F (fun c=>(hF c).1) (fun c=>(hF c).2.1)
    hCover A hA hs (fun _=>ENNReal.ofReal (D+η)) (fun _=>ENNReal.ofReal L) hC hLoss
  have hCard:Fintype.card I=B^2:=by simp [I,Fintype.card_fun]
  have hSumL:(∑c:I,ENNReal.ofReal L)=ENNReal.ofReal ((B:ℝ)^2*L):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hL),Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul] <;> norm_cast
  have hSumD:(∑c:I,ENNReal.ofReal (D+η))=ENNReal.ofReal ((B:ℝ)^2*(D+η)):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>add_nonneg hD hη.le),Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul] <;> norm_cast
  exact ⟨G,hG,hGmass.trans_eq hSumL,hGcontent.trans_eq hSumD⟩

/-- Absorb fixed B² finite color count and a power-scale covering
slack into the uniform constants required by the exact eventual
global carrier receiver. -/
theorem jw_color_budget_constants {B:ℕ}{C H M ρ e L:ℝ}
    (hC:0≤C)(hH:0≤H)(hM:0<M)(hρ:0<ρ)(he:0<e)(hL:0≤L):
    (B:ℝ)^2*(C*H/M+C*ρ^(e/2)+ρ^(e/2))≤
      ((B:ℝ)^2*(C+1))*H/M+((B:ℝ)^2*(C+1))*ρ^(e/2) ∧
      (B:ℝ)^2*(C*L)≤((B:ℝ)^2*(C+1))*L:=by
  have hP:0≤(B:ℝ)^2:=sq_nonneg _
  constructor
  · have hHeavy:(B:ℝ)^2*(C*H/M)≤((B:ℝ)^2*(C+1))*H/M:=by
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hM.le
      nlinarith only [mul_nonneg hP hH]
    have hSmall:(B:ℝ)^2*(C*ρ^(e/2)+ρ^(e/2))=
        ((B:ℝ)^2*(C+1))*ρ^(e/2):=by ring
    calc
      _=(B:ℝ)^2*(C*H/M)+(B:ℝ)^2*(C*ρ^(e/2)+ρ^(e/2)):=by ring
      _≤_:=add_le_add hHeavy hSmall.le

  · nlinarith only [mul_nonneg hP hL]

end Caloric.Actual
