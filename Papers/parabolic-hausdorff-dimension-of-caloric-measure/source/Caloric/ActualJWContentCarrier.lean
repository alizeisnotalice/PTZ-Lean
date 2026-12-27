import Caloric.ActualJWCarrierLimit
import Caloric.JWTreeContent

/-! Exact final content-to-Hausdorff-carrier reduction, working on
literal countable cover content from the verified capacity proof.
Small content alone forces small covering diameters for s>0.
No assertion of the local Jones--Wolff construction is made. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Filter MeasureTheory Metric Set Caloric.JWFrostman
set_option maxHeartbeats 1200000

section General
variable {X:Type*}[MetricSpace X]

theorem jw_content_choose_cover (s:ℝ)(hs:0<s)(E:Set X){a:ℝ≥0∞}
    (h:jwHausdorffContent s E<a):
    ∃U:ℕ→Set X,E⊆⋃i,U i∧(∑'i,(ediam (U i))^s)<a:=by
  unfold jwHausdorffContent at h
  rcases iInf_lt_iff.mp h with ⟨U,hU⟩
  rcases iInf_lt_iff.mp hU with ⟨hCov,hCost⟩
  refine ⟨U,hCov,?_⟩
  have he(i:ℕ):(⨆ _ : (U i).Nonempty,ediam (U i)^s)=ediam (U i)^s:=by
    by_cases hi:(U i).Nonempty
    · exact le_antisymm (iSup_le (fun _=>le_rfl)) (le_iSup (fun _=>ediam (U i)^s) hi)
    · have h0:U i=∅:=Set.not_nonempty_iff_eq_empty.mp hi
      simp [h0,hs]
  simpa only [he] using hCost

theorem jw_content_small_cover (s:ℝ)(hs:0<s)(E:Set X)
    {a r:ℝ≥0∞}(h:jwHausdorffContent s E<a)(ha:a≤r^s):
    ∃U:ℕ→Set X,E⊆⋃i,U i∧(∀i,ediam (U i)≤r)∧(∑'i,(ediam (U i))^s)<a:=by
  obtain ⟨U,hU,hCost⟩:=jw_content_choose_cover s hs E h
  refine ⟨U,hU,?_,hCost⟩
  intro i
  by_contra! hh
  have hP:r^s≤(ediam (U i))^s:=ENNReal.rpow_le_rpow hh.le hs.le
  have hi:(ediam (U i))^s≤∑'j,(ediam (U j))^s:=le_tsum (fun j:ℕ=>ediam (U j)^s) i
  exact hCost.not_ge (ha.trans (hP.trans hi))

variable [MeasurableSpace X][BorelSpace X]

/-- By exact dyadic choice, summable bad mass and vanishing content
give a full actual Borel carrier via the verified countable-liminf
covering theorem. This is not the local JW estimate. -/
theorem actual_JW_carrier_of_small_content (μ:Measure X)(s:ℝ≥0)(hs:0<s)
    (hLocal:∀a:ℝ≥0∞,0<a→∃A:Set X,MeasurableSet A∧μ Aᶜ<a∧jwHausdorffContent (s:ℝ) A<a):
    ∃ E:Set X,MeasurableSet E∧μ Eᶜ=0∧dimH E≤(s:ℝ≥0∞):=by
  let r(k:ℕ):ℝ≥0∞:=(1/2:ℝ≥0∞)^(k+1)
  let a(k:ℕ):ℝ≥0∞:=min (r k) ((r k)^(s:ℝ))
  have hrp(k:ℕ):0<r k:=ENNReal.pow_pos (by norm_num) _
  have hrf(k:ℕ):r k≠∞:=ENNReal.pow_ne_top (by norm_num)
  have hra(k:ℕ):r k≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  have hp(k:ℕ):0<a k:=by
    unfold a
    exact lt_min (hrp k) (ENNReal.rpow_pos_of_nonneg (hrp k) s.2)
  choose A hA hLoss hCont using fun k=>hLocal (a k) (hp k)
  have hSum:(∑'k,μ (A k)ᶜ)≠∞:=by
    have hR:(∑'k,r k)≠∞:=by
      unfold r
      rw [ENNReal.tsum_geometric_add_one]
      norm_num
    exact ne_top_of_le_ne_top hR (ENNReal.tsum_le_tsum fun k=>(hLoss k).le.trans (min_le_left _ _))
  have hsR:0<(s:ℝ):=hs
  choose U hCov hDiam hCost using fun k=>jw_content_small_cover (s:ℝ) hsR (A k)
    (hCont k) (min_le_right _ _)
  have hr:Tendsto r atTop (𝓝 0):=by
    unfold r
    simpa only [pow_succ,zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:(1/2:ℝ≥0∞)<1))
        (Or.inr (by norm_num:(1/2:ℝ≥0∞)≠∞))
  exact actual_JW_carrier_from_covers μ s A hA hSum r hr U hCov hDiam
    (M:=1) (by norm_num) (fun k=>(hCost k).le.trans ((min_le_left _ _).trans (hra k)))

/-- Approaching exponent one through exact rational 1+1/(k+1). -/
theorem actual_JW_dim_one_of_small_content (μ:Measure X)
    (hLocal:∀s:ℝ≥0,1<s→∀a:ℝ≥0∞,0<a→
      ∃A:Set X,MeasurableSet A∧μ Aᶜ<a∧jwHausdorffContent (s:ℝ) A<a):
    ∃ E:Set X,MeasurableSet E∧μ Eᶜ=0∧dimH E≤1:=by
  let dseq (k:ℕ):ℝ≥0:=1+1/((k:ℝ≥0)+1)
  have hs(k:ℕ):1<dseq k:=by unfold dseq;exact lt_add_of_pos_right _ (by positivity)
  choose A hA hFull hDim using fun k=>actual_JW_carrier_of_small_content μ (dseq k)
    (by linarith [hs k]) (hLocal _ (hs k))
  apply actual_JW_dim_one_from_cover_limits μ A hA hFull
  intro k
  have hEq:(↑(dseq k):ℝ≥0∞)=ENNReal.ofReal (1+1/((k:ℝ)+1)):=by
    unfold dseq
    rw [←ENNReal.ofReal_coe_nnreal]
    congr 1
  rw [←hEq]
  exact hDim k

end General
end Caloric.Actual
