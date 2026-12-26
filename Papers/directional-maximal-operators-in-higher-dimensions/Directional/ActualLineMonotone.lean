import Directional.ActualOrthantReceiver
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}

lemma actual_lineMax_input_mono (S:Set (EVec d)){f g:EVec d→ℝ≥0∞}(hfg:∀ x,f x≤g x)(x:EVec d):
    lineMax S f x≤lineMax S g x:=by
  unfold lineMax
  apply iSup_mono
  intro u
  apply iSup_mono
  intro t
  exact mul_le_mul_left' (lintegral_mono (fun s=>hfg _)) _

theorem actual_lineMax_iSup_monotone (S:Set (EVec d))(F:ℕ→EVec d→ℝ≥0∞)
    (hF:∀ n,Measurable (F n))(hmono:Monotone F)(x:EVec d):
    lineMax S (fun y=>⨆ n,F n y) x=⨆ n,lineMax S (F n) x:=by
  apply le_antisymm
  · unfold lineMax
    apply iSup_le
    intro u
    apply iSup_le
    intro t
    have hMeas:∀ n,Measurable (fun s:ℝ=>F n (x+s•u.val)):=fun n=>(hF n).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
    have hMo:Monotone (fun (n:ℕ) (s:ℝ)=>F n (x+s•u.val)):=fun n m hnm s=>hmono hnm _
    unfold lineAverage
    rw [lintegral_iSup hMeas hMo,ENNReal.mul_iSup]
    exact iSup_le (fun n=>(lineAverage_le S _ x u.property t.property).trans
      (le_iSup (fun n=>lineMax S (F n) x) n))
  · exact iSup_le (fun n=>actual_lineMax_input_mono S (fun y=>le_iSup (fun n=>F n y) n) x)

def lineTailInf (F:ℕ→EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):ℝ≥0∞:=⨅ k:{k:ℕ//n≤k},F k.val x
lemma lineTailInf_mono (F:ℕ→EVec d→ℝ≥0∞):Monotone (lineTailInf F):=by
  intro n m hnm x
  apply le_iInf
  intro k
  exact iInf_le (fun k:{k:ℕ//n≤k}=>F k.val x) ⟨k.val,hnm.trans k.property⟩
lemma lineTailInf_le (F:ℕ→EVec d→ℝ≥0∞)(n:ℕ)(x:EVec d):
    lineTailInf F n x≤F n x:=iInf_le (fun k:{k:ℕ//n≤k}=>F k.val x) ⟨n,le_rfl⟩
lemma lineTailInf_measurable (F:ℕ→EVec d→ℝ≥0∞)(hF:∀ n,Measurable (F n))(n:ℕ):
    Measurable (lineTailInf F n):=Measurable.iInf (fun k=>hF k.val)

lemma line_liminf_domination (F:ℕ→EVec d→ℝ≥0∞)(g:EVec d→ℝ≥0∞)
    (x:EVec d)(hx:Tendsto (fun n=>F n x) atTop (𝓝 (g x))):
    g x≤⨆ n,lineTailInf F n x:=by
  by_contra! h
  obtain ⟨c,hc,hg⟩:=exists_between h
  have he:∀ᶠ n:ℕ in atTop,c<F n x:=hx.eventually (Ioi_mem_nhds hg)
  obtain ⟨N,hN⟩:=eventually_atTop.mp he
  have H:c≤lineTailInf F N x:=le_iInf (fun k=>(hN k.val k.property).le)
  exact (not_lt_of_ge (H.trans (le_iSup (fun n=>lineTailInf F n x) N))) hc

/-- Fatou transfer for the whole true (countable-axis) maximal operator,
using its monotone continuity and representative invariance. This works
without a uniform scalar bound on the approximants or local line
integrability assumed on individual exceptional lines. -/
theorem actual_lineMax_fatou_bound (S:Set (EVec d))(hS:S.Countable)
    (F:ℕ→EVec d→ℝ≥0∞)(g:EVec d→ℝ≥0∞)(hF:∀ n,Measurable (F n))
    (hg:AEMeasurable g volume)(hLim:∀ᵐ x∂volume,Tendsto (fun n=>F n x) atTop (𝓝 (g x)))
    {p:ℝ}(hp:0<p)(B:ℝ≥0∞)
    (hBound:∀ n,(∫⁻ x,lineMax S (F n) x^p)≤B):
    (∫⁻ x,lineMax S g x^p)≤B:=by
  let G:=fun x:EVec d=>⨆ n,lineTailInf F n x
  let g':EVec d→ℝ≥0∞:=fun x=>min (g x) (G x)
  have hG:Measurable G:=Measurable.iSup (lineTailInf_measurable F hF)
  have hgg:g=ᵐ[volume]g':=by
    filter_upwards [hLim] with x hx
    exact (min_eq_left (line_liminf_domination F g x hx)).symm
  have hM:=actual_countable_axis_ae_invariant volume hS hgg
  have hE:(∫⁻ x,lineMax S g x^p)=(∫⁻ x,lineMax S g' x^p):=lintegral_congr_ae (hM.fun_comp (fun t=>t^p))
  rw [hE]
  have hle:(∫⁻ x,lineMax S g' x^p)≤∫⁻ x,lineMax S G x^p:=
    lintegral_mono (fun x=>ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun x=>min_le_right _ _) x) hp.le)
  apply hle.trans
  have hEq:(fun x=>lineMax S G x^p)=(fun x=>⨆ n,lineMax S (lineTailInf F n) x^p):=by
    funext x
    rw [show lineMax S G x=⨆ n,lineMax S (lineTailInf F n) x from
      actual_lineMax_iSup_monotone S _ (lineTailInf_measurable F hF) (lineTailInf_mono F) x,
      ennreal_rpow_isup _ hp]
  rw [hEq]
  have hMeas:∀ n,Measurable (fun x=>lineMax S (lineTailInf F n) x^p):=fun n=>
    ENNReal.continuous_rpow_const.measurable.comp (actual_lineMax_countable_measurable S hS (lineTailInf_measurable F hF n))
  have hMono:Monotone (fun n x=>lineMax S (lineTailInf F n) x^p):=fun n m hnm x=>
    ENNReal.rpow_le_rpow (actual_lineMax_input_mono S (fun y=>lineTailInf_mono F hnm y) x) hp.le
  rw [lintegral_iSup hMeas hMono]
  exact iSup_le (fun n=>(lintegral_mono (fun x=>ENNReal.rpow_le_rpow
    (actual_lineMax_input_mono S (lineTailInf_le F n) x) hp.le)).trans (hBound n))
end
end Directional
