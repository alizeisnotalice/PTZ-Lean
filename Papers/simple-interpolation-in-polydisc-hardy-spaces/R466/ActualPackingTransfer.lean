import R466.ActualHardyPackingFromSI
namespace R466
open MeasureTheory Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000
universe u v

/-- Layer-cake transfer for the already genuine finite-union packing.
No convexity of weak norms, and no disjoint receiver selection assumption. -/
theorem packing_layercake_transfer {ι:Type u} {X:Type v} [MeasurableSpace X]
    (μ:Measure X) (a:ι→ℝ≥0∞) (R:ι→Set X) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,∑ i∈J,a i≤P*μ (⋃ i∈J,R i))
    (b:ι→ℝ) (hb:∀ i,0≤b i) (G:X→ℝ≥0∞) (hG:Measurable G)
    (hGfinite:∀ x,G x≠∞)
    (hDom:∀ i x,x∈R i→ENNReal.ofReal (b i)≤G x):
    (∑' i,a i*ENNReal.ofReal (b i))≤P*(∫⁻ x,G x ∂μ):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro J
  let g:X→ℝ:=fun x=>(G x).toReal
  have hg:Measurable g:=hG.ennreal_toReal
  have hgn:∀ x,0≤g x:=fun _=>ENNReal.toReal_nonneg
  let F:ι→ℝ→ℝ≥0∞:=fun i=>(Iio (b i)).indicator (fun _=>a i)
  have hF:∀ i,Measurable (F i):=fun i=>measurable_const.indicator measurableSet_Iio
  have Hlayer:∀ t:ℝ,∑ i∈J,F i t≤P*μ {x|t<g x}:=by
    intro t
    let J':=J.filter (fun i=>t<b i)
    have hEq:(∑ i∈J,F i t)=∑ i∈J',a i:=by
      unfold J'
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hEq]
    apply (hPack J').trans
    apply mul_le_mul_left'
    apply measure_mono
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i,hi,hir⟩:=hx
    have H1:t<b i:=(Finset.mem_filter.mp hi).2
    exact H1.trans_le (by rw [←ENNReal.toReal_ofReal (hb i)];exact ENNReal.toReal_mono (hGfinite x) (hDom i x hir))
  have Hinner:∀ i,(∫⁻ t in Ioi (0:ℝ),F i t)=a i*ENNReal.ofReal (b i):=by
    intro i
    unfold F
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio (b i)∩Ioi (0:ℝ)=Ioo 0 (b i) by ext t;simp [and_comm],
      lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
  have hTail:Measurable (fun t:ℝ=>μ {x|t<g x}):=
    (show Antitone (fun t:ℝ=>μ {x|t<g x}) from fun s t h=>measure_mono (fun x hx=>lt_of_le_of_lt h hx)).measurable
  calc
    _=∑ i∈J,∫⁻ t in Ioi (0:ℝ),F i t:=by simp only [Hinner]
    _=∫⁻ t in Ioi (0:ℝ),∑ i∈J,F i t:=(lintegral_finset_sum _ (fun i _=>hF i)).symm
    _≤∫⁻ t in Ioi (0:ℝ),P*μ {x|t<g x}:=lintegral_mono Hlayer
    _=P*(∫⁻ t in Ioi (0:ℝ),μ {x|t<g x}):=lintegral_const_mul P hTail
    _=P*(∫⁻ x,G x ∂μ):=by
      have H:=lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hgn) hg.aemeasurable (p:=1) (by norm_num)
      simp only [Real.rpow_one,ENNReal.ofReal_one,one_mul,sub_self,Real.rpow_zero,mul_one] at H
      rw [←H]
      congr 1
      apply lintegral_congr
      intro x
      exact ENNReal.ofReal_toReal (hGfinite x)

/-- Finite packing masses given in real coordinates, converted exactly to
the nonnegative measure-theoretic formulation. -/
theorem packing_real_to_ennreal {ι:Type u} {X:Type v} [MeasurableSpace X] (μ:Measure X)
    (a:ι→ℝ) (ha:∀ i,0≤a i) (R:ι→Set X) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,a i)≤P*μ (⋃ i∈J,R i)):
    ∀ J:Finset ι,∑ i∈J,ENNReal.ofReal (a i)≤P*μ (⋃ i∈J,R i):=by
  intro J
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>ha i)]
  exact hPack J
end
end R466
