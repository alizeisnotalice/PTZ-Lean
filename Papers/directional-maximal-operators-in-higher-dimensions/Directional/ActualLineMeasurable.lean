import Directional.ActualRealLine
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma lineAverage_lt_iff (f:V→ℝ≥0∞) (x u:V) {t:ℝ} (ht:0<t) {c:ℝ≥0∞}:
    c < lineAverage f x u t↔c*ENNReal.ofReal (2*t)<∫⁻ s in Icc (-t) t,f (x+s•u):=by
  have hpos:0<ENNReal.ofReal (2*t):=ENNReal.ofReal_pos.mpr (by positivity)
  unfold lineAverage
  rw [←ENNReal.div_eq_inv_mul,ENNReal.lt_div_iff_mul_lt]
  · exact Or.inl hpos.ne'
  · exact Or.inl ENNReal.ofReal_ne_top

/-- Exact rational-radius reduction, for every nonnegative datum,
even before measurability and without changing any line. -/
theorem actual_line_rational_sup (f:V→ℝ≥0∞) (x u:V):
    (⨆ t:{t:ℝ//0<t},lineAverage f x u t.val)=
      ⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ):=by
  let L : {t:ℝ//0<t}→ℝ≥0∞:=fun t=>lineAverage f x u t.val
  let Q : {r:ℚ//0<r}→ℝ≥0∞:=fun r=>lineAverage f x u (r.val:ℝ)
  change (⨆ t,L t)=⨆ r,Q r
  apply le_antisymm
  swap
  · apply iSup_le
    intro r
    let t:{t:ℝ//0<t}:=⟨(r.val:ℝ),by exact_mod_cast r.property⟩
    exact le_iSup L t
  by_contra! h
  let c:ℝ≥0∞:=⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ)
  obtain ⟨t,ht⟩:=lt_iSup_iff.mp h
  change c < lineAverage f x u t.val at ht
  have hc:c≠⊤:=ne_top_of_lt ht
  have ht': c*ENNReal.ofReal (2*t.val)<∫⁻ s in Icc (-t.val) t.val,f (x+s•u):=
    (lineAverage_lt_iff f x u t.property).mp ht
  have hC:ContinuousAt (fun s:ℝ=>c*ENNReal.ofReal (2*s)) t.val:=
    (ENNReal.continuous_const_mul hc).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  have he:∀ᶠ s:ℝ in 𝓝 t.val,c*ENNReal.ofReal (2*s)<∫⁻ r in Icc (-t.val) t.val,f (x+r•u):=
    hC.eventually (Iio_mem_nhds ht')
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp he
  obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn (show t.val<t.val+ε by linarith)
  have hrp:0<(r:ℝ):=t.property.trans hr1
  have hrq:0<r:=by exact_mod_cast hrp
  have hrb:(r:ℝ)∈ball t.val ε:=by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr1)]
    linarith
  have hR:Icc (-t.val) t.val⊆Icc (-(r:ℝ)) (r:ℝ):=
    Icc_subset_Icc (by linarith) hr1.le
  have htR: c < lineAverage f x u (r:ℝ):=
    (lineAverage_lt_iff f x u hrp).mpr ((hsub hrb).trans_le (lintegral_mono_set hR))
  have hB:Q ⟨r,hrq⟩ ≤ c:=le_iSup Q ⟨r,hrq⟩
  exact (not_lt_of_ge hB) htR

lemma lineMax_singleton (f:V→ℝ≥0∞) (u x:V):
    lineMax ({u}:Set V) f x=⨆ t:{t:ℝ//0<t},lineAverage f x u t.val:=by
  apply le_antisymm (iSup_le (fun v=>by have h:v.val=u:=v.property;rw [h]))
  exact iSup_le (fun t=>lineAverage_le _ f x (mem_singleton u) t.property)

lemma lineAverage_measurable {f:V→ℝ≥0∞} (hf:Measurable f) (u:V) (t:ℝ):
    Measurable (fun x=>lineAverage f x u t):=by
  let g:V×ℝ→ℝ≥0∞:=fun z=>f (z.1+z.2•u)
  have hcont:Continuous (fun z:V×ℝ=>z.1+z.2•u):=continuous_fst.add (continuous_snd.smul continuous_const)
  have hg:Measurable g:=hf.comp hcont.measurable
  exact measurable_const.mul (hg.lintegral_prod_right' (ν:=volume.restrict (Icc (-t) t)))

theorem actual_lineMax_singleton_measurable {f:V→ℝ≥0∞} (hf:Measurable f) (u:V):
    Measurable (lineMax {u} f):=by
  have he:(lineMax {u} f)=(fun x=>⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ)):=by
    funext x;rw [lineMax_singleton,actual_line_rational_sup]
  rw [he]
  exact Measurable.iSup (fun r=>lineAverage_measurable hf u (r.val:ℝ))

theorem actual_lineMax_countable_measurable (S:Set V) (hS:S.Countable) {f:V→ℝ≥0∞} (hf:Measurable f):
    Measurable (lineMax S f):=by
  letI : Countable S:=hS
  have he:lineMax S f=(fun x=>⨆ u:S,lineMax {u.val} f x):=by
    funext x
    simp_rw [lineMax_singleton]
    rfl
  rw [he]
  exact Measurable.iSup (fun u=>actual_lineMax_singleton_measurable hf u.val)

end
end Directional
