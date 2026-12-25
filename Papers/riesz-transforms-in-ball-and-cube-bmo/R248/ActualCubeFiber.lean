import R248.ActualCubeLaw

/-! Genuine coordinate fiber decomposition of the actual cube posterior,
and its conditional Jensen inequality. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def fiberInput {n:ℕ} (i:Fin (n+1)) (q:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n) (u:ℝ):ℝ:=
  q ((splitCoord i).symm (u,v))

def fiberMean {n:ℕ} (i:Fin (n+1)) (t s:ℝ) (q:R245.HeatSpace (n+1)→ℝ) (v:R245.HeatSpace n):ℝ:=
  intervalPosterior t (fiberInput i q v) s

theorem fiberInput_measurable {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) (v:R245.HeatSpace n):
    Measurable (fiberInput i q v):=by
  unfold fiberInput
  let E:ℝ→R245.HeatSpace (n+1):=fun u=>(splitCoord i).symm (u,v)
  have hE:Measurable E:=(splitCoord i).symm.measurable.comp (measurable_id.prodMk measurable_const)
  exact hq.comp hE

theorem intervalLaw_joint_measurable:Measurable (fun z:ℝ×ℝ×ℝ=>intervalLaw z.1 z.2.1 z.2.2):=by
  let E:ℝ×ℝ×ℝ→ℝ×ℝ:=fun z=>(z.1,z.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp:Measurable (fun p:ℝ×ℝ=>intervalDensity p.1 p.2):=by
    have H:(fun p:ℝ×ℝ=>intervalDensity p.1 p.2)=fun p=>intervalW p.1 p.2/2:=funext fun p=>by rw [intervalW_eq_density];ring
    rw [H];exact intervalW_joint_measurable.div_const _
  have hk:Measurable (fun z:ℝ×ℝ×ℝ=>R245.heat1 z.1 z.2.1 z.2.2):=by
    unfold R245.heat1;fun_prop
  have hu:Measurable (fun z:ℝ×ℝ×ℝ=>uniformInterval z.2.2):=uniformInterval_measurable.comp (measurable_snd.comp measurable_snd)
  have H:Measurable (fun z=>R245.heat1 z.1 z.2.1 z.2.2*uniformInterval z.2.2/intervalDensity (E z).1 (E z).2):=
    (hk.mul hu).div (hp.comp hE)
  simpa only [E,intervalLaw] using H

theorem fiberMean_positive_time_measurable {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ}
    (hq:Measurable q):
    Measurable (fun z:ℝ×ℝ×R245.HeatSpace n=>if 0<z.1 then fiberMean i z.1 z.2.1 q z.2.2 else 0):=by
  let X:=ℝ×ℝ×R245.HeatSpace n
  let E:X×ℝ→ℝ×ℝ×ℝ:=fun z=>(z.1.1,(z.1.2.1,z.2))
  let Y:X×ℝ→R245.HeatSpace (n+1):=fun z=>(splitCoord i).symm (z.2,z.1.2.2)
  have he:Measurable E:=(measurable_fst.comp measurable_fst).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hy:Measurable Y:=(splitCoord i).symm.measurable.comp
    (measurable_snd.prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hF:Measurable (fun z:X×ℝ=>intervalLaw z.1.1 z.1.2.1 z.2*q ((splitCoord i).symm (z.2,z.1.2.2))):=by
    simpa only [E,Y,Function.comp_def] using ((intervalLaw_joint_measurable.comp he).mul (hq.comp hy))
  have hInt:Measurable (fun z:X=>∫ u,intervalLaw z.1 z.2.1 u*fiberInput i q z.2.2 u):=by
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have H:Measurable (fun z:X=>if 0<z.1 then ∫ u,intervalLaw z.1 z.2.1 u*fiberInput i q z.2.2 u else 0):=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) hInt measurable_const
  convert H using 1
  funext z
  by_cases ht:0<z.1
  · simp only [if_pos ht,fiberMean,intervalPosterior_law_eq ht]
  · simp [ht]

theorem fiberMean_measurable {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):Measurable (fiberMean i t s q):=by
  let E:R245.HeatSpace n→ℝ×ℝ×R245.HeatSpace n:=fun v=>(t,(s,v))
  have he:Measurable E:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
  simpa [E,Function.comp_def,ht] using (fiberMean_positive_time_measurable i hq).comp he

theorem fiberMean_abs_le {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M) (v:R245.HeatSpace n):
    |fiberMean i t s q v|≤M:=
  intervalPosterior_abs_le ht (fiberInput_measurable i hq v) hM (fun u=>hb _) s

theorem cubePosterior_split {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ) (x:R245.HeatSpace n)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    cubePosterior t q ((splitCoord i).symm (s,x))=
      ∫ v,cubeLaw t x v*fiberMean i t s q v:=by
  let E:=splitCoord i
  let f:R245.HeatSpace (n+1)→ℝ:=fun y=>cubeLaw t (E.symm (s,x)) y*q y
  have hf:Integrable f:=cubePosterior_integrable_source ht _ hq hM hb
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  have H:Integrable (fun z:ℝ×R245.HeatSpace n=>f (E.symm z)) ((volume:Measure ℝ).prod volume):=(hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hf
  unfold cubePosterior
  change (∫ y,f y)=_
  rw [←hE.integral_comp E.symm.measurableEmbedding f,integral_prod_symm _ H]
  apply integral_congr_ae
  filter_upwards with v
  change (∫ u,cubeLaw t (E.symm (s,x)) (E.symm (u,v))*q (E.symm (u,v)))=_
  simp_rw [show ∀ u,cubeLaw t (E.symm (s,x)) (E.symm (u,v))=intervalLaw t s u*cubeLaw t x v from fun u=>cubeLaw_split i t s u x v]
  have hEq:(fun u=>intervalLaw t s u*cubeLaw t x v*q (E.symm (u,v)))=
    fun u=>cubeLaw t x v*(intervalLaw t s u*fiberInput i q v u):=by funext u;unfold fiberInput E;ring
  rw [hEq,integral_const_mul,←intervalPosterior_law_eq ht];rfl

theorem cubePosterior_fiber_Jensen {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ) (x:R245.HeatSpace n)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    (cubePosterior t q ((splitCoord i).symm (s,x)))^2≤
      ∫ v,cubeLaw t x v*(fiberMean i t s q v)^2:=by
  have hm:=fiberMean_measurable i ht s hq
  have hmb:=fiberMean_abs_le i ht s hq hM hb
  rw [cubePosterior_split i ht s x hq hM hb]
  exact weightedJensen_square (cubeLaw_nonneg ht x) (cubeLaw_mass ht x) (cubeLaw_integrable ht x)
    (cubePosterior_integrable_source ht x hm hM hmb)
    (cubePosterior_integrable_source ht x (hm.pow_const (2:ℕ)) (sq_nonneg M)
      (fun v=>by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmb v) 2))

end
end R248.Actual
