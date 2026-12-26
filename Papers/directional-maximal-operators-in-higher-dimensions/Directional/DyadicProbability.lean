import Directional.PositiveKernelVector
import Directional.ActualAxisAE
import R324.FiniteAverageMoment
namespace Directional
open MeasureTheory Set Filter Finset Real R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000

abbrev PosRadius:={r:ℝ//0 < r}
def boxProbability (r:PosRadius):Measure ℝ:=
  (ENNReal.ofReal (2*r.val))⁻¹ • (volume.restrict (Icc (-r.val) r.val))
instance boxProbability_prob (r:PosRadius):IsProbabilityMeasure (boxProbability r):=by
  constructor
  unfold boxProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc,show r.val- -r.val=2*r.val by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) r.property)).ne' ENNReal.ofReal_ne_top
lemma boxProbability_symm (r:PosRadius):Measure.map (fun s:ℝ=> -s) (boxProbability r)=boxProbability r:=by
  unfold boxProbability
  rw [Measure.map_smul]
  have h:MeasurePreserving (fun s:ℝ=> -s) (volume.restrict (Icc (-r.val) r.val)) (volume.restrict (Icc (-r.val) r.val)):=by
    have H:=(Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (measurableSet_Icc:MeasurableSet (Icc (-r.val) r.val))
    have he:(fun s:ℝ=> -s) ⁻¹' Icc (-r.val) r.val=Icc (-r.val) r.val:=by
      ext x
      change (-r.val ≤  -x ∧ -x ≤ r.val)↔(-r.val ≤ x ∧ x ≤ r.val)
      constructor  <;>  rintro ⟨h1,h2⟩  <;>  constructor  <;>  linarith
    rwa [he] at H
  rw [h.map_eq]

def dyadicExpand (r:PosRadius)(k:ℕ):PosRadius:=⟨(2:ℝ)^k*r.val,mul_pos (by positivity) r.property⟩
def dyadicProbWeight (k:ℕ):ℝ≥0∞:=(2:ℝ≥0∞)⁻¹^(k+1)
lemma dyadicProbWeight_sum:(∑'k,dyadicProbWeight k)=1:=by
  unfold dyadicProbWeight
  rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
def dyadicProbability (r:PosRadius):Measure ℝ:=
  Measure.sum (fun k:ℕ=> dyadicProbWeight k • boxProbability (dyadicExpand r k))
instance dyadicProbability_prob (r:PosRadius):IsProbabilityMeasure (dyadicProbability r):=by
  constructor
  unfold dyadicProbability
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,dyadicProbWeight_sum]
lemma dyadicProbability_symm (r:PosRadius):Measure.map (fun s:ℝ=> -s) (dyadicProbability r)=dyadicProbability r:=by
  ext s hs
  unfold dyadicProbability
  rw [Measure.map_apply measurable_neg hs,Measure.sum_apply _ (hs.preimage measurable_neg),Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  congr 1
  rw [←Measure.map_apply measurable_neg hs,boxProbability_symm]

variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
    [MeasureSpace V][BorelSpace V][(volume:Measure V).IsAddHaarMeasure]

def positiveAxisConv (ν:Measure ℝ)(u:V)(f:V → ℝ≥0∞)(x:V):ℝ≥0∞:=
  ∫⁻s,f (x+s•u) ∂ν
lemma positiveAxisConv_measurable (ν:Measure ℝ)[SigmaFinite ν](u:V){f:V → ℝ≥0∞}(hf:Measurable f):
    Measurable (positiveAxisConv ν u f):=
  (hf.comp (measurable_fst.add (measurable_snd.smul_const u))).lintegral_prod_right'
lemma positiveAxisConv_bound (ν:Measure ℝ)[IsProbabilityMeasure ν](u:V){f:V → ℝ≥0∞}{B:ℝ≥0∞}
    (hB:∀x,f x ≤ B)(x:V):positiveAxisConv ν u f x ≤ B:=
  (lintegral_mono (fun s=> hB _)).trans_eq (by simp)
lemma positiveAxisConv_square (ν:Measure ℝ)[IsProbabilityMeasure ν](u:V){f:V → ℝ≥0∞}
    (hf:Measurable f)(x:V):(positiveAxisConv ν u f x)^2 ≤ positiveAxisConv ν u (fun x=> (f x)^2) x:=by
  unfold positiveAxisConv
  have h:=lintegral_prob_power_le ν (fun s:ℝ=> f (x+s•u))
    (hf.comp (measurable_const.add (measurable_id.smul_const _))) (m:=2) (by norm_num)
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
lemma positiveAxisConv_pair (ν:Measure ℝ)[SigmaFinite ν](hν:Measure.map (fun s:ℝ=> -s) ν=ν)
    (u:V){f g:V → ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    (∫⁻x,positiveAxisConv ν u f x*g x)=(∫⁻x,f x*positiveAxisConv ν u g x):=by
  let A:V×ℝ → ℝ≥0∞:=fun p=> f (p.1+p.2•u)*g p.1
  let B:V×ℝ → ℝ≥0∞:=fun p=> f p.1*g (p.1-p.2•u)
  have hmA:Measurable A:=(hf.comp (measurable_fst.add (measurable_snd.smul_const u))).mul (hg.comp measurable_fst)
  have hmB:Measurable B:=(hf.comp measurable_fst).mul (hg.comp (measurable_fst.sub (measurable_snd.smul_const u)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod A hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAxisConv A
      exact (lintegral_mul_const _ (hf.comp (measurable_const.add (measurable_id.smul_const u)))).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm A hmA.aemeasurable,lintegral_prod_symm B hmB.aemeasurable]
      apply lintegral_congr
      intro s
      have hM:=measurePreserving_add_right (volume:Measure V) (-s•u)
      have hMe:Measurable (fun x:V=> A (x,s)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      have he:∀x:V,A (x+ -s•u,s)=B (x,s):=by
        intro x
        unfold A B
        rw [neg_smul,←sub_eq_add_neg,sub_add_cancel]
      simp_rw [he] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod B hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B positiveAxisConv
      have hMe:Measurable (fun s:ℝ=> g (x-s•u)):=hg.comp (measurable_const.sub (measurable_id.smul_const u))
      change (∫⁻s:ℝ,f x*g (x-s•u) ∂ν)=_
      rw [lintegral_const_mul _ hMe]
      congr 1
      conv_lhs=> rw [←hν]
      rw [lintegral_map hMe measurable_neg]
      simp_rw [neg_smul,sub_neg_eq_add]

lemma boxProbability_axisConv (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (boxProbability r) u f x=lineAverage f x u r.val:=by
  unfold positiveAxisConv boxProbability lineAverage
  rw [lintegral_smul_measure,smul_eq_mul]
lemma dyadicProbability_axisConv (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (dyadicProbability r) u f x=
      ∑'k,dyadicProbWeight k*lineAverage f x u (dyadicExpand r k).val:=by
  unfold positiveAxisConv dyadicProbability
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,smul_eq_mul]
  apply tsum_congr
  intro k
  change dyadicProbWeight k*positiveAxisConv (boxProbability (dyadicExpand r k)) u f x=_
  rw [boxProbability_axisConv]
lemma dyadicProbability_axisConv_le_max (r:PosRadius)(u:V)(f:V → ℝ≥0∞)(x:V):
    positiveAxisConv (dyadicProbability r) u f x ≤ lineMax {u} f x:=by
  rw [dyadicProbability_axisConv]
  refine (ENNReal.tsum_le_tsum fun k=> mul_le_mul_left'
    (lineAverage_le {u} f x (by simp) (dyadicExpand r k).property) _).trans_eq ?_
  rw [ENNReal.tsum_mul_right,dyadicProbWeight_sum,one_mul]

lemma kernelAxisStrong {p:ℝ}(hp:1 < p)(u:V){f:V → ℝ≥0∞}(hf:Measurable f):
    (∫⁻x,(lineMax {u} f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻x,(f x)^p):=by
  by_cases h:(∫⁻x,(f x)^p)=⊤
  · have hpp:0<p:=by linarith
    have hp1:0<p-1:=by linarith
    have hc:0<realStrongC p:=by unfold realStrongC;exact Real.rpow_pos_of_pos (by positivity) _
    have hP:ENNReal.ofReal ((realStrongC p)^p)≠0:=(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hc _)).ne'
    rw [h,ENNReal.mul_top hP]
    exact le_top
  exact (actual_single_axis_strong volume u hp f hf.aemeasurable h).2

/-- Actual positive dyadic-interval mixture receiver in any Euclidean
direction. It is an explicit sum of normalized centered intervals. -/
def dyadicAxisFamily {I:Type*}[Fintype I](u:V)(r:I → PosRadius):PositiveKernelFamily I V where
  T:=fun i=> positiveAxisConv (dyadicProbability (r i)) u
  M:=lineMax {u}
  C:=fun p=> ENNReal.ofReal ((realStrongC p)^p)
  measurable_T:=fun i {f} h=> positiveAxisConv_measurable _ u h
  measurable_M:=fun {f} h=> actual_lineMax_singleton_measurable h u
  bounded_T:=fun i {f b} h=> positiveAxisConv_bound _ u h
  square_T:=fun i {f} h=> positiveAxisConv_square _ u h
  T_pair:=fun i {f g} h1 h2=> positiveAxisConv_pair _ (dyadicProbability_symm _) u h1 h2
  T_le_M:=fun i {f} _ x=> dyadicProbability_axisConv_le_max (r i) u f x
  strong_M:=fun {p} hp {f} hf=> kernelAxisStrong hp u hf
  finite_C:=fun {_} _=> ENNReal.ofReal_ne_top

end
end Directional
