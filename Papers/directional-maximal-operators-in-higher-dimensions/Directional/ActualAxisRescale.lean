import Directional.ActualComplexityInduction
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]
  [MeasurableSpace V][BorelSpace V][FiniteDimensional ℝ V]

lemma actual_lineAverage_rescale (f:V→ℝ≥0∞)(x v:V){a t:ℝ}(ha:a≠0)(ht:0<t):
    lineAverage f x (a•v) t=lineAverage f x v (|a| *t):=by
  let I:=Icc (-t) t
  let J:=Icc (-(|a| *t)) (|a| *t)
  let B:ℝ≃ₗ[ℝ]ℝ:=scaleEquiv a ha
  have hB:B ⁻¹' J=I:=by
    ext s
    change a*s∈Icc (-(|a| *t)) (|a| *t)↔s∈Icc (-t) t
    change (- (|a| *t)≤a*s ∧ a*s≤|a| *t)↔(-t≤s∧s≤t)
    rw [←abs_le,abs_mul,mul_le_mul_left (abs_pos.mpr ha),abs_le]
  let bm:=B.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmap:Measure.map (fun s:ℝ=>a*s) volume=ENNReal.ofReal |a|⁻¹ • volume:=by
    have H:=(Measure.map_addHaar_smul (μ:=(volume:Measure ℝ)) ha)
    simpa only [Module.finrank_self,pow_one,abs_inv,smul_eq_mul] using H
  have hmapR:Measure.map bm (volume.restrict I)=ENNReal.ofReal |a|⁻¹ • volume.restrict J:=by
    change Measure.map (fun s:ℝ=>a*s) (volume.restrict I)=_
    have he:(fun s:ℝ=>a*s) ⁻¹' J=I:=hB
    have hm:Measurable (fun s:ℝ=>a*s):=measurable_const.mul measurable_id
    rw [←he,←Measure.restrict_map hm (measurableSet_Icc:MeasurableSet J),
      hmap,Measure.restrict_smul]
  let F:ℝ→ℝ≥0∞:=fun s=>f (x+s•v)
  have hI:∫⁻ s in I,F (a*s)=ENNReal.ofReal |a|⁻¹*(∫⁻ s in J,F s):=by
    have H:=bm.measurableEmbedding.lintegral_map (μ:=volume.restrict I) F
    rw [hmapR,lintegral_smul_measure] at H
    exact H.symm
  have hEq:∀ s:ℝ,f (x+s•(a•v))=F (a*s):=by intro s;simp only [F,smul_smul,mul_comm]
  unfold lineAverage
  simp_rw [hEq]
  change (ENNReal.ofReal (2*t))⁻¹*(∫⁻ s in I,F (a*s))=
    (ENNReal.ofReal (2*(|a| *t)))⁻¹*(∫⁻ s in J,F s)
  rw [hI,←mul_assoc]
  have ha0:0 < |a| :=abs_pos.mpr ha
  have ht2:0≤2*t:=by positivity
  rw [show 2*(|a| *t)=2*t*|a| by ring,ENNReal.ofReal_mul ht2,
    ENNReal.mul_inv,ENNReal.ofReal_inv_of_pos ha0]
  all_goals first | rfl | exact Or.inr ENNReal.ofReal_ne_top | exact Or.inl ENNReal.ofReal_ne_top

lemma actual_lineMax_rescale (f:V→ℝ≥0∞)(v x:V){a:ℝ}(ha:a≠0):
    lineMax {a•v} f x=lineMax {v} f x:=by
  rw [lineMax_singleton,lineMax_singleton]
  apply le_antisymm
  · refine iSup_le (fun t=>?_ )
    rw [actual_lineAverage_rescale _ _ _ ha t.property]
    exact le_iSup (fun r:{r:ℝ//0<r}=>lineAverage f x v r.val) ⟨|a| *t.val,mul_pos (abs_pos.mpr ha) t.property⟩
  · refine iSup_le (fun t=>?_ )
    have ha0:0 < |a| :=abs_pos.mpr ha
    let r:{r:ℝ//0<r}:=⟨t.val/|a|,div_pos t.property ha0⟩
    have H:=le_iSup (fun r:{r:ℝ//0<r}=>lineAverage f x (a•v) r.val) r
    rw [actual_lineAverage_rescale _ _ _ ha r.property] at H
    have he:|a| *r.val=t.val:=by dsimp [r];field_simp
    rwa [he] at H

def axisStrongC (p:ℝ):ℝ:=(1+(ENNReal.ofReal ((realStrongC p)^p)).toReal)^p⁻¹

/-- The actual base of the complexity induction, including arbitrary
multiples of one physical axis. A separate zero direction costs only the
identity operator. -/
theorem actual_axis_set_strong (μ:Measure V)[μ.IsAddHaarMeasure] (S:Set V)
    (hS:S.Countable)(v:V)(ha:∀ u∈S,∃ a:ℝ,u=a•v){p:ℝ}(hp:1<p):
    1≤axisStrongC p∧ StrongEnergy (lineMax S) μ p (axisStrongC p):=by
  classical
  let B:=ENNReal.ofReal ((realStrongC p)^p)
  let C:ℝ:=(1+B.toReal)^p⁻¹
  have hp0:0<p:=by linarith
  have hB:B≠⊤:=ENNReal.ofReal_ne_top
  have hC:1≤C:=Real.one_le_rpow (by linarith [ENNReal.toReal_nonneg (a:=B)]) (inv_nonneg.mpr hp0.le)
  change 1≤C∧StrongEnergy (lineMax S) μ p C
  refine ⟨hC,?_⟩
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable μ hS hf,?_⟩
  obtain ⟨hM,hME⟩:=actual_single_axis_strong μ v hp f hf hfE
  have hE:ENNReal.ofReal (C^p)=1+B:=by
    unfold C
    rw [Real.rpow_inv_rpow (by positivity) hp0.ne',ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg,
      ENNReal.ofReal_one,ENNReal.ofReal_toReal hB]
  have hle:∀ x,lineMax S f x^p≤f x^p+lineMax {v} f x^p:=by
    intro x
    rw [lineMax_as_singletons,ennreal_rpow_isup _ hp0]
    apply iSup_le
    intro u
    obtain ⟨a,ha⟩:=ha u.val u.property
    by_cases h0:a=0
    · rw [ha,h0,zero_smul,lineMax_singleton_zero]
      exact le_self_add
    · rw [ha,actual_lineMax_rescale _ _ _ h0]
      exact le_add_self
  rw [hE,add_mul,one_mul]
  calc
    _≤∫⁻ x,f x^p+lineMax {v} f x^p ∂μ:=lintegral_mono hle
    _=(∫⁻ x,f x^p ∂μ)+(∫⁻ x,lineMax {v} f x^p ∂μ):=
      lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf) _
    _≤_:=add_le_add_left hME _
end
end Directional
