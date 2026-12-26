import R157.ReceiverFoundations
namespace R157
open Set Filter MeasureTheory Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {α I:Type*}[MeasurableSpace α]
variable (μ:Measure α)
def sqEnergy (f:α→ℂ):ℝ≥0∞:=∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂μ
structure WeightedShiftData where
  indices:Finset I
  coeff:I→α→ℂ
  receiver:I→α→α
  hCoe:∀i,Measurable (coeff i)
  hRec:∀i,Measurable (receiver i)
  gate:Set α
  gateMeasurable:MeasurableSet gate
  support:∀i∈indices,∀x,coeff i x≠0→x∈gate∧receiver i x∉gate
  activeCount:ℕ
  activeBound:∀x,(indices.filter (fun i=>coeff i x≠0)).card≤activeCount
  energyC:ℝ≥0∞
  energyFinite:energyC≠⊤
  rowEnergy:∀f:α→ℂ,Measurable f→
    (∑i∈indices,sqEnergy μ (fun x=>coeff i x*f (receiver i x)))≤energyC*sqEnergy μ f
variable {μ} (P:WeightedShiftData (I:=I) μ)
def shiftFun (f:α→ℂ)(x:α):ℂ:=∑i∈P.indices,P.coeff i x*f (P.receiver i x)
lemma shiftFun_measurable {f:α→ℂ}(hf:Measurable f):Measurable (shiftFun P f):=
  Finset.measurable_sum _ (fun i hi=>(P.hCoe i).mul (hf.comp (P.hRec i)))
lemma shiftFun_add (f g:α→ℂ):shiftFun P (f+g)=shiftFun P f+shiftFun P g:=by
  funext x
  unfold shiftFun
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma shiftFun_smul (c:ℂ)(f:α→ℂ):shiftFun P (c•f)=c•shiftFun P f:=by
  funext x
  unfold shiftFun
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi;ring
lemma shiftFun_sub (f g:α→ℂ):shiftFun P (f-g)=shiftFun P f-shiftFun P g:=by
  funext x
  unfold shiftFun
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma shiftFun_zero_off_gate {f:α→ℂ}{x:α}(hx:x∉P.gate):shiftFun P f x=0:=by
  unfold shiftFun
  apply Finset.sum_eq_zero
  intro i hi
  have h:P.coeff i x=0:=by by_contra h;exact hx (P.support i hi x h).1
  rw [h,zero_mul]
lemma shiftFun_square_zero (f:α→ℂ):shiftFun P (shiftFun P f)=0:=by
  funext x
  unfold shiftFun at *
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h:P.coeff i x=0
  · rw [h,zero_mul]
  · rw [show (∑j∈P.indices,P.coeff j (P.receiver i x)*f (P.receiver j (P.receiver i x)))=0 from
      shiftFun_zero_off_gate P (P.support i hi x h).2,mul_zero]
lemma shiftFun_pointwise_energy (f:α→ℂ)(x:α):
    ‖shiftFun P f x‖^2≤P.activeCount*(∑i∈P.indices,‖P.coeff i x*f (P.receiver i x)‖^2):=by
  let s:=P.indices.filter (fun i=>P.coeff i x≠0)
  let h:=fun i=>P.coeff i x*f (P.receiver i x)
  have hsum:shiftFun P f x=∑i∈s,h i:=by
    unfold shiftFun s h
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:P.coeff i x=0 <;> simp [h]
  have hNorm:‖∑i∈s,h i‖≤∑i∈s,‖h i‖:=norm_sum_le _ _
  rw [hsum]
  refine ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i hi=>norm_nonneg _))).2 hNorm).trans ?_
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _ : I=>(1:ℝ)) (fun i=>‖h i‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hCS
  refine hCS.trans ?_
  apply mul_le_mul
  · exact_mod_cast P.activeBound x
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi hnot=>sq_nonneg _)
  · exact Finset.sum_nonneg (fun i hi=>sq_nonneg _)
  · positivity
lemma shiftFun_energy {f:α→ℂ}(hf:Measurable f):
    sqEnergy μ (shiftFun P f)≤(P.activeCount:ℝ≥0∞)*P.energyC*sqEnergy μ f:=by
  unfold sqEnergy
  have hM:∀i∈P.indices,Measurable (fun x=>ENNReal.ofReal (‖P.coeff i x*f (P.receiver i x)‖^2)):=
    fun i hi=>(((P.hCoe i).mul (hf.comp (P.hRec i))).norm.pow_const _).ennreal_ofReal
  calc
    _≤∫⁻ x,(P.activeCount:ℝ≥0∞)*∑i∈P.indices,ENNReal.ofReal (‖P.coeff i x*f (P.receiver i x)‖^2) ∂μ:=by
      apply lintegral_mono
      intro x
      refine (ENNReal.ofReal_le_ofReal (shiftFun_pointwise_energy P f x)).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun i hi=>sq_nonneg _)]
    _=(P.activeCount:ℝ≥0∞)*∑i∈P.indices,∫⁻ x,ENNReal.ofReal (‖P.coeff i x*f (P.receiver i x)‖^2) ∂μ:=by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ hM),lintegral_finsetSum _ hM]
    _≤_:=by rw [mul_assoc];exact mul_le_mul_right (P.rowEnergy f hf) _
lemma sqEnergy_congr {f g:α→ℂ}(h:f=ᵐ[μ] g):sqEnergy μ f=sqEnergy μ g:=
  lintegral_congr_ae (h.mono (fun x h=>by change ENNReal.ofReal (‖f x‖^2)=ENNReal.ofReal (‖g x‖^2);rw [h]))
lemma shiftFun_ae_congr {f g:α→ℂ}(hf:Measurable f)(hg:Measurable g)(h:f=ᵐ[μ] g):
    shiftFun P f=ᵐ[μ] shiftFun P g:=by
  have hZero:sqEnergy μ (f-g)=0:=by
    rw [sqEnergy_congr (μ:=μ) (h.mono (fun x hx=>by change f x-g x=0;rw [hx,sub_self]))]
    simp [sqEnergy]
  have h:=shiftFun_energy P (hf.sub hg)
  rw [hZero,mul_zero] at h
  have he:sqEnergy μ (shiftFun P (f-g))=0:=nonpos_iff_eq_zero.mp h
  have hx:= (lintegral_eq_zero_iff' ((shiftFun_measurable P (hf.sub hg)).norm.pow_const 2).ennreal_ofReal.aemeasurable).mp he
  rw [shiftFun_sub,EventuallyEq] at hx
  filter_upwards [hx] with x hx
  change ENNReal.ofReal (‖shiftFun P f x-shiftFun P g x‖^2)=0 at hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (by have H:=ENNReal.ofReal_eq_zero.mp hx;nlinarith))
def measurableLpRep (f:Lp ℂ 2 μ):α→ℂ:=(Lp.aestronglyMeasurable f).mk f
lemma measurableLpRep_measurable (f:Lp ℂ 2 μ):Measurable (measurableLpRep f):=(Lp.aestronglyMeasurable f).measurable_mk
lemma measurableLpRep_ae (f:Lp ℂ 2 μ):measurableLpRep f=ᵐ[μ] f:=(Lp.aestronglyMeasurable f).ae_eq_mk.symm
lemma shiftMemLp (f:Lp ℂ 2 μ):MemLp (shiftFun P (measurableLpRep f)) 2 μ:=by
  have hMe:=shiftFun_measurable P (measurableLpRep_measurable f)
  rw [memLp_iff]
  have h:=shiftFun_energy P (measurableLpRep_measurable f)
  rw [sqEnergy_congr (μ:=μ) (measurableLpRep_ae f)] at h
  simp only [sqEnergy] at h
  rw [←L2_seminorm_eq_square_integral (Lp.aestronglyMeasurable f),
      ←L2_seminorm_eq_square_integral hMe.aestronglyMeasurable] at h
  have hFinite:((P.activeCount:ℝ≥0∞)*P.energyC*eLpNorm f 2 μ^2)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top P.activeCount) P.energyFinite)
      (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))
  by_contra! H
  have he:eLpNorm (shiftFun P (measurableLpRep f)) 2 μ=⊤:=top_le_iff.mp H
  rw [he,ENNReal.top_pow (by norm_num)] at h
  exact hFinite (top_le_iff.mp h)
def shiftLinear: Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 μ where
  toFun f:=(shiftMemLp P f).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    have hRep:measurableLpRep (f+g)=ᵐ[μ] measurableLpRep f+measurableLpRep g:=
      (measurableLpRep_ae (f+g)).trans ((Lp.coeFn_add f g).trans ((measurableLpRep_ae f).symm.add (measurableLpRep_ae g).symm))
    have hEq:=shiftFun_ae_congr P (measurableLpRep_measurable (f+g)) ((measurableLpRep_measurable f).add (measurableLpRep_measurable g)) hRep
    rw [shiftFun_add] at hEq
    exact ((shiftMemLp P (f+g)).coeFn_toLp.trans hEq).trans
      (((shiftMemLp P f).coeFn_toLp.symm.add (shiftMemLp P g).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
  map_smul' := by
    intro c f;apply Lp.ext
    have hRep:measurableLpRep (c•f)=ᵐ[μ] c•measurableLpRep f:=
      (measurableLpRep_ae (c•f)).trans ((Lp.coeFn_smul c f).trans ((measurableLpRep_ae f).symm.const_smul c))
    have hEq:=shiftFun_ae_congr P (measurableLpRep_measurable (c•f)) ((measurableLpRep_measurable f).const_smul c) hRep
    rw [shiftFun_smul] at hEq
    exact ((shiftMemLp P (c•f)).coeFn_toLp.trans hEq).trans
      (((shiftMemLp P f).coeFn_toLp.symm.const_smul c).trans (Lp.coeFn_smul _ _).symm)
lemma shiftLinear_ae (f:Lp ℂ 2 μ):shiftLinear P f=ᵐ[μ] shiftFun P (measurableLpRep f):=(shiftMemLp P f).coeFn_toLp
lemma shiftLinear_square_zero (f:Lp ℂ 2 μ):shiftLinear P (shiftLinear P f)=0:=by
  apply Lp.ext
  have hRep:measurableLpRep (shiftLinear P f)=ᵐ[μ] shiftFun P (measurableLpRep f):=
    (measurableLpRep_ae _).trans (shiftLinear_ae P f)
  have hEq:=shiftFun_ae_congr P (measurableLpRep_measurable _) (shiftFun_measurable P (measurableLpRep_measurable f)) hRep
  rw [shiftFun_square_zero] at hEq
  exact ((shiftLinear_ae P _).trans hEq).trans (Lp.coeFn_zero ℂ 2 μ).symm
lemma shiftLinear_norm_bound (f:Lp ℂ 2 μ):
    ‖shiftLinear P f‖≤Real.sqrt (((P.activeCount:ℝ≥0∞)*P.energyC).toReal)*‖f‖:=by
  have hMe:=shiftFun_measurable P (measurableLpRep_measurable f)
  have h:=shiftFun_energy P (measurableLpRep_measurable f)
  rw [sqEnergy_congr (μ:=μ) (measurableLpRep_ae f)] at h
  simp only [sqEnergy] at h
  rw [←L2_seminorm_eq_square_integral (Lp.aestronglyMeasurable f),
      ←L2_seminorm_eq_square_integral hMe.aestronglyMeasurable] at h
  have ht:((P.activeCount:ℝ≥0∞)*P.energyC*eLpNorm f 2 μ^2)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top P.activeCount) P.energyFinite) (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))
  have hReal:=ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_pow] at hReal
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (shiftLinear_ae P f)]
  exact hReal
def shiftOperator: Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 μ:=
  (shiftLinear P).mkContinuous (Real.sqrt (((P.activeCount:ℝ≥0∞)*P.energyC).toReal)) (shiftLinear_norm_bound P)
lemma shiftOperator_square_zero (f:Lp ℂ 2 μ):shiftOperator P (shiftOperator P f)=0:=shiftLinear_square_zero P f
lemma shiftOperator_bound:‖shiftOperator P‖≤Real.sqrt (((P.activeCount:ℝ≥0∞)*P.energyC).toReal):=
  (shiftLinear P).mkContinuous_norm_le (Real.sqrt_nonneg _) _
end
end R157
