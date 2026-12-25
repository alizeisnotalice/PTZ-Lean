import R366.TorusHeatFourier
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance torusBoundaryMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance torusBoundaryHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusBoundaryProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance torusBoundaryAtoms : NoAtoms (volume:Measure UnitAddCircle):=torusHaar_noAtoms

def weightedQuot (f:TorusL2)(z:Torus2):ℂ:=f z/(torusRad z:ℂ)
def ToroidalWeightedRange (f:TorusL2):Prop := MemLp (weightedQuot f) 2 volume

def weightedHeat (t:ℝ)(z:Torus2):ℂ:=(torusRad z:ℂ)*heat2 t z
lemma weightedHeat_norm_sq (t:ℝ)(z:Torus2):
    ‖weightedHeat t z‖^2=(torusRad z)^2*‖heat2 t z‖^2:=by
  rw [weightedHeat,norm_mul,pow_two,Complex.norm_real,Real.norm_of_nonneg (torusRad_nonneg z)]
  ring

lemma weightedHeat_memLp {t:ℝ} (ht:0<t) (ht1:t≤1):MemLp (weightedHeat t) 2 volume := by
  have hM:Measurable (weightedHeat t):=
    (Complex.continuous_ofReal.measurable.comp torusRad_measurable).mul (heat2_continuous ht).measurable
  rw [memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable]
  refine Integrable.mono' (integrable_const (8*heatFactor^2/t:ℝ)) (hM.norm.pow_const 2).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun z=>by
    rw [Real.norm_of_nonneg (by positivity),weightedHeat_norm_sq]
    have hE:Real.exp (-(torusRad z)^2/(8*t))≤1:=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact (heat2_weight_square ht ht1 z).trans (mul_le_of_le_one_right (by positivity) hE))

lemma torusRad_ae_nonzero:∀ᵐ z:Torus2 ∂volume,torusRad z≠0 := by
  have H:∀ᵐ z:Torus2 ∂volume,z≠0:= by
    rw [ae_iff]
    simp
  filter_upwards [H] with z hz
  exact fun he=>hz ((torusRad_eq_zero z).mp he)

lemma weightedQuot_heat_ae (f:TorusL2) (t:ℝ):
    (fun z:Torus2=>weightedQuot f z*weightedHeat t z)=ᵐ[volume] (fun z=>heat2 t z*f z):=by
  filter_upwards [torusRad_ae_nonzero] with z hz
  dsimp[weightedQuot,weightedHeat]
  field_simp [Complex.ofReal_ne_zero.mpr hz]
  ring

lemma cauchy_integral_restrict {f g:Torus2→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume)
    (A:Set Torus2):
    ‖∫ z in A,f z*g z‖≤Real.sqrt (∫ z in A,‖f z‖^2)*Real.sqrt (∫ z in A,‖g z‖^2) := by
  have hF:MemLp f (ENNReal.ofReal (2:ℝ)) ((volume:Measure Torus2).restrict A):=by simpa using hf.mono_measure (Measure.restrict_le_self (s:=A))
  have hG:MemLp g (ENNReal.ofReal (2:ℝ)) ((volume:Measure Torus2).restrict A):=by simpa using hg.mono_measure (Measure.restrict_le_self (s:=A))
  have H:=integral_mul_norm_le_Lp_mul_Lq (E:=ℂ) Real.HolderConjugate.two_two hF hG
  simp only [ENNReal.ofReal_ofNat,Real.rpow_two,←Real.sqrt_eq_rpow] at H
  calc
    _≤∫ z in A,‖f z*g z‖:=norm_integral_le_integral_norm _
    _=∫ z in A,‖f z‖*‖g z‖:=by simp_rw [norm_mul]
    _≤_:=H

def nearNorm (f:TorusL2)(η:ℝ):ℝ:=Real.sqrt (∫ z in {z:Torus2|torusRad z<η},‖weightedQuot f z‖^2)

def totalWeightedNorm (f:TorusL2):ℝ:=Real.sqrt (∫ z:Torus2,‖weightedQuot f z‖^2)

theorem nearNorm_tendsto (f:TorusL2) (hf:ToroidalWeightedRange f):
    Tendsto (nearNorm f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let g(z:Torus2):ℝ:=‖weightedQuot f z‖^2
  have hg:Integrable g:=(memLp_two_iff_integrable_sq_norm hf.1).mp hf
  let A(η:ℝ):Set Torus2:={z|torusRad z<η}
  have hA:∀ η,MeasurableSet (A η):=fun _=>measurableSet_lt torusRad_measurable measurable_const
  let F(η:ℝ):Torus2→ℝ:=(A η).indicator g
  have hF:∀ η,AEStronglyMeasurable (F η) volume := by
    exact fun η=>hg.aestronglyMeasurable.indicator (hA η)
  have hBound:∀ η,∀ z,‖F η z‖≤‖g z‖:=by
    intro η z
    by_cases H:z∈A η <;> simp [F,H]
  have hLim:∀ᵐ z:Torus2 ∂volume,Tendsto (fun η=>F η z) (𝓝[>] 0) (𝓝 0):=by
    filter_upwards [torusRad_ae_nonzero] with z hz
    have hR:0<torusRad z:=lt_of_le_of_ne (torusRad_nonneg _) (Ne.symm hz)
    have H:∀ᶠ η:ℝ in 𝓝[>] 0,η<torusRad z:=nhdsWithin_le_nhds (Iio_mem_nhds hR)
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with η hη
    have hNot:z∉A η:=by change ¬torusRad z<η;exact not_lt.mpr hη.le
    simp [F,hNot]
  have H:=tendsto_integral_filter_of_dominated_convergence (fun z=>‖g z‖)
    (Filter.Eventually.of_forall hF) (Filter.Eventually.of_forall (fun η=>Filter.Eventually.of_forall (hBound η))) hg.norm hLim
  have he:∀ η,(∫ z:Torus2,F η z)=∫ z in A η,g z:=fun η=>integral_indicator (hA η)
  simp_rw [he,integral_zero] at H
  have h:=Real.continuous_sqrt.continuousAt.tendsto.comp H
  simpa [nearNorm,A,g,Function.comp_def] using h

def tailNorm (η t:ℝ):ℝ :=
  Real.sqrt ((128*Real.pi*heatFactor^2)*Real.exp (-η^2/(16*t)))

lemma tailNorm_tendsto {η:ℝ} (hη:0<η):
    Tendsto (tailNorm η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h: Tendsto (fun t:ℝ=>t⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h':Tendsto (fun t:ℝ=>(-η^2/16)*t⁻¹) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hη)) (by norm_num)) h
  have hE:Tendsto (fun t:ℝ=>Real.exp (-η^2/(16*t))) (𝓝[>] 0) (𝓝 0):=by
    convert Real.tendsto_exp_atBot.comp h' using 1
    funext t
    simp only [Function.comp_apply]
    ring_nf
  have H:=tendsto_const_nhds.mul hE (f:=fun _=>128*Real.pi*heatFactor^2)
  simpa [tailNorm,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp H

/-- Actual weighted heat limit for every weighted Fourier range element.
No ℓ¹ assumption on samples. -/
theorem actual_weighted_heat_limit (f:TorusL2) (hf:ToroidalWeightedRange f):
    Tendsto (fun t:ℝ=>∫ z:Torus2,heat2 t z*f z) (𝓝[>] 0) (𝓝 0) := by
  let B:=Real.sqrt (64*Real.pi*heatFactor^2)
  have hB:0≤B:=Real.sqrt_nonneg _
  have hN:0≤totalWeightedNorm f:=Real.sqrt_nonneg _
  apply boundary_limit_of_split hB hN _ (nearNorm_tendsto f hf) (fun η hη=>tailNorm_tendsto hη)
  intro η hη t ht ht1
  let A:Set Torus2:={z|torusRad z<η}
  let D:Set Torus2:={z|η≤torusRad z}
  have hA:MeasurableSet A:=measurableSet_lt torusRad_measurable measurable_const
  have hAC:Aᶜ=D:=by ext z;simp [A,D,not_lt]
  let u:=weightedQuot f
  let v:=weightedHeat t
  have hv:MemLp v 2 volume:=weightedHeat_memLp ht ht1
  have hu:MemLp u 2 volume:=hf
  have hui:Integrable (fun z=>‖u z‖^2):=(memLp_two_iff_integrable_sq_norm hu.1).mp hu
  have hvi:Integrable (fun z=>‖v z‖^2):=(memLp_two_iff_integrable_sq_norm hv.1).mp hv
  have hInt:Integrable (fun z=>u z*v z):=hu.integrable_mul hv
  have hB':Real.sqrt (∫ z in A,‖v z‖^2)≤B := by
    apply Real.sqrt_le_sqrt
    calc
      _≤∫ z:Torus2,‖v z‖^2:=setIntegral_le_integral hvi (Filter.Eventually.of_forall (fun _=>by positivity))
      _≤_:=by simp_rw [v,weightedHeat_norm_sq];exact heat2_weight_integral_bound ht ht1
  have hD':Real.sqrt (∫ z in D,‖v z‖^2)≤tailNorm η t := by
    apply Real.sqrt_le_sqrt
    simp_rw [v,weightedHeat_norm_sq]
    exact heat2_weight_tail_bound ht ht1 hη
  have hU':Real.sqrt (∫ z in D,‖u z‖^2)≤totalWeightedNorm f :=
    Real.sqrt_le_sqrt (setIntegral_le_integral hui (Filter.Eventually.of_forall (fun _=>by positivity)))
  rw [←integral_congr_ae (weightedQuot_heat_ae f t),←integral_add_compl hA hInt,hAC]
  calc
    _≤‖∫ z in A,u z*v z‖+‖∫ z in D,u z*v z‖:=norm_add_le _ _
    _≤nearNorm f η*B+totalWeightedNorm f*tailNorm η t:=
      add_le_add
        ((cauchy_integral_restrict hu hv A).trans (mul_le_mul_of_nonneg_left hB' (Real.sqrt_nonneg _)))
        ((cauchy_integral_restrict hu hv D).trans (mul_le_mul hU' hD' (Real.sqrt_nonneg _) hN))

theorem toroidal_abel_boundary (f:TorusL2) (hf:ToroidalWeightedRange f):
    SatisfiesBoundaryIdentity (fun k=>torusFourier f k) := by
  refine ⟨fun t ht=>abel_torus_summable f ht,?_⟩
  apply (actual_weighted_heat_limit f hf).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  exact (abel_torus_integral f ht).symm

end
end R366
