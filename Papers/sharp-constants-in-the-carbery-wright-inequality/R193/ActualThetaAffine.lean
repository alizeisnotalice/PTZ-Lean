import R193.ActualThetaLaw
namespace R193
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2600000

def thetaInterior (θ t:ℝ):Prop:=0<t ∧ (θ=0 ∨ t<1/θ)

lemma thetaSurv_cond_mul {θ t y:ℝ} (hθ:0≤θ) (ht:thetaInterior θ t) (hy:0≤y):
    thetaSurv θ (t+(1-θ*t)*y)=thetaSurv θ t*thetaSurv θ y:=by
  have ht0:=ht.1
  have hc:0<1-θ*t:=by
    rcases ht.2 with h0|hB
    · simp [h0]
    · by_cases h0:θ=0
      · simp [h0]
      · have h:=mul_lt_mul_of_pos_left hB (lt_of_le_of_ne hθ (Ne.symm h0))
        simp [h0] at h
        linarith
  have htw:0<t+(1-θ*t)*y:=lt_of_lt_of_le ht0 (le_add_of_nonneg_right (mul_nonneg hc.le hy))
  by_cases hy0:y=0
  · simp [hy0,thetaSurv,mul_zero]
  have hy':0<y:=lt_of_le_of_ne hy (Ne.symm hy0)
  unfold thetaSurv
  simp only [if_neg (not_le.mpr ht0),if_neg (not_le.mpr htw),if_neg (not_le.mpr hy')]
  by_cases h0:θ=0
  · simp only [h0, if_true, zero_mul, sub_zero, one_mul, ←Real.exp_add]
    congr 1 <;> ring
  · simp only [if_neg h0,max_eq_right hc.le]
    have he : max 0 ((1-θ*t)*(1-θ*y)) = (1-θ*t)*max 0 (1-θ*y) := by
      rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
    rw [show 1-θ*(t+(1-θ*t)*y)=(1-θ*t)*(1-θ*y) by ring,he,Real.mul_rpow hc.le (le_max_left _ _)]

lemma theta_conditional_law {θ t:ℝ} (hθ:0≤θ) (ht:thetaInterior θ t):
    Measure.map (fun w=>(w-t)/(1-θ*t)) ((modelMeasure θ).restrict (Ioi t))=
      (modelMeasure θ) (Ioi t) • modelMeasure θ:=by
  have hc:0<1-θ*t:=by
    rcases ht.2 with h0|hB
    · simp [h0]
    · by_cases h0:θ=0
      · simp [h0]
      · have h:=mul_lt_mul_of_pos_left hB (lt_of_le_of_ne hθ (Ne.symm h0))
        simp [h0] at h
        linarith
  apply Actual.conditional_affine_law (modelMeasure θ) (modelMeasure_supported hθ) hc
  intro y hy
  simp_rw [modelMeasure_survival θ hθ]
  exact thetaSurv_cond_mul hθ ht hy

lemma thetaCDF_ratio_limit (θ:ℝ) (hθ:0≤θ):
    Tendsto (fun t=>(1-thetaSurv θ t)/t) (𝓝[>] 0) (𝓝 1):=by
  by_cases h0:θ=0
  · subst θ
    simpa [thetaSurv,expSurv] using exp_sublevel_ratio_tendsto_one
  have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
  let f:ℝ→ℝ:=fun t=>1-(1-θ*t)^(1/θ)
  have hD:HasDerivAt f 1 0:=by
    have hlin:HasDerivAt (fun t:ℝ=>1-θ*t) (-θ) 0:=by
      simpa using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub ((hasDerivAt_id (0:ℝ)).const_mul θ)
    have H:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hlin.rpow_const (p:=1/θ) (Or.inl (by norm_num)))
    convert H using 1
    simp [h0]
  have hl:=hD.tendsto_slope_zero_right
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (one_div_pos.mpr hp))] with t ht htc
  have hbase:0<1-θ*t:=by have h:=mul_lt_mul_of_pos_left htc hp;simpa [h0] using sub_pos.mpr h
  have ht':0<t:=ht
  simp [thetaSurv,not_le.mpr ht',h0,max_eq_right hbase.le,f,smul_eq_mul,div_eq_inv_mul]

lemma thetaSurv_clockTime {θ b:ℝ} (hθ:0≤θ) (hb:0<b):
    thetaSurv θ (1/(b+θ))=Actual.clockS θ b:=by
  have hbt:0<b+θ:=by linarith
  unfold thetaSurv Actual.clockS
  rw [if_neg (not_le.mpr (one_div_pos.mpr hbt))]
  by_cases h0:θ=0
  · simp [h0,neg_div]
  · rw [if_neg h0,if_neg h0,show 1-θ*(1/(b+θ))=b/(b+θ) by field_simp <;> ring,max_eq_right (div_nonneg hb.le hbt.le)]

lemma theta_clockP_limits (θ:ℝ) (hθ:0≤θ):
    Tendsto (Actual.clockP θ) atTop (𝓝 0) ∧
      Tendsto (fun b=>b*Actual.clockP θ b) atTop (𝓝 1):=by
  apply Actual.clockP_limits_of_cdf_ratio (F:=fun t=>1-thetaSurv θ t) (thetaCDF_ratio_limit θ hθ)
  intro b hb
  rw [Actual.clockP,thetaSurv_clockTime hθ hb]

lemma modelMeasure_affine_envelope_clock {θ r t:ℝ} (hθ:0≤θ) (ht:thetaInterior θ t) (hr:0<r):
    ((modelMeasure θ).real (Iic t))^r*(∫ w,(envelope 1 t w)^r ∂modelMeasure θ)=
      Actual.clockM (modelMeasure θ) θ r (1/t-θ):=by
  let b:=1/t-θ
  have hb:0<b:=by
    rcases ht.2 with h0|hB
    · simp [b,h0,ht.1]
    · have hh := (one_div_lt_one_div_of_lt ht.1 hB)
      simp at hh
      exact sub_pos.mpr (by simpa [one_div] using hh)
  have htime:t=1/(b+θ):=by
    rw [show b+θ=1/t by unfold b;ring]
    simp
  apply Actual.affine_envelope_clock (modelMeasure θ) hb hr ht.1 hθ htime
    (modelMeasure_supported hθ) (modelMeasure_positive_moments hθ r hr)
  · rw [modelMeasure_survival θ hθ,htime,thetaSurv_clockTime hθ hb]
  · exact theta_conditional_law hθ ht

theorem modelMeasure_affine_upper {θ r t:ℝ} (hθ:0≤θ) (hθ1:θ≤1)
    (ht:thetaInterior θ t) (hr:0<r):
    ((modelMeasure θ).real (Iic t))^r*(∫ w,(envelope 1 t w)^r ∂modelMeasure θ)≤
      max 1 ((2:ℝ)^r*(∫ w,w^r ∂modelMeasure θ)):=by
  rw [modelMeasure_affine_envelope_clock hθ ht hr]
  have hb:0<1/t-θ:=by
    rcases ht.2 with h0|hB
    · simpa [h0] using one_div_pos.mpr ht.1
    · have hh:=one_div_lt_one_div_of_lt ht.1 hB
      simp at hh
      exact sub_pos.mpr (by simpa [one_div] using hh)
  obtain ⟨hp,hbp⟩:=theta_clockP_limits θ hθ
  exact Actual.clockM_upper (modelMeasure θ) (modelMeasure_supported hθ)
    (modelMeasure_positive_moments hθ) hθ hθ1 hr (fun b hb=>modelMeasure_stein hθ hθ1 hb hr) hp hbp hb

def affineModelMoment (θ r t:ℝ):ℝ:=
  ((modelMeasure θ).real (Iic t))^r*(∫ w,(envelope 1 t w)^r ∂modelMeasure θ)

/-- Proposition 4.1, for every real θ in [0,1], including noninteger
positive reciprocal parameters. Genuine probability and true integrals. -/
theorem actual_proposition_4_1 {θ r:ℝ} (hθ:0≤θ) (hθ1:θ≤1) (hr:0<r):
    (⨆ t:{t:ℝ // thetaInterior θ t},affineModelMoment θ r t.1)=
      max 1 ((2:ℝ)^r*(∫ w,w^r ∂modelMeasure θ)):=by
  have htime (b:ℝ) (hb:0<b):thetaInterior θ (1/(b+θ)):=by
    have hbt:0<b+θ:=by linarith
    refine ⟨one_div_pos.mpr hbt,?_⟩
    by_cases h0:θ=0
    · exact Or.inl h0
    · exact Or.inr (one_div_lt_one_div_of_lt (lt_of_le_of_ne hθ (Ne.symm h0)) (by linarith))
  letI:Nonempty {t:ℝ // thetaInterior θ t}:=⟨⟨1/(1+θ),htime 1 one_pos⟩⟩
  have hB:BddAbove (range fun t:{t:ℝ // thetaInterior θ t}=>affineModelMoment θ r t.1):=
    ⟨_,by rintro _ ⟨t,rfl⟩;exact modelMeasure_affine_upper hθ hθ1 t.2 hr⟩
  have hle (b:ℝ) (hb:0<b):Actual.clockM (modelMeasure θ) θ r b≤
      ⨆ t:{t:ℝ // thetaInterior θ t},affineModelMoment θ r t.1:=by
    have h:=le_ciSup hB ⟨1/(b+θ),htime b hb⟩
    unfold affineModelMoment at h
    rw [modelMeasure_affine_envelope_clock hθ (htime b hb) hr,
      show 1/(1/(b+θ))-θ=b by field_simp [show b+θ≠0 by positivity] <;> ring] at h
    exact h
  refine le_antisymm (ciSup_le fun t=>modelMeasure_affine_upper hθ hθ1 t.2 hr) (max_le ?_ ?_)
  · apply le_of_tendsto (Actual.clockM_zero_limit (modelMeasure θ) (modelMeasure_supported hθ) hθ hr
      (modelMeasure_positive_moments hθ r hr))
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact hle b hb
  · obtain ⟨hp,hbp⟩:=theta_clockP_limits θ hθ
    apply le_of_tendsto (Actual.clockM_top_limit (modelMeasure θ) (modelMeasure_supported hθ) hθ hr
      (modelMeasure_positive_moments hθ r hr) hp hbp)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact hle b hb

end
end R193
