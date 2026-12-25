import R136.BVJumpMeasureSupport
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def realStepError {d:ℕ} (u:BVSpace d→ℝ) (a b:ℝ) (x e:BVSpace d) (y:BVSpace d):ℝ:=
  |u y-(if y∈highHalf x e then b else a)|

lemma realStepError_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (a b:ℝ) (x e:BVSpace d):LocallyIntegrable (realStepError u a b x e) volume:=by
  have H:(fun y:BVSpace d=>if y∈highHalf x e then b else a)=fun y=>a+(b-a)*setIndicator (highHalf x e) y:=by
    funext y;unfold setIndicator;by_cases hy:y∈highHalf x e <;> simp [hy]
  have hStep:LocallyIntegrable (fun y:BVSpace d=>if y∈highHalf x e then b else a) volume:=by
    rw [H]
    exact (locallyIntegrable_const a).add ((setIndicator_localIntegrable (measurableSet_highHalf x e)).smul (b-a))
  rw [locallyIntegrable_iff]
  intro K hK
  have hI:= (hu.sub hStep).integrableOn_isCompact hK
  exact hI.abs

lemma realStepError_integral_le {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (a b:ℝ) (x e:BVSpace d) {r γ:ℝ} (hr:0<r) (hγ:0≤γ)
    (hE:posBallAvg (stepError u a b x e) x r≤ENNReal.ofReal γ):
    (∫ y in ball x r,realStepError u a b x e y)≤γ*(volume (ball x r)).toReal:=by
  have H:=mul_le_mul_of_nonneg_right hE (show 0≤volume (ball x r) from zero_le _)
  rw [posAvg_mul_vol _ x hr] at H
  have hI:=localIntegrable_ball (realStepError_local hu a b x e) x r
  have hEq:(∫⁻ y in ball x r,stepError u a b x e y)=ENNReal.ofReal (∫ y in ball x r,realStepError u a b x e y):=
    (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)).symm
  rw [hEq,←ENNReal.ofReal_toReal measure_ball_lt_top.ne,←ENNReal.ofReal_mul hγ] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hγ ENNReal.toReal_nonneg)).mp H

/-- Uniformly accurate two-phase tangents with jump heights at least η
and normals close to a common direction cannot be stacked along that
direction. This is the actual geometric Lipschitz-graph mechanism. -/
theorem jump_graph_pair_one_sided {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (x y e0 e f:BVSpace d) (he:‖e‖=1) (hf:‖f‖=1)
    {κ η:ℝ} (hκ:0<κ) (hκ1:κ≤1) (hη:0<η)
    (hNear:‖e-e0‖≤κ/2)
    (a b c D:ℝ) (hJump:η≤D-c) (hxy:x≠y)
    (hEx:posBallAvg (stepError u a b x e) x (2*dist x y)≤ENNReal.ofReal (η/8*(κ/32)^d))
    (hEy:posBallAvg (stepError u c D y f) y (κ*dist x y/4)≤ENNReal.ofReal (η/8*(κ/32)^d)):
    @inner ℝ _ _ (y-x) e0≤κ*dist x y:=by
  by_contra! H
  let R:=dist x y
  have hR:0<R:=dist_pos.mpr hxy
  let t:=κ*R/4
  have ht:0<t:=div_pos (mul_pos hκ hR) (by norm_num)
  have htR:t≤R/4:=by unfold t;exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hκ1 hR.le) (by norm_num)
  let γ:=η/8*(κ/32)^d
  have hγ:0<γ:=by unfold γ;positivity
  have hInner:@inner ℝ _ _ (y-x) e>κ*R/2:=by
    have hB:=abs_real_inner_le_norm (y-x) (e-e0)
    rw [inner_sub_right,norm_sub_rev,←dist_eq_norm] at hB
    change κ*R<@inner ℝ _ _ (y-x) e0 at H
    have hB':|@inner ℝ _ _ (y-x) e-@inner ℝ _ _ (y-x) e0|≤R*(κ/2):=
      hB.trans (mul_le_mul_of_nonneg_left hNear hR.le)
    linarith [neg_abs_le (@inner ℝ _ _ (y-x) e-@inner ℝ _ _ (y-x) e0)]
  have hB:ball y t⊆ball x (2*R)∩highHalf x e:=by
    intro z hz
    have hD:=dist_triangle z y x
    rw [dist_comm y x] at hD
    have hz':dist z y<t:=hz
    refine ⟨by change dist z x<2*R;linarith,?_⟩
    have H':@inner ℝ _ _ (z-x) e=@inner ℝ _ _ (z-y) e+@inner ℝ _ _ (y-x) e:=by
      rw [show z-x=(z-y)+(y-x) by abel,inner_add_left]
    have hC:=abs_real_inner_le_norm (z-y) e
    rw [he,mul_one,←dist_eq_norm] at hC
    change 0<@inner ℝ _ _ (z-x) e
    rw [H']
    unfold t at hz'
    nlinarith [neg_abs_le (@inner ℝ _ _ (z-y) e),mul_pos hκ hR]
  have hAx:=realStepError_integral_le hu a b x e (mul_pos (by norm_num) hR) hγ.le hEx
  have hAy:=realStepError_integral_le hu c D y f ht hγ.le hEy
  let Q:=if η/2≤|c-b| then ball (y-(t/2)•f) (t/4) else ball (y+(t/2)•f) (t/4)
  have hQm:MeasurableSet Q:=by unfold Q;split_ifs <;> exact measurableSet_ball
  have hQY:Q⊆ball y t:=by
    unfold Q;split_ifs
    · exact (low_subball y f hf ht).trans inter_subset_left
    · exact (high_subball y f hf ht).trans inter_subset_left
  have hQX:Q⊆ball x (2*R):=hQY.trans (hB.trans inter_subset_left)
  have hPt(z:BVSpace d)(hz:z∈Q):η/2≤realStepError u a b x e z+realStepError u c D y f z:=by
    have hzE:z∈highHalf x e:=(hB (hQY hz)).2
    unfold realStepError
    rw [if_pos hzE]
    by_cases hA:η/2≤|c-b|
    · have hzF:z∉highHalf y f:=(low_subball y f hf ht (by simpa [Q,hA] using hz)).2
      rw [if_neg hzF]
      refine hA.trans ?_
      calc
        |c-b|=|(c-u z)+(u z-b)|:=congrArg abs (by ring)
        _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm c];ring)
    · have hD:η/2≤|D-b|:=by
        have H':D-c≤|D-b|+|c-b|:=by
          linarith [le_abs_self (D-b),neg_abs_le (c-b)]
        linarith
      have hzF:z∈highHalf y f:=(high_subball y f hf ht (by simpa [Q,hA] using hz)).2
      rw [if_pos hzF]
      refine hD.trans ?_
      calc
        |D-b|=|(D-u z)+(u z-b)|:=congrArg abs (by ring)
        _≤_:= (abs_add_le _ _).trans_eq (by rw [abs_sub_comm D];ring)
  have hQI:volume Q<⊤:= (measure_mono hQY).trans_lt measure_ball_lt_top
  haveI:IsFiniteMeasure (volume.restrict Q):=⟨by rw [Measure.restrict_apply_univ];exact hQI⟩
  have hIX:=localIntegrable_ball (realStepError_local hu a b x e) x (2*R)
  have hIY:=localIntegrable_ball (realStepError_local hu c D y f) y t
  have hLX:=setIntegral_mono_set hIX (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hQX)
  have hLY:=setIntegral_mono_set hIY (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall hQY)
  have hL:η/2*(volume Q).toReal≤γ*((volume (ball x (2*R))).toReal+(volume (ball y t)).toReal):=by
    have H:=integral_mono_ae (integrable_const (η/2)) ((hIX.mono_set hQX).add (hIY.mono_set hQY))
      ((ae_restrict_mem (μ:=volume) hQm).mono hPt)
    change (∫ _z in Q,η/2)≤∫ z in Q,(realStepError u a b x e+realStepError u c D y f) z at H
    have hQInt:(∫ z in Q,(realStepError u a b x e+realStepError u c D y f) z)=
      (∫ z in Q,realStepError u a b x e z)+∫ z in Q,realStepError u c D y f z:=
      integral_add (hIX.mono_set hQX) (hIY.mono_set hQY)
    rw [hQInt,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ] at H
    change _≤_ at hAx hAy
    change (volume Q).toReal*(η/2)≤_ at H
    change (∫ z in Q,realStepError u a b x e z)≤(∫ z in ball x (2*R),realStepError u a b x e z) at hLX
    change (∫ z in Q,realStepError u c D y f z)≤(∫ z in ball y t,realStepError u c D y f z) at hLY
    nlinarith only [H,hAx,hAy,hLX,hLY]
  let V:ℝ:=(unitVolume d).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hVQ:(volume Q).toReal=(t/4)^d*V:=by
    unfold Q
    split_ifs <;> rw [volume_ball_scale _ (by positivity:t/4>0),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hVX:(volume (ball x (2*R))).toReal=(2*R)^d*V:=by rw [volume_ball_scale x (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hVY:(volume (ball y t)).toReal=t^d*V:=by rw [volume_ball_scale y ht,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  rw [hVQ,hVX,hVY] at hL
  have hVol:t^d*V≤(2*R)^d*V:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (by linarith) _) hV.le
  have H':η/2*((t/4)^d*V)≤2*γ*((2*R)^d*V):=by nlinarith [mul_le_mul_of_nonneg_left hVol hγ.le]
  have hEq':2*γ*((2*R)^d*V)=η/4*((t/4)^d*V):=by
    have HE:(κ/32)*(2*R)=t/4:=by unfold t;ring
    unfold γ
    calc
      _=η/4*(((κ/32)^d*(2*R)^d)*V):=by ring
      _=_:=by rw [←mul_pow,HE]
  rw [hEq'] at H'
  have hPos:0<(t/4)^d*V:=mul_pos (pow_pos (by positivity) _) hV
  nlinarith

end
end R136
