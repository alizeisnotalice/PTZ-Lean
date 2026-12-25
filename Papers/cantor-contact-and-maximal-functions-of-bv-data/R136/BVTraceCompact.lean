import R136.BVLevelLimit
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma levelShapeFun_low_mass {d:ℕ} (m:LevelShape d) (hm:m≠.one)
    {s:ℝ} (hs:0<s):
    (volume (ball (0:BVSpace d) s)).toReal - (∫ y in ball (0:BVSpace d) s,levelShapeFun m y)>0:=by
  have hV:0<(volume (ball (0:BVSpace d) s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  cases m with
  | zero=>simpa [levelShapeFun] using hV
  | one=>exact (hm rfl).elim
  | half e he=>
    let A:=ball ((0:BVSpace d)-(s/2)•e) (s/4)
    have hA:A⊆ball (0:BVSpace d) s∩(highHalf 0 e)ᶜ:=low_subball 0 e he hs
    have hV':0<(volume A).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity:s/4>0)).ne' measure_ball_lt_top.ne
    have hI:Integrable (fun y:BVSpace d=>1-setIndicator (highHalf 0 e) y) (volume.restrict (ball 0 s)):=
      (localIntegrable_ball ((locallyIntegrable_const (1:ℝ)).sub (setIndicator_localIntegrable (measurableSet_highHalf 0 e))) 0 s)
    have hInt: (volume A).toReal ≤ ∫ y in ball (0:BVSpace d) s,(1-setIndicator (highHalf 0 e) y):=by
      have hB:(∫ y in A,(1-setIndicator (highHalf 0 e) y))=(volume A).toReal:=by
        have H:(∫ y in A,(1:ℝ))=(volume A).toReal:=by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
        rw [←H]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=A) measurableSet_ball] with y hy
        rw [show setIndicator (highHalf 0 e) y=0 from indicator_of_notMem (hA hy).2 _,sub_zero]
      rw [←hB]
      exact setIntegral_mono_set hI (Eventually.of_forall fun y=>sub_nonneg.mpr (setIndicator_bounds _ y).2)
        (Eventually.of_forall fun y hy=>(hA hy).1)
    have H:(∫ y in ball (0:BVSpace d) s,(1-setIndicator (highHalf 0 e) y))=
      (volume (ball (0:BVSpace d) s)).toReal-(∫ y in ball (0:BVSpace d) s,setIndicator (highHalf 0 e) y):=by
      rw [integral_sub (integrableOn_const (C:=(1:ℝ)) (hs:=measure_ball_lt_top.ne)) (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 s),
        integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
    rw [H] at hInt
    exact hV'.trans_le hInt

lemma normalizedBV_mass_bound {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x:BVSpace (n+1)) {r s C:ℝ} (hr:0<r) (hs:0<s) (hC:0<C)
    (hM:G.mass (ball x (r*s))≤ENNReal.ofReal C*(ENNReal.ofReal (r*s))^n):
    (rescalePolarGradient hu G x hr zero_lt_one 0).mass (ball 0 s)≤ENNReal.ofReal (C*s^n):=by
  rw [rescalePolarGradient_mass hu G x hr zero_lt_one 0 measurableSet_ball,rescaleHomeo_ball_image x 0 hr s,
    rescaleHomeo_apply,smul_zero,add_zero,mul_one]
  refine (mul_le_mul_left' hM _).trans ?_
  rw [←ENNReal.ofReal_pow (mul_nonneg hr.le hs.le),←ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  rw [pow_succ,mul_pow]
  field_simp [hr.ne']
  ring

lemma normalizedBV_osc_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {s R N:ℝ} (hs:0<s) (hR:s<R) (hN:0≤N)
    (hM:G.mass (ball 0 R)≤ENNReal.ofReal N):
    (∫ y in ball (0:BVSpace d) s,|u y-realBallMean u 0 s|)≤(2:ℝ)^d*(2*s)*N:=by
  have H:=bv_poincare_ball hu G 0 hs hR
  have H':(∫⁻ y in ball (0:BVSpace d) s,ENNReal.ofReal |u y-realBallMean u 0 s|)≤
    ENNReal.ofReal ((2:ℝ)^d*(2*s)*N):=by
    refine H.trans ?_
    have HH:=mul_le_mul_left' hM ((2:ℝ≥0∞)^d*ENNReal.ofReal (2*s))
    refine HH.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity:(0:ℝ)≤2^d*(2*s)),ENNReal.ofReal_mul (by positivity:(0:ℝ)≤2^d),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  have hI:IntegrableOn (fun y=>|u y-realBallMean u 0 s|) (ball (0:BVSpace d) s) volume:=
    ((localIntegrable_ball hu 0 s).sub (integrableOn_const (C:=realBallMean u 0 s) (hs:=measure_ball_lt_top.ne))).abs
  have H2:=ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)
  rw [←H2] at H'
  exact ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp H'

lemma mean_integral_bound_from_low_fraction {d:ℕ} {v:BVSpace d→ℝ}
    (hv:LocallyIntegrable v volume) (hn:∀ y,0≤v y) {s t δ O:ℝ}
    (hs:0<s) (hδ:0<δ)
    (hLow: (volume (ball (0:BVSpace d) s)).toReal - (∫ y in ball (0:BVSpace d) s,superlevelIndicator v t y)≥δ)
    (hOsc:(∫ y in ball (0:BVSpace d) s,|v y-realBallMean v 0 s|)≤O):
    (∫ y in ball (0:BVSpace d) s,‖v y‖)≤
      ((max 0 t*(volume (ball (0:BVSpace d) s)).toReal+O)/δ)*(volume (ball (0:BVSpace d) s)).toReal:=by
  let μ:=volume.restrict (ball (0:BVSpace d) s)
  let V:ℝ:=(volume (ball (0:BVSpace d) s)).toReal
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  let p:=realBallMean v 0 s
  have hp:0≤p:=mul_nonneg (inv_nonneg.mpr hV.le) (integral_nonneg hn)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable v μ:=localIntegrable_ball hv 0 s
  have hE:Integrable (superlevelIndicator v t) μ:=localIntegrable_ball (superlevelIndicator_locallyIntegrable hv t) 0 s
  have hAbs:Integrable (fun y=>|v y-p|) μ:=(hI.sub (integrable_const p)).abs
  have hPt(y:BVSpace d):p ≤ max 0 t+|v y-p|+p*superlevelIndicator v t y:=by
    by_cases hy:t<v y
    · rw [show superlevelIndicator v t y=1 from if_pos hy,mul_one]
      linarith [le_max_left 0 t,abs_nonneg (v y-p)]
    · rw [show superlevelIndicator v t y=0 from if_neg hy,mul_zero,add_zero]
      linarith [le_of_not_gt hy,le_max_right 0 t,neg_abs_le (v y-p)]
  have HI:=integral_mono (integrable_const p) (((integrable_const (max 0 t)).add hAbs).add (hE.const_mul p)) hPt
  have HA:(∫ y,((fun _ :BVSpace d=>max 0 t)+(fun y:BVSpace d=>|v y-p|)) y ∂μ)=
      (∫ _y,max 0 t ∂μ)+∫ y,|v y-p| ∂μ:=integral_add (integrable_const _) hAbs
  have HB:(∫ y,(((fun _ :BVSpace d=>max 0 t)+(fun y:BVSpace d=>|v y-p|))+(fun y=>p*superlevelIndicator v t y)) y ∂μ)=
      (∫ y,((fun _ :BVSpace d=>max 0 t)+(fun y=>|v y-p|)) y ∂μ)+∫ y,p*superlevelIndicator v t y ∂μ:=
    integral_add ((integrable_const _).add hAbs) (hE.const_mul p)
  rw [HB,HA,integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul] at HI
  have hVeq:μ.real univ=V:=by unfold μ V;rw [Measure.real_def,Measure.restrict_apply_univ]
  rw [hVeq] at HI
  change V*p ≤ V*max 0 t+(∫ y,|v y-p| ∂μ)+p*(∫ y,superlevelIndicator v t y ∂μ) at HI
  have hBound:p ≤ (max 0 t*V+O)/δ:=by
    apply (le_div_iff₀ hδ).mpr
    have H:=mul_le_mul_of_nonneg_left hLow hp
    change p*δ≤p*(V-(∫ y,superlevelIndicator v t y ∂μ)) at H
    change (∫ y,|v y-p| ∂μ)≤O at hOsc
    linarith
  simp_rw [Real.norm_of_nonneg (hn _)]
  have hpI:p*V=(∫ y,v y ∂μ):=by
    unfold p realBallMean
    change V⁻¹*(∫ y,v y ∂μ)*V=_
    field_simp [hV.ne']
  change (∫ y,v y ∂μ)≤_
  rw [←hpI]
  exact mul_le_mul_of_nonneg_right hBound hV.le

end
end R136
