import R324.ActualCirclePairDensity
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 2200000

def pairRadial (s:ℝ)(w:ℂ)(p:Circle×Circle):ℂ:=
  radialOscillation (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re))

lemma pairRadial_measurable (s:ℝ)(w:ℂ):Measurable (pairRadial s w):=
  radialOscillation_measurable.comp (measurable_const.mul
    (((angularProjection_measurable w).comp measurable_fst).sub ((angularProjection_measurable w).comp measurable_snd)))

theorem actual_pair_radial_square_split {s δ:ℝ}(hs:0<s)(hδ:0<δ)(w:ℂ)(hw:‖w‖=1):
    (∫⁻p,ENNReal.ofReal (‖pairRadial s w p‖^2) ∂circleProb.prod circleProb)≤
      ENNReal.ofReal (2*Real.sqrt (2*δ)+(3/(s*δ))^2):=by
  rw [lintegral_prod_symm _ (((pairRadial_measurable s w).norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  refine (lintegral_mono (g:=fun _:Circle=>ENNReal.ofReal (2*Real.sqrt (2*δ)+(3/(s*δ))^2)) fun y=>?_).trans_eq ?_
  · let A:Set Circle:={z|abs (((z:ℂ)*w).re-((y:ℂ)*w).re)≤δ}
    have hA:MeasurableSet A:=measurableSet_le ((angularProjection_measurable w).sub measurable_const).abs measurable_const
    have hAM:circleProb A≤ENNReal.ofReal (2*Real.sqrt (2*δ)):=actual_circle_pair_small w hw y hδ.le
    have hPoint:∀z:Circle,ENNReal.ofReal (‖pairRadial s w (z,y)‖^2)≤
        A.indicator (fun _=>1:Circle→ℝ≥0∞) z + ENNReal.ofReal ((3/(s*δ))^2):=by
      intro z
      by_cases hz:z∈A
      · rw [Set.indicator_of_mem hz]
        apply le_trans _ le_self_add
        have hn:‖pairRadial s w (z,y)‖≤1:=radialOscillation_uniform _
        exact ENNReal.ofReal_le_one.mpr (by simpa using (pow_le_pow_left₀ (norm_nonneg _) hn 2))
      · rw [Set.indicator_of_not_mem hz,zero_add]
        have hZ:δ < abs (((z:ℂ)*w).re-((y:ℂ)*w).re):=lt_of_not_ge hz
        have hr:=radialOscillation_decay (s*(((z:ℂ)*w).re-((y:ℂ)*w).re))
        rw [abs_mul,abs_of_pos hs] at hr
        have hN:‖pairRadial s w (z,y)‖≤3/(s*δ):=
          (le_div_iff₀ (mul_pos hs hδ)).2 (by
            calc
              _=s*δ*‖pairRadial s w (z,y)‖:=by ring
              _≤s*abs (((z:ℂ)*w).re-((y:ℂ)*w).re)*‖pairRadial s w (z,y)‖:=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ.le hs.le) (norm_nonneg _)
              _≤3:=hr)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hN 2)
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hA),lintegral_indicator hA]
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ,measure_univ,mul_one]
    exact (add_le_add_right hAM _).trans_eq (ENNReal.ofReal_add (by positivity) (sq_nonneg _)).symm
  · simp
theorem actual_pair_radial_square {s:ℝ}(hs:1≤s)(w:ℂ)(hw:‖w‖=1):
    (∫⁻p,ENNReal.ofReal (‖pairRadial s w p‖^2) ∂circleProb.prod circleProb)≤
      ENNReal.ofReal (12*s^(-1/4:ℝ)):=by
  have hs0:0<s:=zero_lt_one.trans_le hs
  let δ:=s^(-1/2:ℝ)
  have hδ:0<δ:=Real.rpow_pos_of_pos hs0 _
  refine (actual_pair_radial_square_split hs0 hδ w hw).trans (ENNReal.ofReal_le_ofReal ?_)
  have hSq:Real.sqrt (2*δ)=Real.sqrt 2*s^(-1/4:ℝ):=by
    rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_eq_rpow]
    have he:Real.sqrt δ=s^(-1/4:ℝ):=by
      unfold δ
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hs0.le]
      congr 1
      ring
    rw [he]
  have hProd:s*δ=s^(1/2:ℝ):=by unfold δ;nth_rw 1 [←Real.rpow_one s];rw [←Real.rpow_add hs0];congr 1;ring
  have hE:(3/(s*δ))^2=9*s^(-1:ℝ):=by
    rw [hProd,div_pow,←Real.rpow_natCast (s^(1/2:ℝ)) 2,←Real.rpow_mul hs0.le,div_eq_mul_inv,←Real.rpow_neg hs0.le]
    congr 2 <;> norm_num
  have hSmall:s^(-1:ℝ)≤s^(-1/4:ℝ):=Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hRoot:2*Real.sqrt 2≤3:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  rw [hSq,hE]
  nlinarith only [mul_le_mul_of_nonneg_right hRoot (Real.rpow_nonneg hs0.le (-1/4)),
    mul_le_mul_of_nonneg_left hSmall (by norm_num:0≤(9:ℝ))]
end
end R324
