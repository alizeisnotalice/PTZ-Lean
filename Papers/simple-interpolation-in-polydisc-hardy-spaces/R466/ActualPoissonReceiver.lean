import R466.ActualSubmean
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def circleOneMax (f:Torus1→ℝ≥0∞):Torus1→ℝ≥0∞:=
  countableBallMax volume denseBallCenter denseBallRadius f

theorem poisson_scaled_kernel_bound (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (θ ξ:Torus1)
    (hθ:w=(↑‖w‖:ℂ)*circlePoint θ):
    poissonKernel R w ξ≤8*(1-‖w‖/R)/(1-‖w‖/R+dist ξ θ)^2 :=by
  let v:ℂ:=w/(↑R:ℂ)
  have hnorm:‖v‖=‖w‖/R:=by unfold v;rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hv:‖v‖<1:=by rw [hnorm];exact (div_lt_one hR).mpr hw
  have hvθ:v=(↑‖v‖:ℂ)*circlePoint θ:=by
    rw [hnorm,Complex.ofReal_div]
    unfold v
    rw [hθ]
    have hn:‖(↑‖w‖:ℂ)*circlePoint θ‖=‖w‖:=by
      rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w)]
    rw [hn,div_mul_eq_mul_div]
  have Hden: (1-‖v‖+dist ξ θ)/2≤‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖:=by
    have H:=hardy_denominator v hv θ ξ hvθ
    have He:‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖=‖1-(starRingEnd ℂ) v*circlePoint ξ‖:=by
      rw [←Complex.norm_conj (1-v*(starRingEnd ℂ) (circlePoint ξ)),map_sub,map_one,map_mul,Complex.conj_conj]
    rwa [He]
  rw [poissonKernel_formula R hR w hw ξ]
  change (1-(‖w‖/R)^2)/‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2≤_
  rw [hnorm] at Hden
  let h:=1-‖w‖/R
  have hh:0<h:=sub_pos.mpr ((div_lt_one hR).mpr hw)
  have hD:0<‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖:=by linarith [dist_nonneg (x:=ξ) (y:=θ)]
  have hsq:0<(h+dist ξ θ)^2:=by have H:0<h+dist ξ θ:=add_pos_of_pos_of_nonneg hh dist_nonneg;positivity
  have Hsq:((h+dist ξ θ)/2)^2≤‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2:=
    (sq_le_sq₀ (by unfold h;linarith [dist_nonneg (x:=ξ) (y:=θ)]) (norm_nonneg _)).mpr Hden
  have hnum:1-(‖w‖/R)^2≤2*h:=by unfold h;nlinarith
  calc
    _≤(2*h)/‖1-v*(starRingEnd ℂ) (circlePoint ξ)‖^2:=div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _≤(2*h)/((h+dist ξ θ)/2)^2:=div_le_div_of_nonneg_left (by positivity) (by positivity) Hsq
    _=_:=by
      unfold h
      field_simp [show 1-‖w‖/R+dist ξ θ≠0 by change h+dist ξ θ≠0;exact ne_of_gt (add_pos_of_pos_of_nonneg hh dist_nonneg)]
      ring

/-- Actual one-axis Poisson average dominated at any receiver within M times
the true scaled height. All radii and angular locations are permitted. -/
theorem circle_poisson_receiver_bound (f:Torus1→ℝ≥0∞) (hf:Measurable f)
    (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (θ y:Torus1)
    (hθ:w=(↑‖w‖:ℂ)*circlePoint θ) (M:ℝ) (hM:1≤M)
    (hy:dist y θ≤M*(1-‖w‖/R)):
    (∫⁻ ξ,ENNReal.ofReal (poissonKernel R w ξ)*f ξ)≤ENNReal.ofReal (2048*M)*circleOneMax f y:=by
  let h:=1-‖w‖/R
  have hh:0<h:=sub_pos.mpr ((div_lt_one hR).mpr hw)
  have hMp:0<M:=lt_of_lt_of_le (by norm_num) hM
  let Q:ℕ→Set Torus1:=fun k=>closedBall θ (M*(2:ℝ)^k*h)
  let B:ℝ≥0∞:=ENNReal.ofReal (32/h)
  let ρ:ℝ≥0∞:=4⁻¹
  let V:ℝ≥0∞:=ENNReal.ofReal (2*M*h)
  let U:ℕ→Torus1→ℝ≥0∞:=fun k=>(Q k).indicator (fun _=>B*ρ^k)
  have hpoint:∀ ξ:Torus1,ENNReal.ofReal (poissonKernel R w ξ)≤∑' k,U k ξ:=by
    intro ξ
    have hex:∃ k:ℕ,dist ξ θ≤M*(2:ℝ)^k*h:=by
      obtain ⟨k,hk⟩:=((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (dist ξ θ/(M*h))).exists
      use k
      have H:dist ξ θ≤(2:ℝ)^k*(M*h):=(div_le_iff₀ (mul_pos hMp hh)).mp hk
      linarith
    let k:=Nat.find hex
    have hk:ξ∈Q k:=Nat.find_spec hex
    have Hk:ENNReal.ofReal (poissonKernel R w ξ)≤B*ρ^k:=by
      have H:=poisson_scaled_kernel_bound R hR w hw θ ξ hθ
      have hden:0<h+dist ξ θ:=add_pos_of_pos_of_nonneg hh dist_nonneg
      by_cases hk0:k=0
      · rw [hk0,pow_zero,mul_one]
        unfold B
        apply ENNReal.ofReal_le_ofReal
        calc
          _≤8*h/(h+dist ξ θ)^2:=H
          _≤8*h/h^2:=div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hh)
            ((sq_le_sq₀ hh.le hden.le).mpr (by linarith [dist_nonneg (x:=ξ) (y:=θ)]))
          _≤32/h:=by
            rw [show 8*h/h^2=8/h by field_simp [hh.ne'];ring]
            exact div_le_div_of_nonneg_right (by norm_num) hh.le
      · have hk':¬dist ξ θ≤M*(2:ℝ)^(k-1)*h:=Nat.find_min hex (by omega)
        have hklo:(2:ℝ)^(k-1)*h<dist ξ θ:=by
          have H':(2:ℝ)^(k-1)*h≤M*(2:ℝ)^(k-1)*h:=by
            have H':0≤(2:ℝ)^(k-1)*h:=by positivity
            linarith [mul_le_mul_of_nonneg_right hM H']
          exact H'.trans_lt (lt_of_not_ge hk')
        have hd':0<(2:ℝ)^(k-1)*h:=by positivity
        have Hsq:((2:ℝ)^(k-1)*h)^2≤(h+dist ξ θ)^2:=
          (sq_le_sq₀ hd'.le hden.le).mpr (by linarith)
        have hE:B*ρ^k=ENNReal.ofReal ((32/h)*((1/4:ℝ)^k)):=by
          unfold B ρ
          rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
          rw [show ENNReal.ofReal (1/4:ℝ)=(4:ℝ≥0∞)⁻¹ by rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num]
        rw [hE]
        apply ENNReal.ofReal_le_ofReal
        calc
          _≤8*h/(h+dist ξ θ)^2:=H
          _≤8*h/((2:ℝ)^(k-1)*h)^2:=div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hd') Hsq
          _=(32/h)*((1/4:ℝ)^k):=by
            have hk1:k=(k-1)+1:=by omega
            conv_rhs=>rw [hk1,pow_succ]
            rw [mul_pow,←pow_mul, mul_comm (k-1),pow_mul]
            norm_num
            rw [one_div_pow]
            field_simp [hh.ne',show (4:ℝ)^(k-1)≠0 by positivity]
            ring
    have H:=ENNReal.le_tsum (f:=fun j=>U j ξ) k
    change U k ξ≤_ at H
    rw [show U k ξ=B*ρ^k from indicator_of_mem hk _] at H
    exact Hk.trans H
  have hQvol:∀ k,volume (Q k)≤V*(2:ℝ≥0∞)^k:=by
    intro k
    unfold Q V
    rw [circle_volume]
    apply (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq
    rw [show 2*(M*(2:ℝ)^k*h)=(2*M*h)*(2:ℝ)^k by ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
    norm_num
  have hQy:∀ k,y∈Q k:=by
    intro k
    change dist y θ≤M*(2:ℝ)^k*h
    have H:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
    have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg hMp.le hh.le)
    change dist y θ≤M*h at hy
    nlinarith
  have hQbound:∀ k,(∫⁻ ξ in Q k,f ξ)≤(16*(V*(2:ℝ≥0∞)^k))*circleOneMax f y:=by
    intro k
    have H:=arbitrary_ball_integral_bound volume 4 circle_volume_doubling circle_ball_pos circle_ball_finite
      f θ y (M*(2:ℝ)^k*h) (by positivity) (hQy k)
    have H':(∫⁻ ξ in Q k,f ξ)≤(16*volume (Q k))*circleOneMax f y:=by
      change _≤(16*volume (closedBall θ (M*(2:ℝ)^k*h)))*countableBallMax volume denseBallCenter denseBallRadius f y
      simpa [show (4:ℝ≥0∞)^2=16 by norm_num] using H
    exact H'.trans (mul_le_mul_right' (mul_le_mul_left' (hQvol k) _) _)
  calc
    _≤∫⁻ ξ,(∑' k,U k ξ)*f ξ:=lintegral_mono (fun ξ=>mul_le_mul_right' (hpoint ξ) _)
    _=∑' k,∫⁻ ξ,U k ξ*f ξ:=by
      simp_rw [←ENNReal.tsum_mul_right]
      rw [lintegral_tsum (fun k=>((measurable_const.indicator measurableSet_closedBall).mul hf).aemeasurable)]
    _≤∑' k,(B*ρ^k)*(16*(V*(2:ℝ≥0∞)^k))*circleOneMax f y:=by
      apply ENNReal.tsum_le_tsum
      intro k
      have hE:∀ ξ,U k ξ*f ξ=(Q k).indicator (fun ξ=>B*ρ^k*f ξ) ξ:=by
        intro ξ
        by_cases H:ξ∈Q k <;> simp [U,H]
      simp only [hE]
      rw [lintegral_indicator measurableSet_closedBall,lintegral_const_mul _ hf]
      exact (mul_le_mul_left' (hQbound k) _).trans_eq (by ac_rfl)
    _=(B*16*V)*circleOneMax f y*∑' k,(ρ*2)^k:=by
      rw [←ENNReal.tsum_mul_left]
      congr 1
      funext k
      rw [mul_pow];ac_rfl
    _=_:=by
      have hρE:ρ=ENNReal.ofReal (1/4:ℝ):=by unfold ρ;rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
      have hρ2:ρ*2=ENNReal.ofReal (1/2:ℝ):=by
        rw [hρE,show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
        norm_num
      have hgeo:(1-ENNReal.ofReal (1/2:ℝ))⁻¹=2:=by
        rw [←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by norm_num),show (1:ℝ)-1/2=(2:ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [ENNReal.tsum_geometric,hρ2,hgeo]
      have hBV:B*V=ENNReal.ofReal (64*M):=by
        unfold B V
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hh.ne']
        ring
      rw [show B*16*V*circleOneMax f y*2=(B*V)*32*circleOneMax f y by rw [show (32:ℝ≥0∞)=2*16 by norm_num];ac_rfl,hBV,
        show (32:ℝ≥0∞)=ENNReal.ofReal 32 by norm_num,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
end
end R466
