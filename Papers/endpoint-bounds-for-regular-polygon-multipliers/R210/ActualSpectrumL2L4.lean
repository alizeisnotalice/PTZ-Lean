import R210.ActualUpperComplete
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

lemma packetConv_L2_bound (s:Spectrum) (f:L2) (x:Plane):
    ‖packetConv s f x‖≤‖s.l2‖*‖f‖:=by
  have hP:MeasurePreserving (fun y:Plane=>x-y) volume volume:=by
    simpa [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left (volume:Measure Plane) x).comp (Measure.measurePreserving_neg (volume:Measure Plane))
  have hS:MemLp (fun y=>s.inverse (x-y)) 2 volume:=s.inverse_mem2.comp_measurePreserving hP
  have hf:=Lp.memLp f
  have H:‖packetConv s f x‖≤∫ y,‖s.inverse (x-y)‖*‖f y‖:=by
    unfold packetConv
    simpa [norm_mul] using norm_integral_le_integral_norm (μ:=(volume:Measure Plane)) (fun y=>s.inverse (x-y)*f y)
  have H2:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun y=>s.inverse (x-y)) (ENNReal.ofReal (2:ℝ)) volume from by simpa using hS)
    (show MemLp (⇑f) (ENNReal.ofReal (2:ℝ)) volume from by simpa using hf)
  norm_num [Real.rpow_natCast,←Real.sqrt_eq_rpow] at H2
  have HE:(∫ y,‖s.inverse (x-y)‖^2)=(∫ y,‖s.inverse y‖^2):=
    integral_sub_left_eq_self (fun y=>‖s.inverse y‖^2) volume x
  have HE':(∫ y,‖s.inverse y‖^2)=‖s.l2‖^2:=by
    rw [l2_energy]
    exact integral_congr_ae (by filter_upwards [s.inverse_ae] with y hy;rw [hy])
  rw [HE,HE',←l2_energy,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)] at H2
  exact H.trans H2

lemma spectrum_T_mem4 (s:Spectrum) (f:L2):MemLp (T s.symbol f) 4 volume:=by
  have H:=packetConv_ae s (Lp.memLp f)
  rw [Lp.toLp_coeFn f (Lp.memLp f)] at H
  have Hp:=bandlimited_Lp4 ((Lp.memLp (T s.symbol f)).ae_eq H.symm) (packetConv_L2_bound s f)
  exact Hp.ae_eq H

theorem spectrum_T_L2L4_bound (s:Spectrum):
    ∃ C:ℝ,0≤C∧∀ f:L2,eLpNorm (T s.symbol f) 4 volume≤ENNReal.ofReal (C*‖f‖):=by
  obtain ⟨B,hB⟩:=s.bound
  have hB0:0≤B:=(norm_nonneg (s (0:Plane))).trans (hB _)
  let C:=Real.sqrt (‖s.l2‖*B)
  refine ⟨C,Real.sqrt_nonneg _,?_⟩
  intro f
  have hT:=spectrum_T_mem4 s f
  have Hae:=packetConv_ae s (Lp.memLp f)
  rw [Lp.toLp_coeFn f (Lp.memLp f)] at Hae
  have HTop:∀ᵐ x ∂(volume:Measure Plane),‖T s.symbol f x‖≤‖s.l2‖*‖f‖:=Hae.mono fun x hx=>by rw [←hx];exact packetConv_L2_bound s f x
  have H2:=T_norm_le s.symbol (fun x=>hB x) f
  have hI:(∫ x,‖T s.symbol f x‖^4)≤(‖s.l2‖*‖f‖)^2*‖T s.symbol f‖^2:=by
    rw [l2_energy,←integral_const_mul]
    apply integral_mono_ae (square_norm_integrable hT) ((l2_energy_integrable (T s.symbol f)).const_mul _)
    filter_upwards [HTop] with x hx
    change ‖T s.symbol f x‖^4≤(‖s.l2‖*‖f‖)^2*‖T s.symbol f x‖^2
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg ‖T s.symbol f x‖)]
  have H4:(∫ x,‖T s.symbol f x‖^4)≤(C*‖f‖)^4:=by
    refine hI.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) H2 2) (sq_nonneg _)).trans_eq ?_)
    have HC:C^4=(‖s.l2‖*B)^2:=by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul]
      unfold C
      rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) hB0)]
    rw [mul_pow C ‖f‖ 4,HC]
    ring
  apply le_of_not_gt
  intro hn
  have HH:=ENNReal.rpow_lt_rpow hn (by norm_num:0<(4:ℝ))
  norm_num [ENNReal.rpow_natCast] at HH
  rw [←ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),eLpNorm_pow4_integral hT] at HH
  exact (not_le.mpr HH) (ENNReal.ofReal_le_ofReal H4)

theorem spectrum_T_L2L4_tendsto (s:Spectrum) (f:ℕ→L2) (g:L2)
    (hfg:Tendsto f atTop (𝓝 g)):
    Tendsto (fun n=>eLpNorm (⇑(T s.symbol (f n))-⇑(T s.symbol g)) 4 volume) atTop (𝓝 0):=by
  obtain ⟨C,hC,H⟩:=spectrum_T_L2L4_bound s
  have Hlim:Tendsto (fun n=>ENNReal.ofReal (C*‖f n-g‖)) atTop (𝓝 0):=by
    have H0:= (tendsto_iff_norm_sub_tendsto_zero.mp hfg)
    have H1:Tendsto (fun n=>C*‖f n-g‖) atTop (𝓝 (C*0)):=tendsto_const_nhds.mul H0
    simpa using (ENNReal.continuous_ofReal.tendsto _).comp H1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Hlim (fun _=>zero_le _) ?_
  intro n
  have Hae:⇑(T s.symbol (f n))-⇑(T s.symbol g)=ᵐ[volume] T s.symbol (f n-g):=by
    have H':T s.symbol (f n-g)=T s.symbol (f n)-T s.symbol g:=(TLinear s.symbol).map_sub _ _
    rw [H']
    exact (Lp.coeFn_sub _ _).symm
  change eLpNorm (⇑(T s.symbol (f n))-⇑(T s.symbol g)) 4 volume≤_
  rw [eLpNorm_congr_ae Hae]
  exact H _

end
end R210.Actual
