import R210.RadialLowerEstimates
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma bessel0_annular_moment {R:ℝ}(hR:1≤R):
    (∫x in {x:Plane|1<‖x‖∧‖x‖≤R},bessel0 ‖x‖^4)=
      bk*(∫r in (1:ℝ)..R,bessel0 r^4*r):=by
  let E:Set Plane:={x|1<‖x‖∧‖x‖≤R}
  have hE:MeasurableSet E:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  rw [←integral_indicator hE]
  have he:E.indicator (fun x=>bessel0 ‖x‖^4)=fun x:Plane=>((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4) ‖x‖:=by
    funext x
    by_cases h:x∈E
    · rw [indicator_of_mem h,indicator_of_mem (show ‖x‖∈Ioc (1:ℝ) R from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show ‖x‖∉Ioc (1:ℝ) R from h)]
  rw [he,radial_integral]
  congr 1
  have hEq:EqOn (fun r:ℝ=>r*((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4) r)
      ((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4*r) (Ioi 0):=by
    intro r _
    by_cases h:r∈Ioc (1:ℝ) R <;> simp [h,mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (1:ℝ) R⊆Ioi 0 from fun r h=>zero_lt_one.trans h.1),←intervalIntegral.integral_of_le hR]

lemma fourth_power_add_le {a b:ℝ}(ha:0≤a)(hb:0≤b):(a+b)^4≤8*(a^4+b^4):=by
  have H:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
  have H1:=pow_le_pow_left₀ (sq_nonneg (a+b)) H 2
  have H2:(a^2+b^2)^2≤2*(a^4+b^4):=by nlinarith [sq_nonneg (a^2-b^2)]
  nlinarith

def radialPoly (N:ℕ)(α:ℝ):Plane→ℂ:=pointwiseT (polygonSymbol N α)
    ((radialInput_memLp (N:ℝ) 2).toLp (radialInput (N:ℝ)))
def radialLargeD(K:ℝ):ℝ:=2*bk*K+Real.pi^3*bk*Real.sqrt K
def radialLargeA(c:ℝ):ℝ:=(bk*c/4)^4*bk*(c/8)

lemma actual_radial_polygon_pointwise {K c C:ℝ}(hK:0<K)(hc:0<c)(hC:0<C)
    (hB:∀s:ℝ,1≤s→bessel0 s^2≤K/s∧bessel1 s^2≤K/s)
    (hMom:∀a b:ℝ,1≤a→a≤b→c*Real.log (b/a)-C≤∫s in a..b,bessel1 s^2)
    {N:ℕ}(hN:16≤N)(hLog:C≤c*Real.log (N:ℝ)/4)(α:ℝ)(x:Plane)
    (hx:1<‖x‖∧‖x‖≤fourthRoot (N:ℝ)):
    (bk*c/4)*Real.log (N:ℝ)* |bessel0 ‖x‖|≤‖radialPoly N α x‖+radialLargeD K/fourthRoot (N:ℝ):=by
  have hbkp:=bk_pos
  let L:ℝ:=N
  let R:=fourthRoot L
  let r:=‖x‖
  have hL:16≤L:=by unfold L;exact_mod_cast hN
  have hL0:0<L:=by linarith
  have hL1:1≤L:=by linarith
  have hRp:0<R:=fourthRoot_pos hL0
  have hR2:2≤R:=fourthRoot_ge_two hL
  have hRs:Real.sqrt L=R^2:=(fourthRoot_sq hL0.le).symm
  have hR4:R^4=L:=fourthRoot_four hL0.le
  have hr0:0<r:=zero_lt_one.trans hx.1
  have hrR:r≤R:=hx.2
  have hrs:r<Real.sqrt L:=by rw [hRs];nlinarith
  have hM:=radial_main_lower hMom hL1 hr0 hrs
  have hEp:=radial_error_upper hK hB hL hr0 hrR
  have hlog0:0≤Real.log L:=Real.log_nonneg hL1
  have hmain:c*Real.log L/4≤radialMainIntegral L r:=by change C≤c*Real.log L/4 at hLog;linarith
  have hmain0:0≤radialMainIntegral L r:=(by positivity:0≤c*Real.log L/4).trans hmain
  have hmain1:(bk*c/4)*Real.log L* |bessel0 r|≤|bk*bessel0 r*radialMainIntegral L r|:=by
    rw [abs_mul,abs_mul,abs_of_pos bk_pos,abs_of_nonneg hmain0]
    have H:=mul_le_mul_of_nonneg_left hmain (mul_nonneg bk_pos.le (abs_nonneg (bessel0 r)))
    convert H using 1 <;> ring
  have hD:=radial_disk_two_terms hL1 hr0 hrs
  have hCmp:|bk*bessel0 r*radialMainIntegral L r|≤|radialDiskValue L r|+
      |bk*r*bessel1 r*radialErrorIntegral L r|:=by
    rw [hD]
    have H:=abs_add_le (bk*bessel0 r*radialMainIntegral L r-bk*r*bessel1 r*radialErrorIntegral L r)
      (bk*r*bessel1 r*radialErrorIntegral L r)
    rwa [sub_add_cancel] at H
  have hErr1:|bk*r*bessel1 r*radialErrorIntegral L r|≤2*bk*K/R:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos bk_pos,abs_of_pos hr0]
    have hB1:=bessel1_abs_le_one r
    calc
      _≤bk*r*1*(2*K/Real.sqrt L):=mul_le_mul (mul_le_mul_of_nonneg_left hB1 (by positivity)) hEp (abs_nonneg _) (by positivity)
      _≤bk*R*1*(2*K/Real.sqrt L):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR bk_pos.le) zero_le_one) (by positivity)
      _=2*bk*K/R:=by rw [hRs];field_simp [hRp.ne'];ring
  let D:=pointwiseT diskSymbol ((radialInput_memLp L 2).toLp (radialInput L))
  have hDval:‖D x‖=|radialDiskValue L r|:=by unfold D r;rw [actual_radial_disk_value L hL1,Complex.norm_real,Real.norm_eq_abs]
  have hDiff:=actual_disk_polygon_error (show 3≤N by omega) α (radialInput L) (radialInput_integrable L) (radialInput_memLp L 2) x
  have hInput:=radial_input_bounds hK (fun s hs=>(hB s hs).2) hL1
  have hErr2:‖D x-radialPoly N α x‖≤Real.pi^3*bk*Real.sqrt K/R:=by
    change ‖D x-radialPoly N α x‖≤Real.pi^3/L^2*(∫y,‖radialInput L y‖) at hDiff
    refine hDiff.trans ((mul_le_mul_of_nonneg_left hInput.1 (by positivity)).trans ?_)
    rw [hRs,←hR4]
    have he:Real.pi^3/(R^4)^2*(bk*Real.sqrt K*R^4*R^2)=Real.pi^3*bk*Real.sqrt K/R^2:=by field_simp [hRp.ne'];ring
    rw [he]
    apply div_le_div_of_nonneg_left (by positivity) hRp
    nlinarith
  have hDN:‖D x‖≤‖radialPoly N α x‖+‖D x-radialPoly N α x‖:=by
    have H:=norm_add_le (radialPoly N α x) (D x-radialPoly N α x)
    rw [add_comm (radialPoly N α x),sub_add_cancel] at H
    exact H
  calc
    _≤|bk*bessel0 r*radialMainIntegral L r|:=hmain1
    _≤|radialDiskValue L r|+|bk*r*bessel1 r*radialErrorIntegral L r|:=hCmp
    _≤‖radialPoly N α x‖+‖D x-radialPoly N α x‖+2*bk*K/R:=by rw [←hDval];exact add_le_add hDN hErr1
    _≤‖radialPoly N α x‖+Real.pi^3*bk*Real.sqrt K/R+2*bk*K/R:=add_le_add_right (add_le_add_left hErr2 _) _
    _=_:=by unfold radialLargeD R L;ring

theorem actual_radial_polygon_large_energy {K c C:ℝ}(hK:0<K)(hc:0<c)(hC:0<C)
    (hB:∀s:ℝ,1≤s→bessel0 s^2≤K/s∧bessel1 s^2≤K/s)
    (hMom:∀a b:ℝ,1≤a→a≤b→c*Real.log (b/a)-C≤(∫s in a..b,bessel1 s^2)∧
       c*Real.log (b/a)-C≤(∫s in a..b,bessel0 s^4*s))
    {N:ℕ}(hN:16≤N)(hLog:8*C/c≤Real.log (N:ℝ))(ht:1≤Real.log (N:ℝ))
    (hBig:16*Real.pi*(radialLargeD K)^4/radialLargeA c≤Real.log (N:ℝ))
    (α:ℝ):
    radialLargeA c/16*(Real.log (N:ℝ))^5≤∫x,‖radialPoly N α x‖^4:=by
  let L:ℝ:=N
  let R:=fourthRoot L
  let t:=Real.log L
  let D:=radialLargeD K
  let A:=radialLargeA c
  let E:Set Plane:={x|1<‖x‖∧‖x‖≤R}
  let P:=radialPoly N α
  let k:=bk*c/4*t
  have hbk:=bk_pos
  have hL:16≤L:=by unfold L;exact_mod_cast hN
  have hL0:0<L:=by linarith
  have hRp:0<R:=fourthRoot_pos hL0
  have hR2:2≤R:=fourthRoot_ge_two hL
  have hR1:1≤R:=by linarith
  have hD:0<D:=by unfold D radialLargeD;positivity
  have hA:0<A:=by unfold A radialLargeA;positivity
  have ht0:0<t:=zero_lt_one.trans_le ht
  have hk:0<k:=by unfold k;positivity
  have hLog1:C≤c*t/8:=by
    have H:=(div_le_iff₀ hc).mp hLog
    change 8*C≤t*c at H
    nlinarith
  have hE:MeasurableSet E:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hES:E⊆closedBall (0:Plane) R:=fun x hx=>by simpa using hx.2
  have hEt:volume E≠⊤:=ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hES)
  have hPi:=pointwiseT_Lp4 (polygonSymbol N α) (polygonSymbol_compact (by omega:3≤N) α)
    ((radialInput_memLp L 2).toLp (radialInput L))
  have hPI:Integrable (fun x=>‖P x‖^4):=square_norm_integrable hPi
  have hB0i:IntegrableOn (fun x:Plane=>bessel0 ‖x‖^4) E volume:=
    (((bessel0_continuous.comp continuous_norm).pow 4).continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) R)).mono_set hES
  have hPoint:∀x∈E,k* |bessel0 ‖x‖|≤‖P x‖+D/R:=by
    intro x hx
    exact actual_radial_polygon_pointwise hK hc hC hB (fun a b ha hb=>(hMom a b ha hb).1)
      hN (by linarith) α x hx
  have hPoint4:∀x∈E,k^4*bessel0 ‖x‖^4≤8*(‖P x‖^4+(D/R)^4):=by
    intro x hx
    have HH:=pow_le_pow_left₀ (mul_nonneg hk.le (abs_nonneg _)) (hPoint x hx) 4
    rw [mul_pow,show |bessel0 ‖x‖|^4=bessel0 ‖x‖^4 by simp only [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]] at HH
    exact HH.trans (fourth_power_add_le (norm_nonneg _) (div_nonneg hD.le hRp.le))
  have hIntC:IntegrableOn (fun _:Plane=>(D/R)^4) E volume:=integrableOn_const hEt
  have H:=setIntegral_mono_on (hB0i.const_mul (k^4)) ((hPI.integrableOn.add hIntC).const_mul 8) hE hPoint4
  rw [integral_const_mul,integral_const_mul] at H
  change k^4*(∫x in E,bessel0 ‖x‖^4)≤8*(∫x in E,‖P x‖^4+(D/R)^4) at H
  rw [integral_add hPI.integrableOn hIntC,setIntegral_const,Measure.real_def,smul_eq_mul] at H
  have hV:(volume E).toReal≤Real.pi*R^2:=by
    have HH:=ENNReal.toReal_mono (measure_closedBall_lt_top (μ:=(volume:Measure Plane)) (x:=(0:Plane)) (r:=R)).ne (measure_mono hES)
    rw [EuclideanSpace.volume_closedBall_fin_two,←ENNReal.ofReal_pow hRp.le,←ENNReal.ofReal_mul (sq_nonneg R),
      ENNReal.toReal_ofReal (by positivity)] at HH
    simpa only [mul_comm] using HH
  have hErr:(volume E).toReal*(D/R)^4≤Real.pi*D^4:=by
    refine (mul_le_mul_of_nonneg_right hV (by positivity)).trans ?_
    rw [div_pow]
    have he:Real.pi*R^2*(D^4/R^4)=Real.pi*D^4/R^2:=by field_simp [hRp.ne'];ring
    rw [he]
    apply (div_le_iff₀ (by positivity:0<R^2)).mpr
    have H:1≤R^2:=one_le_pow₀ hR1
    simpa using mul_le_mul_of_nonneg_left H (show 0≤Real.pi*D^4 by positivity)
  have hJ:= (hMom 1 R le_rfl hR1).2
  rw [div_one] at hJ
  change c*Real.log (fourthRoot L)-C≤_ at hJ
  rw [fourthRoot_log hL0] at hJ
  have hM:bk*(c*t/8)≤∫x in E,bessel0 ‖x‖^4:=by
    rw [bessel0_annular_moment hR1]
    apply mul_le_mul_of_nonneg_left _ hbk.le
    change c*(t/4)-C≤_ at hJ
    linarith
  have hM4:=mul_le_mul_of_nonneg_left hM (show 0≤k^4 by positivity)
  have hO: (∫x in E,‖P x‖^4)≤∫x,‖P x‖^4:=setIntegral_le_integral hPI (Eventually.of_forall fun _=>by positivity)
  have hLower:A*t^5≤8*((∫x,‖P x‖^4)+Real.pi*D^4):=by
    have he:k^4*(bk*(c*t/8))=A*t^5:=by unfold k A radialLargeA;ring
    rw [he] at hM4
    exact hM4.trans (H.trans (mul_le_mul_of_nonneg_left (add_le_add hO hErr) (by norm_num)))
  have hBig':16*Real.pi*D^4≤A*t^5:=by
    have H:16*Real.pi*D^4≤t*A:=(div_le_iff₀ hA).mp hBig
    have Ht:t≤t^5:=by nlinarith [one_le_pow₀ (n:=4) ht,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) ht) ht0.le]
    exact H.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left Ht hA.le)
  change A/16*t^5≤∫x,‖P x‖^4
  nlinarith
end
end R210.Actual
