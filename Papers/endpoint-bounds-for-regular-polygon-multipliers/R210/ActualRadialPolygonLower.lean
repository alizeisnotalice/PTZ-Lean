import R210.RadialPolygonIdentityTest
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2700000

lemma log_two_add_le_double {N:ℕ}(hN:2≤N):
    Real.log (2+(N:ℝ))≤2*Real.log (N:ℝ):=by
  have hn:2≤(N:ℝ):=by exact_mod_cast hN
  have H:2+(N:ℝ)≤(N:ℝ)^2:=by nlinarith
  calc
    _≤Real.log ((N:ℝ)^2):=Real.log_le_log (by positivity) H
    _=_:=by rw [Real.log_pow];norm_num

/-- Full unconditional lower half of the endpoint theorem, every
integer N≥3 and every rotation. The actual radial Bessel test is
used for large N; a genuine low-frequency fixed-vector test covers
all bounded N. The output is the actual L²-multiplier representative. -/
theorem actual_polygon_lower_fourth:
    ∃ c:ℝ,0<c∧∀N:ℕ,3≤N→∀α:ℝ,∃(f:Plane→ℂ)(hf2:MemLp f 2 volume),
      MemLp f 4 volume∧0<(∫x,‖f x‖^4)∧
      c^4*(Real.log (2+(N:ℝ)))^4*(∫x,‖f x‖^4)≤
        ∫x,‖pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖^4:=by
  obtain ⟨K,c,C,hK,hc,hC,hB,hMom⟩:=actual_bessel_log_bounds
  let D:=radialLargeD K
  let A:=radialLargeA c
  let B:=bk*K^2
  have hbk:=bk_pos
  have hA:0<A:=by unfold A radialLargeA;positivity
  have hBpos:0<B:=by unfold B;positivity
  let T:ℝ:=max (8*C/c) (max 1 (16*Real.pi*D^4/A))
  have hT:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.1 (hT.eventually (eventually_ge_atTop T))
  let N₀:=max n₀ 16
  let z:=min 1 (min (A/(512*(B+1))) (1/(Real.log (2+(N₀:ℝ))+1)))
  have hlogN₀:0≤Real.log (2+(N₀:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N₀]:1≤2+(N₀:ℝ))
  have hz:0<z:=by unfold z;positivity
  have hz1:z≤1:=min_le_left _ _
  have hzA:z≤A/(512*(B+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have hzN:z≤1/(Real.log (2+(N₀:ℝ))+1):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,hz,?_⟩
  intro N hN α
  by_cases hSmall:N<N₀
  · obtain ⟨f,hf2,hf4,hP,hId⟩:=actual_polygon_identity_test hN α
    refine ⟨f,hf2,hf4,hP,?_⟩
    rw [hId]
    have hlog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]:1≤2+(N:ℝ))
    have hLog:Real.log (2+(N:ℝ))≤Real.log (2+(N₀:ℝ)):=
      Real.log_le_log (by positivity) (by gcongr)
    have H: z*Real.log (2+(N₀:ℝ))≤1:=by
      have H: z*(Real.log (2+(N₀:ℝ))+1)≤1:=(le_div_iff₀ (by positivity)).mp hzN
      nlinarith
    have H':z*Real.log (2+(N:ℝ))≤1:=(mul_le_mul_of_nonneg_left hLog hz.le).trans H
    have H4:=pow_le_pow_left₀ (mul_nonneg hz.le hlog) H' 4
    rw [mul_pow,one_pow] at H4
    simpa using mul_le_mul_of_nonneg_right H4 hP.le
  have hNN:16≤N:=(le_max_right _ _).trans (le_of_not_gt hSmall)
  have hn':n₀≤N:=(le_max_left _ _).trans (le_of_not_gt hSmall)
  have hlogT:T≤Real.log (N:ℝ):=hn₀ N hn'
  have h1:8*C/c≤Real.log (N:ℝ):=(le_max_left _ _).trans hlogT
  have ht:1≤Real.log (N:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans hlogT)
  have hBig:16*Real.pi*D^4/A≤Real.log (N:ℝ):=(le_max_right _ _).trans ((le_max_right _ _).trans hlogT)
  let f:=radialInput (N:ℝ)
  let hf2:=radialInput_memLp (N:ℝ) 2
  have hf4:=radialInput_memLp (N:ℝ) 4
  have hOut:=actual_radial_polygon_large_energy hK hc hC hB hMom hNN h1 ht hBig α
  have hOut':A/16*(Real.log (N:ℝ))^5≤∫x,‖pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖^4:=hOut
  have htpos:0<Real.log (N:ℝ):=zero_lt_one.trans_le ht
  have ho:0<A/16*(Real.log (N:ℝ))^5:=by positivity
  have hP:=positive_polygon_output_forces_input hf2 hf4 (ho.trans_le hOut')
  have hL1:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have hin:= (radial_input_bounds hK (fun s hs=>(hB s hs).2) hL1).2
  have ht0:0≤Real.log (N:ℝ):=zero_le_one.trans ht
  have hlog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]:1≤2+(N:ℝ))
  have hzPow:z^4≤z:=by
    have H:=pow_le_pow_left₀ hz.le hz1 3
    rw [one_pow] at H
    have HH:=mul_le_mul_of_nonneg_left H hz.le
    nlinarith
  have hzBudget:16*z^4*B≤A/16:=by
    have H: z*(512*(B+1))≤A:=(le_div_iff₀ (by positivity)).mp hzA
    have HH:=mul_le_mul_of_nonneg_right hzPow hBpos.le
    nlinarith
  have hlogPow:Real.log (2+(N:ℝ))^4≤(2*Real.log (N:ℝ))^4:=
    pow_le_pow_left₀ hlog (log_two_add_le_double (by omega:2≤N)) 4
  refine ⟨f,hf2,hf4,hP,?_⟩
  calc
    _≤z^4*(2*Real.log (N:ℝ))^4*(B*Real.log (N:ℝ)):=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogPow (by positivity)) hin hP.le (by positivity)
    _=(16*z^4*B)*(Real.log (N:ℝ))^5:=by ring
    _≤A/16*(Real.log (N:ℝ))^5:=mul_le_mul_of_nonneg_right hzBudget (by positivity)
    _≤_:=hOut'
end
end R210.Actual
