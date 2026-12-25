import R366.LocalizedSampling
namespace R366
open Set Filter Complex Polynomial MeasureTheory
open scoped Classical Topology BigOperators ComplexConjugate NNReal ENNReal
noncomputable section
set_option maxHeartbeats 650000

lemma entire_localized_finite_growth {A B:ℝ}(hAB:A<B){F:ℂ→ℂ}(hF:finiteGrowth A F)(z:ℂ):
    finiteGrowth B (localizedEntire B F z) := by
  let M:=weightedSup A F
  have hM:0≤M:=(weightedValue_nonneg A F 0).trans (weightedValue_le_sup hF 0)
  refine ⟨M*Real.exp (B*A/(B-A)*‖z‖^2),?_⟩
  rintro _ ⟨w,rfl⟩
  have hQ:A*‖w‖^2-B*‖w-z‖^2≤B*A/(B-A)*‖z‖^2:=by
    have he:A*‖w‖^2-B*‖w-z‖^2 =
      -(B-A)*‖w-((B/(B-A):ℝ):ℂ)*z‖^2+B*A/(B-A)*‖z‖^2:=by
      simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,zero_add,mul_zero,add_zero]
      field_simp [ne_of_gt (sub_pos.mpr hAB)]
      ring
    rw [he]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  have hT:=weightedValue_to_growth (weightedValue_le_sup hF w)
  have hw:weightedValue B (localizedEntire B F z) w=‖F w‖*Real.exp (-B*‖w-z‖^2):=by
    simpa [weightedValue] using localized_weight 0 B F z w
  rw [hw]
  calc
    _≤M*Real.exp (A*‖w‖^2)*Real.exp (-B*‖w-z‖^2):=mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
    _=M*Real.exp (A*‖w‖^2-B*‖w-z‖^2):=by rw [mul_assoc,←Real.exp_add];ring_nf
    _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hQ) hM

lemma polynomial_gaussian_bound {B:ℝ}(hB:0<B)(N:ℕ)(z w:ℂ):
    ((1+‖w‖)^N:ℝ)*Real.exp (-B*‖w-z‖^2)≤
      (1+‖z‖)^N*Real.exp ((N:ℝ)^2/(4*B)):=by
  let r:=‖w-z‖
  have hr:0≤r:=norm_nonneg _
  have hW:1+‖w‖≤(1+‖z‖)*(1+r):=by
    have h1:‖w‖≤‖z‖+r:=by
      calc ‖w‖=‖z+(w-z)‖:=by congr 1;ring
           _≤_:=norm_add_le _ _
    nlinarith [mul_nonneg (norm_nonneg z) hr]
  have hP:=pow_le_pow_left₀ (show 0≤1+‖w‖ by positivity) hW N
  have hExp:(1+r)^N≤Real.exp ((N:ℝ)*r):=by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) N
  have hQuad:(N:ℝ)*r-B*r^2≤(N:ℝ)^2/(4*B):=by
    apply (le_div_iff₀ (by positivity : 0<4*B)).mpr
    nlinarith [sq_nonneg (2*B*r-(N:ℝ))]
  calc
    _≤((1+‖z‖)*(1+r))^N*Real.exp (-B*r^2):=mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
    _≤(1+‖z‖)^N*(Real.exp ((N:ℝ)*r)*Real.exp (-B*r^2)):=by
      rw [mul_pow,mul_assoc]
      gcongr
    _≤_:=by rw [←Real.exp_add];exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem lattice_samples_polynomial_growth {τ:ℂ}(hτ:0<τ.im){A B:ℝ}(hA:0≤A)(hAB:A<B)(hB:B<latticeWeight τ)
    {F:ℂ→ℂ}(hF:Differentiable ℂ F)(hGrowth:finiteGrowth A F){C:ℝ}(hC:0≤C)(N:ℕ)
    (hSamples:∀m n:ℤ,‖F ((m:ℂ)+(n:ℂ)*τ)‖≤C*(1+‖(m:ℂ)+(n:ℂ)*τ‖)^N):
    ∃D≥0,∀z,‖F z‖≤D*(1+‖z‖)^N := by
  have hB0:0<B:=hA.trans_lt hAB
  obtain ⟨K,hK,hS⟩:=weighted_lattice_sampling hτ hB0.le hB
  refine ⟨K*C*Real.exp ((N:ℝ)^2/(4*B)),by positivity,?_⟩
  intro z
  let T:=C*(1+‖z‖)^N*Real.exp ((N:ℝ)^2/(4*B))
  have hT:0≤T:=by dsimp[T];positivity
  have hLoc:=hS (localizedEntire B F z) (localizedEntire_entire hF z)
    (entire_localized_finite_growth hAB hGrowth z) T hT ?_ z
  · have H:weightedValue B (localizedEntire B F z) z=‖F z‖:=by
      have h:=localized_weight 0 B F z z
      simpa [weightedValue] using h
    rw [H] at hLoc
    dsimp[T] at hLoc
    convert hLoc using 1 <;> ring
  · intro m n
    let w:ℂ:=(m:ℂ)+(n:ℂ)*τ
    have h:=localized_weight 0 B F z w
    have he:weightedValue B (localizedEntire B F z) w=‖F w‖*Real.exp (-B*‖w-z‖^2):=by simpa [weightedValue] using h
    change weightedValue B (localizedEntire B F z) w≤T
    rw [he]
    calc
      _≤C*(1+‖w‖)^N*Real.exp (-B*‖w-z‖^2):=mul_le_mul_of_nonneg_right (hSamples m n) (Real.exp_pos _).le
      _≤T:=by
        dsimp[T]
        rw [mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left (polynomial_gaussian_bound hB0 N z w) hC

lemma polynomial_growth_bound (P:Polynomial ℂ):
    ∃ C≥0,∀z:ℂ,‖P.eval z‖≤C*(1+‖z‖)^P.natDegree := by
  refine ⟨∑ k∈P.support,‖P.coeff k‖,Finset.sum_nonneg (fun _ _=>norm_nonneg _),?_⟩
  intro z
  rw [Polynomial.eval_eq_sum,Polynomial.sum]
  calc
    _≤∑ k∈P.support,‖P.coeff k*z^k‖:=norm_sum_le _ _
    _≤∑ k∈P.support,‖P.coeff k‖*(1+‖z‖)^P.natDegree:=by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg z) (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Polynomial.le_natDegree_of_mem_supp k hk))
    _=_:=by rw [Finset.sum_mul]

/-- Entire functions with a polynomial growth envelope are actual
polynomials, via Cauchy coefficient estimates at arbitrary radii. -/
theorem entire_polynomial_of_growth {F:ℂ→ℂ}(hF:Differentiable ℂ F){D:ℝ}(hD:0≤D)(N:ℕ)
    (hG:∀ z,‖F z‖≤D*(1+‖z‖)^N):
    ∃P:Polynomial ℂ,∀z,F z=P.eval z := by
  let p:=cauchyPowerSeries F 0 (1:ℝ)
  have hp:HasFPowerSeriesOnBall F p 0 ∞:=hF.hasFPowerSeriesOnBall (R:=1) 0 (by norm_num)
  have hCoeff:∀k>N,p k=0:=by
    intro k hk
    have hB:∀R:ℝ≥0,1≤R→‖p k‖≤D*2^N/(R:ℝ):=by
      intro R hR
      have hRp:0<R:=zero_lt_one.trans_le hR
      have hRr: (1:ℝ)≤R:=by exact_mod_cast hR
      have hRpos:0<(R:ℝ):=by exact_mod_cast hRp
      have hpR:=hF.hasFPowerSeriesOnBall 0 hRp
      have he:p=cauchyPowerSeries F 0 (R:ℝ):=hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hpR.hasFPowerSeriesAt
      have hInt:(∫ θ:ℝ in (0)..(2*Real.pi),‖F (circleMap 0 R θ)‖)≤
        (2*Real.pi)*(D*(1+(R:ℝ))^N):=by
        have hcont:Continuous (fun θ:ℝ=>‖F (circleMap 0 R θ)‖):=hF.continuous.comp (continuous_circleMap _ _) |>.norm
        have H:=intervalIntegral.integral_mono_on Real.two_pi_pos.le
          (hcont.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (μ:=volume) (c:=D*(1+(R:ℝ))^N)) (fun θ _=>?_ )
        · simpa [intervalIntegral.integral_const,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using H
        · simpa [norm_circleMap_zero,abs_of_pos hRpos] using hG (circleMap 0 R θ)
      rw [he]
      apply (norm_cauchyPowerSeries_le F 0 R k).trans
      rw [abs_of_pos hRpos]
      have H: (2*Real.pi)⁻¹*(∫ θ:ℝ in (0)..(2*Real.pi),‖F (circleMap 0 R θ)‖)≤D*(1+(R:ℝ))^N:=by
        have H:=mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr Real.two_pi_pos.le)
        rwa [←mul_assoc,inv_mul_cancel₀ Real.two_pi_pos.ne',one_mul] at H
      have hI: (R:ℝ)⁻¹ ^ k≤(R:ℝ)⁻¹ ^ (N+1):=
        pow_le_pow_of_le_one (inv_nonneg.mpr hRpos.le) (inv_le_one_of_one_le₀ hRr) (by omega)
      calc
        _≤D*(1+(R:ℝ))^N*((R:ℝ)⁻¹)^k:=mul_le_mul_of_nonneg_right H (by positivity)
        _≤D*(2*(R:ℝ))^N*((R:ℝ)⁻¹)^(N+1):=by
          gcongr
          linarith
        _=D*2^N/(R:ℝ):=by
          calc
            _=D*2^N*((R:ℝ)*(R:ℝ)⁻¹)^N*(R:ℝ)⁻¹:=by rw [mul_pow,mul_pow,pow_succ];ring
            _=_:=by rw [mul_inv_cancel₀ hRpos.ne',one_pow,mul_one,div_eq_mul_inv]
    have hL:∀ n:ℕ,‖p k‖≤(D*2^N)/(n+1:ℝ):=by
      intro n
      exact_mod_cast hB ((n:ℝ≥0)+1) (le_add_of_nonneg_left (by positivity))
    have hT:Tendsto (fun n:ℕ=>(D*2^N)/(n+1:ℝ)) atTop (𝓝 0):=by
      exact (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hT (Eventually.of_forall hL)) (norm_nonneg _))
  let P:Polynomial ℂ:=∑ k∈Finset.range (N+1), Polynomial.C (p k (fun _=>1))*Polynomial.X^k
  refine ⟨P,?_⟩
  intro z
  have H:=hp.hasSum (y:=z) (by simp)
  rw [zero_add] at H
  rw [←H.tsum_eq]
  unfold P
  rw [Polynomial.eval_finset_sum]
  rw [tsum_eq_sum (s:=Finset.range (N+1)) (fun k hk=>by
    rw [hCoeff k (by simpa using hk),ContinuousMultilinearMap.zero_apply])]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [←ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p k)]
  simp [ContinuousMultilinearMap.mkPiRing_apply,mul_comm]

end
end R366
