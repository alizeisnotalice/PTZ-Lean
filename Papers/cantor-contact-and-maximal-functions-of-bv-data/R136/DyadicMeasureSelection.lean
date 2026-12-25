import R136.BlowupNormalize
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def fourRadius (n:ℕ):ℝ:=((4:ℝ)⁻¹)^n
lemma fourRadius_pos (n:ℕ):0<fourRadius n:=by unfold fourRadius;positivity
lemma fourRadius_tends:Tendsto fourRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma fourRadius_dyadic (n:ℕ):fourRadius n=dyadicRadius (2*n):=by unfold fourRadius dyadicRadius;rw [pow_mul];norm_num
lemma fourRadius_add (n m:ℕ):fourRadius (n+m)=fourRadius n*fourRadius m:=pow_add _ _ _
lemma fourRadius_succ (n:ℕ):fourRadius (n+1)=fourRadius n/4:=by unfold fourRadius;rw [pow_succ,div_eq_mul_inv]

lemma fourRadius_tends_pos:Tendsto fourRadius atTop (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨fourRadius_tends,Eventually.of_forall fourRadius_pos⟩

lemma measure_ratio_eventual_finite {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n))  ≤  C*μ (closedBall x (fourRadius n)) :=by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (volume:Measure (BVSpace d)) μ,Measure.rnDeriv_ne_top (volume:Measure (BVSpace d)) μ] with x hx hfin
  let C:ℝ≥0∞:=volume.rnDeriv μ x+1
  have hC:C≠⊤:=(ENNReal.add_lt_top.mpr ⟨hfin.lt_top,ENNReal.one_lt_top⟩).ne
  have hlt:volume.rnDeriv μ x< C:=ENNReal.lt_add_right hfin one_ne_zero
  refine ⟨C,hC,?_⟩
  filter_upwards [(hx.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hlt)] with n hn
  have hn':volume (closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))  ≤  C:=hn.le
  exact (ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (measure_ne_top _ _))).mp hn'

/-- A closed-ball differentiation argument gives arbitrarily small dyadic
radii with a nontrivial closed quarter-ball mass. This avoids any assumed
packing receiver and accommodates possible mass on spherical boundaries. -/
theorem measure_frequent_four_doubling {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1))) :=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  obtain ⟨C,hC,hRatio⟩:=hx
  by_contra h
  have hFail:∀ᶠ n:ℕ in atTop,μ (closedBall x (fourRadius (n+1)))  ≤  ((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)):=by
    have H:∀ᶠ n:ℕ in atTop,¬(((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1)))):=not_frequently.mp h
    exact H.mono fun _ hn=>(lt_of_not_ge hn).le
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hRatio.and hFail)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let M:ℝ≥0∞:=μ (closedBall x (fourRadius N))
  have hMt:M≠⊤:=measure_ne_top _ _
  have hdec(m:ℕ):μ (closedBall x (fourRadius (N+m)))  ≤  q^m*M:=by
    induction m with
    | zero=>simp [M]
    | succ m ih=>
      have H:μ (closedBall x (fourRadius ((N+m)+1)))  ≤  q*μ (closedBall x (fourRadius (N+m))):=(hN _ (by omega)).2
      calc
        _ ≤ q*μ (closedBall x (fourRadius (N+m))):=H
        _ ≤ q*(q^m*M):=mul_le_mul_left' ih _
        _=q^(m+1)*M:=by rw [pow_succ',mul_assoc]
  let V:=volume (closedBall x (fourRadius N))
  have hV0:V≠0:=(measure_closedBall_pos volume x (fourRadius_pos _)).ne'
  have hVeq(m:ℕ):volume (closedBall x (fourRadius (N+m)))=ENNReal.ofReal ((fourRadius m)^d)*V:=by
    unfold V
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,Measure.addHaar_closedBall_eq_addHaar_ball,
      volume_ball_scale x (fourRadius_pos _),volume_ball_scale x (fourRadius_pos _),fourRadius_add,mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (fourRadius_pos _).le _)]
    rw [mul_assoc,mul_left_comm (ENNReal.ofReal (fourRadius N^d))]
  have hVbound(m:ℕ):V  ≤  C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M:=by
    let A:=ENNReal.ofReal ((fourRadius m)^d)
    have hA0:A≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (fourRadius_pos _) _)
    have hAt:A≠⊤:=ENNReal.ofReal_ne_top
    have H: A*V  ≤  C*(q^m*M):=by rw [←hVeq m];exact ((hN (N+m) (by omega)).1).trans (mul_le_mul_left' (hdec m) _)
    have Hq:q^m=A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m:=by
      unfold q A fourRadius
      rw [pow_succ,ENNReal.mul_inv (Or.inr (by norm_num:(4:ℝ≥0∞)≠⊤)) (Or.inr (by norm_num:(4:ℝ≥0∞)≠0)), mul_pow]
      simp only [ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity:0 ≤ (4:ℝ)⁻¹),inv_pow,←pow_mul]
      rw [ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num:(0:ℝ)<4) _),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,←ENNReal.inv_pow,←pow_mul,Nat.mul_comm d m]
    rw [Hq,show C*(A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M)=A*(C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) by ac_rfl] at H
    exact (ENNReal.mul_le_mul_left hA0 hAt).mp H
  have Hlim:Tendsto (fun m=>C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) atTop (𝓝 0):=by
    have H:Tendsto (fun m=>ENNReal.ofReal ((4:ℝ)⁻¹)^m) atTop (𝓝 0):=by
      have H0:Tendsto (fun m=>ENNReal.ofReal (fourRadius m)) atTop (𝓝 0):=by
        simpa only [Function.comp_apply,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp fourRadius_tends)
      convert H0 using 1
      funext m
      rw [fourRadius,ENNReal.ofReal_pow (by positivity)]
    simpa using (ENNReal.continuous_mul_const hMt).continuousAt.tendsto.comp
      ((ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp H)
  exact hV0 (le_antisymm (ge_of_tendsto' Hlim hVbound) (zero_le _))

end
end R136
