import R136.BVRescaleLocalMass
import R136.ActualGoodBlowupSelection
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

/-- A positive-mass bad carrier, stated entirely with actual Lebesgue ball
averages, genuine finite distributional gradient and strong approximate
values. It is a counterexample datum, not an assumed analytic theorem. -/
structure BadCarrier (d:ℕ) (α η:ℝ) where
  u : BVSpace d→ℝ
  localIntegrable : LocallyIntegrable u volume
  gradient : PolarGradient univ u
  E : Set (BVSpace d)
  Emeas : MeasurableSet E
  Emass : 0<gradient.mass E
  L : BVSpace d→ℝ
  approx : ∀ x∈E,strongApproxValue u x (L x)
  k₀ : ℕ
  failure : ∀ y∈E,∀ k≥k₀,∀ z:BVSpace d,dist z y ≤ α*dyadicRadius k→
    ballAvg u z (dyadicRadius k) ≤ L y+η*(dyadicRadius k/(dyadicRadius k)^d)*(gradient.mass (ball y (4*dyadicRadius k))).toReal

lemma fourRadius_mul_dyadic (n k:ℕ):fourRadius n*dyadicRadius k=dyadicRadius (2*n+k):=by
  rw [fourRadius_dyadic];exact (pow_add _ _ _).symm

lemma normalized_error_coefficient (d:ℕ) (η r s m:ℝ) (hr:0<r) (hs:0<s) (hm:0< m):
    η*(r*s/(r*s)^d)*m/(r*m/r^d)=η*(s/s^d):=by
  rw [mul_pow]
  field_simp [hr.ne',hs.ne',hm.ne',pow_ne_zero d hr.ne',pow_ne_zero d hs.ne']
  ring

/-- Pure actual uniform detachment: for fixed d and positive aperture, no
positive-mass measurable set of genuine strong approximate values can obey
all sufficiently small dyadic failure inequalities with arbitrarily small
coefficient. This is the mathematical blow-up content of Theorem 1.1,
independent of any external BV structure theorem. -/
theorem actual_uniform_strongApprox_detachment {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α):∃ η:ℝ,0< η ∧ IsEmpty (BadCarrier d α η):=by
  by_contra! H
  let η:=fun j:ℕ=>1/((j:ℝ)+1)
  have hη(j:ℕ):0< η j:=by dsimp [η];positivity
  have hηT:Tendsto η atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have H'(j:ℕ):Nonempty (BadCarrier d α (η j)):=not_isEmpty_iff.mp (H (η j) (hη j))
  let P:=fun j=>(H' j).some
  have sel(j:ℕ):∃ (x:BVSpace d) (n:ℕ), x∈(P j).E ∧ (P j).k₀ ≤ n ∧ ‖(P j).gradient.polar x‖=1 ∧
      0<(P j).gradient.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*(P j).gradient.mass (closedBall x (fourRadius n)) ≤ (P j).gradient.mass (closedBall x (fourRadius (n+1))) ∧
      (P j).gradient.mass ((P j).Eᶜ∩closedBall x (fourRadius n))/(P j).gradient.mass (closedBall x (fourRadius n))<ENNReal.ofReal (η j) ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖(P j).gradient.polar y-(P j).gradient.polar x‖ ∂(P j).gradient.mass)/
        (P j).gradient.mass (closedBall x (fourRadius n))<ENNReal.ofReal (η j):=
    actual_good_blowup_selection (P j).gradient (P j).Emeas (P j).Emass (hη j) (P j).k₀
  choose x n hx hn he hm hDouble hBad hPolar using sel
  let r:=fun j=>fourRadius (n j)
  have hr(j:ℕ):0<r j:=fourRadius_pos _
  let M:=fun j=>(P j).gradient.mass (closedBall (x j) (r j))
  have hM0(j:ℕ):M j≠0:=(hm j).ne'
  have hMt(j:ℕ):M j≠⊤:=by letI:IsFiniteMeasure (P j).gradient.mass:=⟨(P j).gradient.finite⟩;exact measure_ne_top _ _
  have hMpos(j:ℕ):0<(M j).toReal:=ENNReal.toReal_pos (hM0 j) (hMt j)
  let a:=fun j=>normalizationScale (P j).gradient (x j) (r j)
  have ha(j:ℕ):0<a j:=normalizationScale_pos (P j).gradient (x j) (hr j) (hm j)
  let T:=fun j=>rescaleHomeo (x j) (r j) (hr j).ne'
  let v:=fun j=>rescaleDatum (P j).u (x j) (r j) (a j) 0 (hr j).ne'
  let G:∀ j,PolarGradient univ (v j):=fun j=>normalizedPolar (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  let A:=fun j=>T j ⁻¹' (P j).E
  let L:=fun j y=>(P j).L (T j y)/(a j)
  let es:=fun j=>(P j).gradient.polar (x j)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let c:=q.toReal
  have hq0:q≠0:=by unfold q;apply ENNReal.inv_ne_zero.mpr;norm_num
  have hqt:q≠⊤:=by unfold q;apply ENNReal.inv_ne_top.mpr;norm_num
  have hc:0<c:=ENNReal.toReal_pos hq0 hqt
  have hmassUp(j:ℕ):(G j).mass (ball 0 1) ≤ 1:=normalizedPolar_ball_mass_up (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  have hmassLow(j:ℕ):c ≤ ((G j).mass (ball 0 (1/2))).toReal:=by
    letI:IsFiniteMeasure (G j).mass:=⟨(G j).finite⟩
    have HD:q*M j ≤ (P j).gradient.mass (closedBall (x j) (r j/4)):=by simpa only [r,fourRadius_succ] using hDouble j
    exact ENNReal.toReal_mono (measure_ne_top _ _) (normalizedPolar_ball_mass_low (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) HD)
  have hBadT:Tendsto (fun j=>(G j).mass (ball 0 1\A j)) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g:=fun _=>0) (h:=fun j=>ENNReal.ofReal (η j)) _ (fun _=>zero_le _) _
    · simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hηT
    · intro j
      exact (normalizedPolar_bad_mass (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) (P j).Emeas).trans (hBad j).le
  have hPolarT:Tendsto (fun j=>∫ y in ball 0 1,‖(G j).polar y-es j‖ ∂(G j).mass) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hηT
    intro j
    apply le_of_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (hη j)).mp
    exact (normalizedPolar_error (P j).localIntegrable (P j).gradient (x j) (es j) (hr j) (hm j)).trans_lt (hPolar j)
  apply no_normalized_bad_sequence v G (fun j=>rescaleDatum_locallyIntegrable (P j).localIntegrable (x j) (hr j) (a j) 0) es he hα hc hmassUp hmassLow hPolarT
    A (fun j=>(P j).Emeas.preimage (T j).continuous.measurable) L
    (fun j y hy=>strongApproxValue_rescale (x j) y (hr j) (ha j) ((P j).approx (T j y) hy)) hBadT
    (fun j k=>η j*(dyadicRadius k/(dyadicRadius k)^d)) (fun k=>by simpa only [zero_mul] using hηT.mul_const (dyadicRadius k/(dyadicRadius k)^d))
  intro j y hy k z hz hyB
  let s:=dyadicRadius k
  have hs:0<s:=dyadicRadius_pos _
  have hsz:dist (T j z) (T j y) ≤ α*(r j*s):=by
    rw [rescaleHomeo_dist _ z y (hr j)]
    have H:=mul_le_mul_of_nonneg_left hz (hr j).le
    nlinarith
  have Hfail:ballAvg (P j).u (T j z) (r j*s) ≤ (P j).L (T j y)+η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal:=by
    have hindex:(P j).k₀ ≤ 2*n j+k:=by have H:=hn j;omega
    have HH:dyadicRadius (2*n j+k)=r j*s:=(fourRadius_mul_dyadic (n j) k).symm
    have H:=(P j).failure (T j y) hy (2*n j+k) hindex (T j z) (by rwa [HH])
    rwa [HH] at H
  have hMass:((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal ≤ (M j).toReal:=by
    apply ENNReal.toReal_mono (hMt j)
    apply measure_mono
    have H:ball (T j y) (4*(r j*s))⊆ball (x j) (r j):=by
      rw [show 4*(r j*s)=r j*(4*s) by ring,←rescaleHomeo_ball_image (x j) y (hr j) (4*s)]
      have HS:Set.MapsTo (T j) (ball y (4*s)) (ball (x j) (r j)):=by
        intro w hw
        have H':T j w∈T j '' ball (0:BVSpace d) 1:=⟨w,hyB hw,rfl⟩
        rw [rescaleHomeo_ball_image (x j) 0 (hr j) 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H'
        exact H'
      exact HS.image_subset
    exact H.trans ball_subset_closedBall
  have hCoeff:η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal/a j ≤ η j*(s/s^d):=by
    have H:=mul_le_mul_of_nonneg_left hMass (mul_nonneg (hη j).le (div_nonneg (mul_nonneg (hr j).le hs.le) (pow_nonneg (mul_nonneg (hr j).le hs.le) d)))
    apply (div_le_div_of_nonneg_right H (ha j).le).trans
    have E:η j*(r j*s/(r j*s)^d)*(M j).toReal/a j=η j*(s/s^d):=
      normalized_error_coefficient d (η j) (r j) s (M j).toReal (hr j) hs (hMpos j)
    exact le_of_eq E
  change ballAvg (v j) z s ≤ L j y+η j*(s/s^d)
  rw [rescaleDatum_ballAvg (P j).localIntegrable (x j) z (hr j) (ha j) hs]
  have H:=div_le_div_of_nonneg_right Hfail (ha j).le
  rw [add_div] at H
  exact H.trans (add_le_add_left hCoeff _)

end
end R136
