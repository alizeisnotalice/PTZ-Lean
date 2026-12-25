import R17.GeneralGlobalBV
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000

/-- True unrestricted-cardinality source global variation bound, with
literal arbitrary nonempty positive radius intervals and actual signed
BV data, not an assumed uniform family of finite-dimensional models. -/
theorem general_actual_global_BV (n:ℕ) (hd:2≤n+1) {B0 ρ δ:ℝ}
    (hB0:0≤B0)(hρ:0<ρ)(hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type*} [Nonempty I0]
      (F:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ) (hg:Integrable g volume)
      (G:R136.PolarGradient univ g) {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J),
      LocallyIntegrable (generalBand F g J) volume ∧
      ∃ K:R136.PolarGradient univ (generalBand F g J),
        K.mass univ≤ENNReal.ofReal C*G.mass univ:=by
  obtain ⟨C,hC,hSmooth⟩:=general_smooth_compact_interval_variation n hd hB0 hρ hδ
  refine ⟨3*((n+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro I0 _ F g hg G J hJn hJp hJc
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X (n+1)))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  rw [generalBand_ae_congr F he hJp]
  exact general_actual_global_BV_measurable n hd hB0 hρ hδ F hJn hJp hJc hC hSmooth hm hi
    (R136.polarGradient_ae_congr G he)

/-- Actual strong endpoint source value estimate in its equivalent
q-th moment form. The multiplicative constant is explicit and
depends only on d,B; the global variation also establishes measurability. -/
theorem general_actual_strong_endpoint (n:ℕ)(hd:2≤n+1) {B0 ρ δ:ℝ}
    (hB0:0≤B0)(hρ:0<ρ)(hδ:0<δ) {I0:Type*} [Nonempty I0]
    (F:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ) (hg:Integrable g volume)
    (G:R136.PolarGradient univ g) {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J):
    let d:=n+1
    let p:=R136.bvSobolevExponent d
    (∫⁻x,ENNReal.ofReal (|generalBand F g J x|^p) ∂volume)≤
      (ENNReal.ofReal (generalKernelBallRatio d B0))^p*
      ENNReal.ofReal ((2*((1+(1:ℝ))^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))*
      ∫⁻x,ENNReal.ofReal (|g x|^p) ∂volume:=by
  let d:=n+1
  let p:=R136.bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  have hratio:0≤generalKernelBallRatio d B0:=generalKernelBallRatio_nonneg hB0
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X d))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  have hfin:∀ᵐ x∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g' y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) (by norm_num : (0:ℝ)≤1) _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  rw [generalBand_ae_congr F he hJp]
  have H:=actual_maximal_strong_rpow hm.abs hi.abs (fun _=>abs_nonneg _) (by norm_num:(0:ℝ)≤1) hp
  change (∫⁻x,ENNReal.ofReal (|generalBand F g' J x|^p) ∂volume)≤_
  let C:=ENNReal.ofReal (generalKernelBallRatio d B0)^p
  have hh:(∫⁻x,ENNReal.ofReal (|generalBand F g' J x|^p) ∂volume)≤
      C*∫⁻x,ENNReal.ofReal ((maxReal 1 (fun y=>|g' y|) x)^p) ∂volume:=by
    rw [←lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (le_of_lt (zero_lt_one.trans hp)) ENNReal.ofReal_ne_top).ne]
    apply lintegral_mono_ae
    filter_upwards [hfin] with x hx
    have hA:=generalBand_abs_le_max F hρ.le hi hJp hJn x hx
    have H:=Real.rpow_le_rpow (abs_nonneg _) hA (le_of_lt (zero_lt_one.trans hp))
    refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
    have hM0:0 ≤ maxReal 1 (fun y=>|g' y|) x:=ENNReal.toReal_nonneg
    rw [Real.mul_rpow hratio hM0,ENNReal.ofReal_mul (Real.rpow_nonneg hratio _),
      ENNReal.ofReal_rpow_of_nonneg hratio (le_of_lt (zero_lt_one.trans hp))]
  refine hh.trans ((mul_le_mul_left' H C).trans_eq ?_)
  rw [←mul_assoc]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end
end R17
