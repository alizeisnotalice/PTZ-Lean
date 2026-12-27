import Caloric.ActualDensityCarrier

/-! Dimension from genuine finite geometric-radius covers. Exact
critical exponent is allowed: uniform total Hausdorff cost suffices,
without claiming critical Hausdorff nullity. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1200000

theorem actual_geometric_cover_dim {X:Type*}[MetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]
    {S:Set X}{ρ R D Q:ℝ}{s:ℝ≥0}
    (hρ:0<ρ)(hρ1:ρ<1)(hR:0<R)(hD:0≤D)(hQ:0≤Q)
    (hBalance:Q*ρ^(s:ℝ)≤1)
    {I:ℕ→Type*}[∀k,Fintype (I k)](center:∀k,I k→X)
    (hCard:∀k,(Fintype.card (I k):ℝ)≤D*Q^k)
    (hCover:∀k,S⊆⋃i:I k,ball (center k i) (R*ρ^k)):
    dimH S≤(s:ℝ≥0∞):=by
  let r(k:ℕ):ℝ:=R*ρ^k
  let U(k:ℕ)(i:I k):Set X:=ball (center k i) (r k)
  let δ(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (10*r k)
  have hδ:Tendsto δ atTop (𝓝 0):=by
    have hR0:Tendsto r atTop (𝓝 0):=by
      simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ1).const_mul R
    simpa [δ] using ENNReal.tendsto_ofReal (hR0.const_mul (10:ℝ))
  have hSmall(k:ℕ)(i:I k):ediam (U k i)≤δ k:=
    by
      have hr:0≤r k:=by unfold r;positivity
      have he:ball (center k i) (r k)=ball (center k i) (5*(r k/5)):=by congr 1;ring
      unfold U
      rw [he]
      apply (enlarged_ball_ediam_le (show 0≤r k/5 from by positivity)).trans
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hHaus:=MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (s:ℝ) S δ hδ U (Eventually.of_forall hSmall) (Eventually.of_forall hCover)
  let C:=ENNReal.ofReal (D*(10*R)^(s:ℝ))
  have hCost(k:ℕ):(∑i:I k,ediam (U k i)^(s:ℝ))≤C:=by
    have hterm(i:I k):ediam (U k i)^(s:ℝ)≤(δ k)^(s:ℝ):=
      ENNReal.rpow_le_rpow (hSmall k i) s.2
    have hReal:(Fintype.card (I k):ℝ)*(10*r k)^(s:ℝ)≤D*(10*R)^(s:ℝ):=by
      calc
        _≤D*Q^k*(10*r k)^(s:ℝ):=mul_le_mul_of_nonneg_right (hCard k) (Real.rpow_nonneg (by unfold r;positivity) _)
        _=D*(10*R)^(s:ℝ)*(Q*ρ^(s:ℝ))^k:=by
          unfold r
          rw [←mul_assoc (10:ℝ) R,Real.mul_rpow (by positivity :0≤10*R) (pow_nonneg hρ.le k),
            ←Real.rpow_natCast_mul hρ.le,mul_comm (k:ℝ),
            Real.rpow_mul hρ.le,Real.rpow_natCast,mul_pow]
          ring
        _≤D*(10*R)^(s:ℝ):=mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (mul_nonneg hQ (Real.rpow_nonneg hρ.le _)) hBalance)
    calc
      _≤∑i:I k,(δ k)^(s:ℝ):=Finset.sum_le_sum fun i _=>hterm i
      _=ENNReal.ofReal ((Fintype.card (I k):ℝ)*(10*r k)^(s:ℝ)):=by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,δ,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        congr 1
        exact (ENNReal.ofReal_rpow_of_nonneg (x:=10*r k) (p:=(s:ℝ))
          (by unfold r;positivity) (show 0≤(s:ℝ) from s.2))
      _≤C:=ENNReal.ofReal_le_ofReal hReal
  have hlim:liminf (fun k=>∑i:I k,ediam (U k i)^(s:ℝ)) atTop≤C:=
    (liminf_le_liminf (Eventually.of_forall hCost)).trans_eq (liminf_const C)
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hHaus.trans hlim))

end Caloric.Actual
