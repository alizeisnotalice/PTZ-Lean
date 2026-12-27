import Caloric.PackingAsymptoticDimensions
import Caloric.PackingMass
import Caloric.ActualCoordinatePeriodicScale

/-! Hausdorff upper bound of the actual compact box intersection.
Source-only until primary receives the sole compiler again. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real

theorem packBox_ediam_bound {n:ℕ}(ω:PackPath n)(k:ℕ):
    ediam (packBox ω k)≤ENNReal.ofReal (((n:ℝ)+1)*packR n k):=by
  apply ediam_le_iff.2
  intro x hx y hy
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (packRect_dist_le (packR_pos n k).le hx hy)

theorem packSet_dimH_le {n:ℕ}(hn:0<n):dimH (packSet n)≤(n:ℝ≥0∞):=by
  apply dimH_le
  intro s hs
  by_contra! hsn
  have hsR:(n:ℝ)<(s:ℝ):=by exact_mod_cast hsn
  let δ(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (((n:ℝ)+1)*packR n k)
  let U(k:ℕ)(w:PackWord n k):Set (SpaceTime n):=packBox (packExtend w) k
  have hδ:Tendsto δ atTop (𝓝 0):=by
    simpa [δ] using ENNReal.tendsto_ofReal ((packR_tendsto_zero n).const_mul ((n:ℝ)+1))
  have hSmall(k:ℕ)(w:PackWord n k):ediam (U k w)≤δ k:=packBox_ediam_bound _ _
  have hSub(k:ℕ):packSet n⊆⋃w:PackWord n k,U k w:=by
    exact iInter_subset (packLevel n) k
  have hHaus:=MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum
    (s:ℝ) (packSet n) δ hδ U
    (Eventually.of_forall hSmall) (Eventually.of_forall hSub)
  let C:ℝ≥0∞:=ENNReal.ofReal (((n:ℝ)+1)^(s:ℝ))
  have hcost:∀ᶠ k in atTop,(∑w:PackWord n k,ediam (U k w)^(s:ℝ))≤C:=by
    filter_upwards [packCost_eventually_le_one n hsR] with k hk
    calc
      _≤∑w:PackWord n k,(δ k)^(s:ℝ):=
        Finset.sum_le_sum fun w _=>ENNReal.rpow_le_rpow (hSmall k w) s.2
      _=C*ENNReal.ofReal ((packP n k:ℝ)*(packR n k)^(s:ℝ)):=by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,δ,packWord_card]
        have hPow:=ENNReal.ofReal_rpow_of_nonneg
          (x:=((n:ℝ)+1)*packR n k) (p:=(s:ℝ))
          (mul_nonneg (by positivity) (packR_pos n k).le) s.2
        rw [hPow]
        unfold C
        rw [Real.mul_rpow (by positivity) (packR_pos n k).le,
          ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
        ac_rfl
      _≤C:=by
        simpa using mul_le_mul_right (show ENNReal.ofReal ((packP n k:ℝ)*(packR n k)^(s:ℝ))≤1 from by
          simpa using ENNReal.ofReal_le_ofReal hk) C
  have hlim:liminf (fun k=>∑w:PackWord n k,ediam (U k w)^(s:ℝ)) atTop≤C:=
    (liminf_le_liminf hcost).trans_eq (liminf_const C)
  exact ENNReal.ofReal_ne_top (top_unique (hs ▸ hHaus.trans hlim))

end Caloric.Actual
