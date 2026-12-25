import R210.ActualPolygonEdges
import R210.ActualBand
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1700000

def diskSymbol:Symbol:=⟨(closedBall (0:Plane) 1).indicator (fun _=>1),
  measurable_const.indicator measurableSet_closedBall,⟨1,fun ξ=>by by_cases h:ξ∈closedBall (0:Plane) 1 <;> simp [h]⟩⟩

theorem disk_polygon_diff_volume {N:ℕ} (hN:3≤N) (α:ℝ):
    volume (closedBall (0:Plane) 1\polygon N α)≤ENNReal.ofReal (Real.pi^3/(N:ℝ)^2):=by
  have hA:=apothem_pos hN
  have hD:closedBall (0:Plane) 1\polygon N α⊆closedBall (0:Plane) 1\closedBall 0 (apothem N):=
    diff_subset_diff_right (inner_disk_subset N α)
  refine (measure_mono hD).trans ?_
  rw [measure_diff (closedBall_subset_closedBall (apothem_le_one N)) measurableSet_closedBall.nullMeasurableSet
    ((isCompact_closedBall (0:Plane) (apothem N)).measure_ne_top)]
  rw [EuclideanSpace.volume_closedBall_fin_two,EuclideanSpace.volume_closedBall_fin_two]
  rw [←ENNReal.ofReal_pow (by norm_num:0≤(1:ℝ)),←ENNReal.ofReal_pow hA.le,
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  rw [←ENNReal.ofReal_sub]
  · apply ENNReal.ofReal_le_ofReal
    unfold apothem
    have hSin:|Real.sin (Real.pi/(N:ℝ))|≤|Real.pi/(N:ℝ)|:=Real.abs_sin_le_abs
    have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
    rw [abs_of_pos (div_pos Real.pi_pos hn)] at hSin
    have hSq:=pow_le_pow_left₀ (abs_nonneg _) hSin 2
    rw [sq_abs,div_pow] at hSq
    have hTrig:=Real.sin_sq_add_cos_sq (Real.pi/(N:ℝ))
    calc
      _=Real.pi*(Real.sin (Real.pi/(N:ℝ)))^2:=by
        rw [←show 1-(Real.cos (Real.pi/(N:ℝ)))^2=(Real.sin (Real.pi/(N:ℝ)))^2 by linarith]
        ring
      _≤Real.pi*(Real.pi^2/(N:ℝ)^2):=mul_le_mul_of_nonneg_left hSq Real.pi_pos.le
      _=_:=by ring
  · nlinarith [apothem_le_one N,hA,Real.pi_pos,mul_nonneg Real.pi_pos.le (show 0≤1-apothem N^2 by nlinarith [apothem_le_one N,hA])]

lemma disk_polygon_difference_fn {N:ℕ} (hN:3≤N) (α:ℝ) (ξ:Plane):
    diskSymbol ξ-polygonSymbol N α ξ=(closedBall (0:Plane) 1\polygon N α).indicator (fun _=>1) ξ:=by
  have H:=polygon_subset_disk hN α
  by_cases hD:ξ∈closedBall (0:Plane) 1 <;> by_cases hP:ξ∈polygon N α
  · simp [diskSymbol,polygonSymbol,hD,hP]
  · simp [diskSymbol,polygonSymbol,hD,hP]
  · exact (hD (H hP)).elim
  · simp [diskSymbol,polygonSymbol,hD,hP]

end
end R210.Actual
