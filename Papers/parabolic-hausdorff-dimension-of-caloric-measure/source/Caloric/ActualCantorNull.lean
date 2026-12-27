import Caloric.ActualSpatialCover
import Caloric.ActualStaticGapEndpoints
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Genuine spatial Cantor pieces are null, deduced from the exact
covering count at every radius. This proves zero deterministic-window
switch mass under the actual free Gaussian law. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Function Finset

def spatialOneScalarEquiv : Spatial 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := {
    toFun:=fun x=>x 0
    invFun:=fun t=>WithLp.toLp 2 (fun _:Fin 1=>t)
    left_inv:=fun x=>spatial_one_coord_injective rfl
    right_inv:=fun t=>rfl
    map_add':=fun _ _=>rfl
    map_smul':=fun _ _=>rfl }
  norm_map':=fun x=>by
    have h:=scalar_space_one_dist x 0
    change ‖x 0‖=‖x‖
    simpa [dist_eq_norm,Real.norm_eq_abs] using h.symm

lemma spatialOneScalarEquiv_preserving : MeasurePreserving spatialOneScalarEquiv volume volume :=
  spatialOneScalarEquiv.measurePreserving

lemma actual_rescaled_piece_volume_zero {ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    {k:ℕ}(hk:0<k)(e:Fin k→Bool):
    (volume:Measure ℝ) (rescaledCantorPiece ((1/2:ℝ)^18) ρ e)=0 := by
  let U:=rescaledCantorPiece ((1/2:ℝ)^18) ρ e
  have hB (v:ℝ)(hv:0<v)(hv1:v≤1): (volume:Measure ℝ) U≤ENNReal.ofReal (8*√v) := by
    obtain ⟨S,hS,hCard,hCov⟩:=actual_piece_cover_radius hρ hSmall hv hv1 hk e
    have hSub:U⊆⋃c∈S,Icc (c-v) (c+v) := by
      intro x hx;obtain ⟨c,hc,hxc⟩:=hCov x hx
      refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,?_⟩⟩
      exact ⟨by linarith [(abs_le.mp hxc).1],by linarith [(abs_le.mp hxc).2]⟩
    calc
      _≤volume (⋃c∈S,Icc (c-v) (c+v)):=measure_mono hSub
      _≤∑c∈S,volume (Icc (c-v) (c+v)):=measure_biUnion_finset_le _ _
      _≤ENNReal.ofReal (8*√v) := by
        simp only [Real.volume_Icc,show ∀c:ℝ,c+v-(c-v)=2*v from fun c=>by ring,sum_const,nsmul_eq_mul]
        rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hm := mul_le_mul_of_nonneg_right hCard (by positivity :0≤2*v)
        have he:4*v^(-1/8:ℝ)*(2*v)=8*v^(7/8:ℝ) := by
          calc
            _=8*(v^(-1/8:ℝ)*v^(1:ℝ)) := by rw [rpow_one];ring
            _=_ := by rw [←rpow_add hv];norm_num
        rw [he] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left (by rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_ge hv hv1 (by norm_num)) (by norm_num))
  apply le_antisymm _ bot_le
  have hlim:Tendsto (fun v:ℝ=>ENNReal.ofReal (8*√v)) (𝓝[>] 0) (𝓝 0) := by
    have hC : Continuous (fun v:ℝ=>ENNReal.ofReal (8*√v)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_sqrt)
    have hL := hC.continuousAt (x:=0) |>.tendsto
    have hL' := hL.mono_left (show 𝓝[>] (0:ℝ) ≤𝓝 0 from nhdsWithin_le_nhds)
    simpa using hL'
  change volume U≤(0:ℝ≥0∞)
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with v hv
  exact hB v hv.1 hv.2

end Caloric.Actual
