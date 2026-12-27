import Caloric.ActualJWPaddedColorCells
import Caloric.ActualJWInfinitySupport

/-! Explicit physical complex coordinates of the normalized minimum
grid, placing the compact interior reference at the anchor cell center.
This is a genuine affine map, not a purely combinatorial grid.
Source-only. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Complex
set_option maxHeartbeats 1200000

def jwGridChart (ρ:ℝ)(z:ℂ):Fin 2→ℝ:=
  fun i=>Fin.cases (z.re/ρ+1/2) (fun _=>z.im/ρ+1/2) i

def jwGridUnchart (ρ:ℝ)(x:Fin 2→ℝ):ℂ:=
  ⟨ρ*(x 0-1/2),ρ*(x 1-1/2)⟩

theorem jwGridChart_zero (ρ:ℝ):jwGridChart ρ 0=fun _=>1/2:=by
  funext i
  fin_cases i
  · change (0:ℂ).re/ρ+1/2=1/2
    simp
  · change (0:ℂ).im/ρ+1/2=1/2
    simp

theorem jwGridChart_coord_zero (ρ:ℝ)(z:ℂ):jwGridChart ρ z 0=z.re/ρ+1/2:=rfl
theorem jwGridChart_coord_one (ρ:ℝ)(z:ℂ):jwGridChart ρ z 1=z.im/ρ+1/2:=rfl

theorem jwGridChart_continuous (ρ:ℝ):Continuous (jwGridChart ρ):=by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun z:ℂ=>z.re/ρ+1/2)
    fun_prop
  · change Continuous (fun z:ℂ=>z.im/ρ+1/2)
    fun_prop

theorem jwGridUnchart_continuous (ρ:ℝ):Continuous (jwGridUnchart ρ):=by
  have hEq:jwGridUnchart ρ=(fun x:Fin 2→ℝ=>
      ((ρ*(x 0-1/2):ℝ):ℂ)+((ρ*(x 1-1/2):ℝ):ℂ)*I):=by
    funext x
    apply Complex.ext <;> simp [jwGridUnchart]
  rw [hEq]
  fun_prop

theorem jwGridUnchart_chart {ρ:ℝ}(hρ:ρ≠0)(z:ℂ):
    jwGridUnchart ρ (jwGridChart ρ z)=z:=by
  apply Complex.ext
  · change ρ*(z.re/ρ+1/2-1/2)=z.re
    field_simp [hρ] <;> ring
  · change ρ*(z.im/ρ+1/2-1/2)=z.im
    field_simp [hρ] <;> ring

theorem jwGridChart_unchart {ρ:ℝ}(hρ:ρ≠0)(x:Fin 2→ℝ):
    jwGridChart ρ (jwGridUnchart ρ x)=x:=by
  funext i
  fin_cases i
  · change ρ*(x 0-1/2)/ρ+1/2=x 0
    field_simp [hρ] <;> ring
  · change ρ*(x 1-1/2)/ρ+1/2=x 1
    field_simp [hρ] <;> ring

theorem jwGridChartImage_back {ρ:ℝ}(hρ:ρ≠0)(E:Set ℂ):
    jwGridUnchart ρ '' (jwGridChart ρ '' E)=E:=by
  rw [Set.image_image]
  have he:jwGridUnchart ρ∘jwGridChart ρ=id:=funext (jwGridUnchart_chart hρ)
  change (jwGridUnchart ρ∘jwGridChart ρ) '' E=E
  rw [he,image_id]

theorem jwGridChart_far {ρ r:ℝ}(hρ:0<ρ)
    (z:ℂ)(hz:r≤‖z‖)(k:ℕ)(hSmall:2*((k:ℝ)+2)*ρ≤r):
    ∃i:Fin 2,(k:ℝ)+2≤|jwGridChart ρ z i-(1/2:ℝ)|:=by
  by_contra! h
  have h0:=h 0
  have h1:=h 1
  rw [jwGridChart_coord_zero,show z.re/ρ+1/2-1/2=z.re/ρ by ring,abs_div,abs_of_pos hρ] at h0
  rw [jwGridChart_coord_one,show z.im/ρ+1/2-1/2=z.im/ρ by ring,abs_div,abs_of_pos hρ] at h1
  have h0':|z.re|<((k:ℝ)+2)*ρ:=(div_lt_iff₀ hρ).1 h0
  have h1':|z.im|<((k:ℝ)+2)*ρ:=(div_lt_iff₀ hρ).1 h1
  have hh:=Complex.norm_le_abs_re_add_abs_im z
  linarith

theorem jwGridChart_pad_inside_anchor {ρ:ℝ}(hρ:0<ρ)(N:ℕ):
    jwGridChart ρ '' closedBall 0 (ρ/4)⊆(JWGridSquare.anchor N).cell:=by
  rintro x ⟨z,hz,rfl⟩
  have hn:‖z‖≤ρ/4:=by simpa [mem_closedBall,dist_zero_right] using hz
  have hr:=Complex.abs_re_le_norm z
  have hi:=Complex.abs_im_le_norm z
  intro i
  have hU:(JWGridSquare.anchor N).unitSide=1:=JWGridSquare.fine_side N (fun _=>0)
  have hI:(JWGridSquare.anchor N).index i=0:=rfl
  change ((((JWGridSquare.anchor N).index i-(0:ℤ))*(JWGridSquare.anchor N).unitSide:ℤ):ℝ)≤
      jwGridChart ρ z i ∧ jwGridChart ρ z i<
        ((((JWGridSquare.anchor N).index i+(0:ℤ)+1)*(JWGridSquare.anchor N).unitSide:ℤ):ℝ)
  rw [hI,hU]
  norm_num
  fin_cases i
  · change 0≤z.re/ρ+1/2∧z.re/ρ+1/2<1
    have hA:=abs_le.mp (hr.trans hn)
    have h0:-(1/4:ℝ)≤z.re/ρ:=(le_div_iff₀ hρ).2 (by linarith [hA.1])
    have h1:z.re/ρ≤1/4:=(div_le_iff₀ hρ).2 (by linarith [hA.2])
    constructor <;> linarith
  · change 0≤z.im/ρ+1/2∧z.im/ρ+1/2<1
    have hA:=abs_le.mp (hi.trans hn)
    have h0:-(1/4:ℝ)≤z.im/ρ:=(le_div_iff₀ hρ).2 (by linarith [hA.1])
    have h1:z.im/ρ≤1/4:=(div_le_iff₀ hρ).2 (by linarith [hA.2])
    constructor <;> linarith

end Caloric.Actual
