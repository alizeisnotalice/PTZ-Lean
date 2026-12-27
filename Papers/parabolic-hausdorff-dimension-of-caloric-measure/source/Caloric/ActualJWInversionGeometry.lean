import Caloric.ActualJWConformalHarmonic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Bounded

/-! Actual Möbius inversion sends the interior pole to infinity.
Complement of the punctured exterior is compact with an interior
ball about zero if the original domain is bounded. Infinity chart
at zero is exactly D-x. Source-only. -/
noncomputable section
open scoped Topology NNReal ENNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Complex MeasureTheory Real
set_option maxHeartbeats 1200000

theorem jwInvertBack_around (x z:ℂ):jwInvertBack x (jwInvertAround x z)=z:=by
  simp [jwInvertBack,jwInvertAround]
theorem jwInvertAround_back (x w:ℂ):jwInvertAround x (jwInvertBack x w)=w:=by
  simp [jwInvertBack,jwInvertAround]

theorem jwInvertAround_measurable (x:ℂ):Measurable (jwInvertAround x):=
  (measurable_id.sub measurable_const).inv

theorem jwInvertBack_measurable (x:ℂ):Measurable (jwInvertBack x):=
  measurable_const.add measurable_inv

def jwInvertedExterior (D:Set ℂ)(x:ℂ):Set ℂ:=
  {w|w≠0∧jwInvertBack x w∈D}

def jwInvertedCompact (D:Set ℂ)(x:ℂ):Set ℂ:=
  (jwInvertedExterior D x)ᶜ

theorem jwInvertedExterior_open {D:Set ℂ}(hD:IsOpen D)(x:ℂ):
    IsOpen (jwInvertedExterior D x):=by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have hw0:w≠0:=hw.1
  have hC:ContinuousAt (jwInvertBack x) w:=(jwInvertBack_analyticAt hw0).continuousAt
  have hNear:jwInvertBack x ⁻¹' D∈𝓝 w:=hC.preimage_mem_nhds (hD.mem_nhds hw.2)
  exact inter_mem (isOpen_compl_singleton.mem_nhds hw0) hNear

theorem jwInvertedCompact_closed {D:Set ℂ}(hD:IsOpen D)(x:ℂ):IsClosed (jwInvertedCompact D x):=
  (jwInvertedExterior_open hD x).isClosed_compl

theorem jwInvertedExterior_image_eq {D:Set ℂ}(x:ℂ):
    jwInvertedExterior D x=jwInvertAround x '' (D\{x}):=by
  ext w
  constructor
  · intro hw
    refine ⟨jwInvertBack x w,⟨hw.2,?_⟩,jwInvertAround_back x w⟩
    change jwInvertBack x w≠x
    intro he
    have hw' := congrArg (jwInvertAround x) he
    rw [jwInvertAround_back] at hw'
    exact hw.1 (by simpa [jwInvertAround] using hw')
  · rintro ⟨z,⟨hz,hzx⟩,rfl⟩
    refine ⟨?_,?_⟩
    · exact inv_ne_zero (sub_ne_zero.mpr hzx)
    · rw [jwInvertBack_around]
      exact hz

theorem jwInvertedCompact_bounded {D:Set ℂ}(hD:IsOpen D){x:ℂ}(hx:x∈D):
    Bornology.IsBounded (jwInvertedCompact D x):=by
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hD x hx
  apply (isBounded_closedBall (x:=(0:ℂ)) (r:=1/r)).subset
  intro w hw
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  have hw0:w≠0:=by
    intro h0
    rw [h0,norm_zero] at h
    linarith [one_div_pos.mpr hr]
  have hBack:jwInvertBack x w∈ball x r:=by
    rw [mem_ball,dist_eq_norm,jwInvertBack,show x+w⁻¹-x=w⁻¹ by ring,norm_inv]
    have hn:0<‖w‖:=norm_pos_iff.mpr hw0
    apply (inv_lt_iff_one_lt_mul₀ hn).2
    have hh:1<‖w‖*r:=(div_lt_iff₀ hr).1 h
    simpa only [mul_comm] using hh
  exact hw ⟨hw0,hBall hBack⟩

theorem jwInvertedCompact_compact {D:Set ℂ}(hD:IsOpen D){x:ℂ}(hx:x∈D):
    IsCompact (jwInvertedCompact D x):=
  (isCompact_iff_isClosed_bounded).2
    ⟨jwInvertedCompact_closed hD x,jwInvertedCompact_bounded hD hx⟩

theorem jwInvertedCompact_has_inner_ball {D:Set ℂ}(hBound:Bornology.IsBounded D)(x:ℂ):
    ∃r:ℝ,0<r∧ball 0 r⊆jwInvertedCompact D x:=by
  obtain ⟨R,hR,hRD⟩:=hBound.subset_ball_lt 1 x
  have hRp:0<R:=by linarith
  refine ⟨1/R,by positivity,?_⟩
  intro w hw
  intro hExt
  have hNorm:‖w‖<1/R:=by simpa [mem_ball,dist_zero_right] using hw
  have hW:0<‖w‖:=norm_pos_iff.mpr hExt.1
  have ht:jwInvertBack x w∈ball x R:=hRD hExt.2
  rw [mem_ball,dist_eq_norm,jwInvertBack,show x+w⁻¹-x=w⁻¹ by ring,norm_inv] at ht
  have h1:‖w‖*R<1:=(lt_div_iff₀ hRp).1 hNorm
  have h2:1<R*‖w‖:=(inv_lt_iff_one_lt_mul₀ hW).1 ht
  nlinarith

/-- Actual finite coordinate chart centered at infinity (inversion
coordinate). The exterior admits infinity because K is bounded. -/
def jwInfinityChart (K:Set ℂ):Set ℂ:=
  {z|z=0∨z⁻¹∉K}

theorem jwInfinityChart_original {D:Set ℂ}{x:ℂ}(hx:x∈D):
    jwInfinityChart (jwInvertedCompact D x)=(fun z:ℂ=>x+z) ⁻¹' D:=by
  ext z
  by_cases hz:z=0
  · subst z
    simp [jwInfinityChart,hx]
  · constructor
    · rintro (h|h)
      · exact (hz h).elim
      · have hE:z⁻¹∈jwInvertedExterior D x:=not_not.mp h
        change x+z∈D
        simpa [jwInvertBack] using hE.2
    · intro h
      apply Or.inr
      apply not_not.mpr
      exact ⟨inv_ne_zero hz,by simpa [jwInvertBack] using h⟩

theorem jwInfinityChart_open {D:Set ℂ}(hD:IsOpen D){x:ℂ}(hx:x∈D):
    IsOpen (jwInfinityChart (jwInvertedCompact D x)):=by
  rw [jwInfinityChart_original hx]
  exact hD.preimage (continuous_const.add continuous_id)

theorem jwInfinityChart_bounded {D:Set ℂ}(hB:Bornology.IsBounded D){x:ℂ}(hx:x∈D):
    Bornology.IsBounded (jwInfinityChart (jwInvertedCompact D x)):=by
  rw [jwInfinityChart_original hx]
  obtain ⟨R,hR⟩:=hB.subset_ball x
  exact (isBounded_ball (x:=(0:ℂ)) (r:=R)).subset (fun z hz=>by
    have h:=hR hz
    simpa [mem_ball,dist_eq_norm,show x+z-x=z by ring] using h)

theorem jwInvertBack_lipschitzOn (x:ℂ){r:ℝ}(hr:0<r):
    LipschitzOnWith ((1/r^2).toNNReal) (jwInvertBack x) {w|r≤‖w‖}:=by
  apply LipschitzOnWith.of_dist_le_mul
  intro w hw z hz
  have hwR:0<‖w‖:=hr.trans_le hw
  have hzR:0<‖z‖:=hr.trans_le hz
  have hw0:w≠0:=norm_pos_iff.mp hwR
  have hz0:z≠0:=norm_pos_iff.mp hzR
  rw [dist_eq_norm,dist_eq_norm,jwInvertBack,jwInvertBack,add_sub_add_left_eq_sub,inv_sub_inv hw0 hz0,
    norm_div,norm_mul,norm_sub_rev,Real.coe_toNNReal _ (by positivity)]
  have hP:r^2≤‖w‖*‖z‖:=by
    rw [pow_two]
    exact mul_le_mul hw hz hr.le hwR.le
  calc
    _≤‖w-z‖/r^2:=div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr) hP
    _=_:=by ring

end Caloric.Actual
