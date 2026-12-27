import Caloric.ActualCoordinatePeriodicScale
import Caloric.ActualCutTimeNull

/-! Source spatial seams are genuinely disjoint from the
periodic Cantor carrier, and time seams carry zero hit mass.
Exact half-integer geometry, not a claim for arbitrary shifts.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

def actualPeriodicRealCarrier (C:Set ℝ):Set ℝ:=⋃j:ℤ,(fun x:ℝ=>x-(j:ℝ))⁻¹' C

theorem actualPeriodicRealCarrier_measurable {C:Set ℝ}(hC:MeasurableSet C):
    MeasurableSet (actualPeriodicRealCarrier C):=
  MeasurableSet.iUnion fun j=>hC.preimage (measurable_id.sub measurable_const)

theorem actualPeriodicRealCarrier_null {C:Set ℝ}(hC:MeasurableSet C)(hNull:(volume:Measure ℝ) C=0):
    (volume:Measure ℝ) (actualPeriodicRealCarrier C)=0:=by
  apply measure_iUnion_null
  intro j
  have hP:=measurePreserving_add_right (volume:Measure ℝ) (-(j:ℝ))
  have hM:MeasurePreserving (fun x:ℝ=>x-(j:ℝ)):=by simpa only [sub_eq_add_neg] using hP
  rw [←Measure.map_apply hM.measurable hC,hM.map_eq]
  exact hNull

theorem actualPeriodicRealCarrier_halfInteger_avoid {C:Set ℝ}(hC:C⊆Icc (-1/4:ℝ) 0)(k:ℤ):
    (k:ℝ)+1/2∉actualPeriodicRealCarrier C:=by
  intro h
  obtain ⟨j,hj⟩:=mem_iUnion.mp h
  have hh:=hC hj
  have hz:(k:ℝ)+1/2-(j:ℝ)∈Icc (-1/4:ℝ) 0:=hh
  have hLow:(k:ℝ)-(j:ℝ)> -1:=by linarith [hz.1]
  have hHigh:(k:ℝ)-(j:ℝ)<0:=by linarith [hz.2]
  have hL:(-1:ℤ)<k-j:=by exact_mod_cast hLow
  have hH:k-j<0:=by exact_mod_cast hHigh
  omega

theorem actualAbsorbingCantor_quarter {ρ:ℝ}(hρ:0≤ρ)(hρ3:ρ≤1/3):
    absorbingCantor ((1/2:ℝ)^18) ρ⊆Icc (-1/4:ℝ) 0:=by
  have hρ1:ρ<1:=by linarith
  rintro x ⟨e,rfl⟩
  have hT:=cantor_tail_bounds hρ hρ1 e 0
  simp only [Nat.add_zero,pow_zero] at hT
  unfold cantorValue
  have hB:(1:ℝ)/(1-ρ)≤3/2:=by
    apply (div_le_iff₀ (sub_pos.2 hρ1)).2
    linarith
  have hS:0≤∑'i,digit (e i)*ρ^i:=hT.1
  have hU:∑'i,digit (e i)*ρ^i≤3/2:=hT.2.trans hB
  constructor
  · nlinarith
  · exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) hS

theorem actualPeriodicObstacle_carrier {C:Set ℝ}{D:Set (SpaceTime 1)}
    (hD:∀z∈D,z.1 0∈C):
    ∀z∈actualPeriodicObstacle D,z.1 0∈actualPeriodicRealCarrier C:=by
  intro z hz
  obtain ⟨⟨j,m,b⟩,hi⟩:=mem_iUnion.mp hz
  obtain ⟨y,hy,rfl⟩:=hi
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  change (y.1 0+(j:ℝ))-(j:ℝ)∈C
  rw [add_sub_cancel_right]
  cases b
  · exact hD y (by simpa [actualPeriodicBase] using hy)
  · obtain ⟨w,hw,rfl⟩:y∈actualBlockReflect 15 '' D:=by simpa [actualPeriodicBase] using hy
    exact hD w hw

def actualScaledRealCarrier (C:Set ℝ)(d:ℝ≥0)(a:ℝ):Set ℝ:=
  (fun x:ℝ=>(x-a)/√(d:ℝ))⁻¹' actualPeriodicRealCarrier C

theorem actualScaledRealCarrier_measurable {C:Set ℝ}(hC:MeasurableSet C)(d:ℝ≥0)(a:ℝ):
    MeasurableSet (actualScaledRealCarrier C d a):=
  (actualPeriodicRealCarrier_measurable hC).preimage ((measurable_id.sub measurable_const).div_const _)

theorem actualScaledRealCarrier_null {C:Set ℝ}(hC:MeasurableSet C)(hNull:(volume:Measure ℝ) C=0)
    {d:ℝ≥0}(hd:0<d)(a:ℝ):
    (volume:Measure ℝ) (actualScaledRealCarrier C d a)=0:=by
  let b:ℝ:=(√(d:ℝ))⁻¹
  have hb:b≠0:=inv_ne_zero (sqrt_pos.2 hd).ne'
  let U:=actualPeriodicRealCarrier C
  have hU:MeasurableSet U:=actualPeriodicRealCarrier_measurable hC
  have hU0:(volume:Measure ℝ) U=0:=actualPeriodicRealCarrier_null hC hNull
  let V:=(fun x:ℝ=>b*x)⁻¹' U
  have hV:MeasurableSet V:=hU.preimage (measurable_const.mul measurable_id)
  have hV0:(volume:Measure ℝ) V=0:=by unfold V;rw [Real.volume_preimage_mul_left hb,hU0,mul_zero]
  have hP:=measurePreserving_add_right (volume:Measure ℝ) (-a)
  have he:actualScaledRealCarrier C d a=(fun x:ℝ=>x+ -a)⁻¹' V:=by
    ext x
    change ((x-a)/√(d:ℝ)∈U)↔(b*(x+ -a)∈U)
    rw [div_eq_mul_inv,sub_eq_add_neg,mul_comm]
  rw [he,←Measure.map_apply hP.measurable hV,hP.map_eq,hV0]

theorem actualSourceScaledPeriodic_carrier {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)
    {D:Set (SpaceTime 1)}{C:Set ℝ}(hD:∀z∈D,z.1 0∈C):
    ∀z∈actualSourceScaledPeriodic i d a D,z.1 i∈actualScaledRealCarrier C d a:=by
  intro z hz
  rw [actualSourceScaledPeriodic_membership i hd] at hz
  exact actualPeriodicObstacle_carrier hD _ hz

theorem actualSourceScaledPeriodic_spatial_seam {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a:ℝ)
    {D:Set (SpaceTime 1)}{C:Set ℝ}(hC:C⊆Icc (-1/4:ℝ) 0)(hD:∀z∈D,z.1 0∈C)
    (k:ℤ){z:SpaceTime (n+1)}(hSeam:z.1 i=a+√(d:ℝ)*((k:ℝ)+1/2)):
    z∉actualSourceScaledPeriodic i d a D:=by
  intro hz
  have h:=actualSourceScaledPeriodic_carrier i hd a hD z hz
  change (z.1 i-a)/√(d:ℝ)∈actualPeriodicRealCarrier C at h
  rw [hSeam,show a+√(d:ℝ)*((k:ℝ)+1/2)-a=√(d:ℝ)*((k:ℝ)+1/2) by ring,
    mul_comm] at h
  have he:((k:ℝ)+1/2)*√(d:ℝ)/√(d:ℝ)=(k:ℝ)+1/2:=mul_div_cancel_right₀ _ (sqrt_pos.2 (show 0<(d:ℝ) from hd)).ne'
  rw [he] at h
  exact actualPeriodicRealCarrier_halfInteger_avoid hC k h

theorem actualSourceScaledPeriodic_time_seam_null {n:ℕ}(i:Fin (n+1)){d:ℝ≥0}(hd:0<d)(a t:ℝ)
    {D:Set (SpaceTime 1)}{C:Set ℝ}(hC:MeasurableSet C)(hNull:(volume:Measure ℝ) C=0)
    (hD:∀z∈D,z.1 0∈C)(c:Clock){Ω:Set (SpaceTime (n+1))}(hΩ:IsOpen Ω)
    {z:SpaceTime (n+1)}(hz:z∈Ω):
    caloricMeasure (wienerMeasure (n+1)) c Ω z
      (actualSourceScaledPeriodic i d a D∩{y|timeValue y.2=t})=0:=by
  let R:=actualScaledRealCarrier C d a
  have hR:MeasurableSet R:=actualScaledRealCarrier_measurable hC d a
  have hR0:(volume:Measure ℝ) R=0:=actualScaledRealCarrier_null hC hNull hd a
  let S:Set (Spatial (n+1)):={x|x i∈R}
  have hS:MeasurableSet S:=(PiLp.continuous_apply 2 _ i).measurable hR
  have hS0:(volume:Measure (Spatial (n+1))) S=0:=actual_coordinate_null_carrier i hR hR0
  apply measure_mono_null _ (actual_cut_time_null c hΩ hz hS hS0 t)
  intro y hy
  exact ⟨actualSourceScaledPeriodic_carrier i hd a hD y hy.1,hy.2⟩

end Caloric.Actual
