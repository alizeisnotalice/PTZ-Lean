import Caloric.ActualLocalImmediateTransfer
import Caloric.ActualCoordinatePeriodicScale

/-! Actual positive-lag immediate-return transport through all
source affine similarities and time orientation changes. The
general receiver requires true pathwise trajectory covariance
and exact canonical Wiener map, then transports strictly
positive lag by division by a positive scale. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

theorem actual_immediate_path_transport {n:ℕ}{c c':Clock}
    (A:SpaceTime n→SpaceTime n)(F:SpatialPath n→SpatialPath n)
    (hF:Measurable F)(hLaw:Measure.map F (wienerMeasure n)=wienerMeasure n)
    {d:ℝ≥0}(hd:0<d){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)
    (z:SpaceTime n)
    (hPath:∀p t,A (trajectory c z p (d*t))=trajectory c' (A z) (F p) t):
    wienerMeasure n (actualImmediateReturn c (A⁻¹' Ω) z)=
      wienerMeasure n (actualImmediateReturn c' Ω (A z)):=by
  let S:=actualImmediateReturn c' Ω (A z)
  have hS:MeasurableSet S:=actualImmediateReturn_measurable hΩ hΩC _
  have hEq:actualImmediateReturn c (A⁻¹' Ω) z=F⁻¹'S:=by
    ext p
    constructor
    · intro hp ε hε
      obtain ⟨u,hu,huε,hHit⟩:=hp (d*ε) (mul_pos hd hε)
      let t:=u/d
      have ht:0<t:=div_pos hu hd
      have he:d*t=u:=by unfold t;rw [mul_comm,div_mul_cancel₀ _ hd.ne']
      have hte:t≤ε:=by
        apply (div_le_iff₀ hd).2
        simpa [mul_comm] using huε
      refine ⟨t,ht,hte,?_⟩
      change trajectory c' (A z) (F p) t∉Ω
      rw [←hPath,he]
      exact hHit
    · intro hp ε hε
      obtain ⟨t,ht,htε,hHit⟩:=hp (ε/d) (div_pos hε hd)
      refine ⟨d*t,mul_pos hd ht,?_,?_⟩
      · have h:=mul_le_mul_right htε d
        rw [mul_comm d (ε/d),div_mul_cancel₀ _ hd.ne'] at h
        exact h
      · change A (trajectory c z p (d*t))∉Ω
        rwa [hPath]
  rw [hEq,←Measure.map_apply hF hS,hLaw]

theorem actual_immediate_translate {n:ℕ}(a:Spatial n)(b:ℝ)(c:Clock)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)(z:SpaceTime n):
    wienerMeasure n (actualImmediateReturn c (actualBlockTranslate a b ⁻¹' Ω) z)=
      wienerMeasure n (actualImmediateReturn c Ω (actualBlockTranslate a b z)):=by
  apply actual_immediate_path_transport (actualBlockTranslate a b) id measurable_id (Measure.map_id)
    (d:=1) one_pos hΩ hΩC z
  intro p t
  simpa using actualBlockTranslate_trajectory a b c z p t

theorem actual_immediate_reflect {n:ℕ}(L:ℝ)(c:Clock)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)(z:SpaceTime n):
    wienerMeasure n (actualImmediateReturn c (actualBlockReflect L ⁻¹' Ω) z)=
      wienerMeasure n (actualImmediateReturn (oppositeClock c) Ω (actualBlockReflect L z)):=by
  apply actual_immediate_path_transport (actualBlockReflect L) id measurable_id (Measure.map_id)
    (d:=1) one_pos hΩ hΩC z
  intro p t
  simpa using actualBlockReflect_trajectory L c z p t

theorem actualParabolicNormalize_trajectory_both {n:ℕ}{d:ℝ≥0}(hd:0<d)
    (c:Clock)(z:SpaceTime n)(p:SpatialPath n)(t:ℝ≥0):
    actualParabolicNormalize d (trajectory c z p (d*t))=
      trajectory c (actualParabolicNormalize d z) (spatialPathScale d p) t:=by
  cases c
  · apply Prod.ext
    · have h:=congrArg (Prod.fst:SpaceTime n→Spatial n) (actualParabolicNormalize_trajectory hd z p t)
      exact h
    · change timeMake ((timeValue z.2-((d*t:ℝ≥0):ℝ))/(d:ℝ))=
        timeMake (timeValue z.2/(d:ℝ)-(t:ℝ))
      rw [NNReal.coe_mul]
      congr 1
      field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne'] <;> ring
  · exact actualParabolicNormalize_trajectory hd z p t

theorem actual_immediate_scale {n:ℕ}{d:ℝ≥0}(hd:0<d)(c:Clock)
    {Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)(hΩC:Ωᶜ.Nonempty)(z:SpaceTime n):
    wienerMeasure n (actualImmediateReturn c (actualParabolicNormalize d ⁻¹' Ω) z)=
      wienerMeasure n (actualImmediateReturn c Ω (actualParabolicNormalize d z)):=
  actual_immediate_path_transport (actualParabolicNormalize d) (spatialPathScale d)
    (spatialPathScale_measurable d) (actual_wiener_scale (wienerLaw_actual n) hd.ne')
    hd hΩ hΩC z (fun p t=>actualParabolicNormalize_trajectory_both hd c z p t)

end Caloric.Actual
