import Caloric.ActualJWDiscEquilibriumDerivative
import Caloric.ActualJWStarRegion
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform radial and full-gradient bounds on a genuine compact
circular collar. The collar width is allowed to depend on the
actual configuration; the two gradient constants do not.
This is enough to select arbitrarily near-boundary positive smooth
levels strictly enclosing every physical disk. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 1600000

theorem jw_radial_gradient_uniform_collar (G:ℂ→ℝ)(c:ℂ){r a b:ℝ}
    (hr:0<r)(ha:0<a)(hb:0<b)
    (hSmooth:ContDiffOn ℝ 2 G (jwAnnulus c (r/2) (2*r)))
    (hBound:∀e:jwUnitDirections,a≤fderiv ℝ G (c+r • e.val) e.val ∧
      ‖fderiv ℝ G (c+r • e.val)‖≤b):
    ∃d>0,d≤r/4 ∧ ∀e:jwUnitDirections,∀t∈Icc r (r+d),
      a/2≤fderiv ℝ G (c+t • e.val) e.val ∧
      ‖fderiv ℝ G (c+t • e.val)‖≤2*b:=by
  let S:=jwAnnulus c (r/2) (2*r)
  let F:=fderiv ℝ G
  let D:ℂ→ℝ:=fun z=>F z (jwUnitFromCenter c z).val
  let N:ℂ→ℝ:=fun z=>‖F z‖
  have hS:IsOpen S:=jwAnnulus_open c _ _
  have hFC:ContinuousOn F S:=hSmooth.continuousOn_fderiv_of_isOpen hS (by norm_num)
  have hUnitC:ContinuousOn (fun z=>(jwUnitFromCenter c z).val) S:=by
    intro z hz
    have hR:=(jwAnnulus_mem c z (r/2) (2*r)).mp hz
    have hNe:z≠c:=by intro he;rw [he,sub_self,norm_zero] at hR;linarith
    exact (continuous_subtype_val.continuousAt.comp (jwUnitFromCenter_continuousAt hNe)).continuousWithinAt
  have hDC:ContinuousOn D S:=hFC.clm_apply hUnitC
  have hNC:ContinuousOn N S:=hFC.norm
  let U: Set ℂ:=(S∩D ⁻¹' Ioi (a/2))∩(S∩N ⁻¹' Iio (2*b))
  have hU:IsOpen U:=(hDC.isOpen_inter_preimage hS isOpen_Ioi).inter
    (hNC.isOpen_inter_preimage hS isOpen_Iio)
  have hSU:sphere c r⊆U:=by
    intro z hz
    have hN:‖z-c‖=r:=by simpa [mem_sphere,dist_eq_norm] using hz
    have hNe:z≠c:=by intro he;rw [he,sub_self,norm_zero] at hN;exact hr.ne' hN.symm
    let e:=jwUnitFromCenter c z
    have he:z=c+r • e.val:=by simpa only [hN] using (jwUnitFromCenter_reconstruct hNe)
    have hzS:z∈S:=(jwAnnulus_mem c z _ _).mpr (by rw [hN];constructor <;> linarith)
    have hB:=hBound e
    have hD:a≤D z:=by
      change a≤fderiv ℝ G z e.val
      rw [he]
      exact hB.1
    have hNorm:N z≤b:=by
      change ‖fderiv ℝ G z‖≤b
      rw [he]
      exact hB.2
    exact ⟨⟨hzS,by exact (half_lt_self ha).trans_le hD⟩,
      ⟨hzS,by exact hNorm.trans_lt (show b<2*b by linarith only [hb])⟩⟩
  obtain ⟨δ,hδ,hUδ⟩:=(isCompact_sphere c r).exists_cthickening_subset_open hU hSU
  let d:=min (r/4) (δ/2)
  have hd:0<d:=lt_min (by positivity) (half_pos hδ)
  refine ⟨d,hd,min_le_left _ _,?_⟩
  intro e t ht
  have ht0:0<t:=hr.trans_le ht.1
  let y:=c+r • e.val
  let z:=c+t • e.val
  have hy:y∈sphere c r:=by simpa [mem_sphere,dist_eq_norm,y] using jwPolar_norm c e hr.le
  have hDist:dist z y≤δ:=by
    rw [dist_eq_norm,show z-y=(t-r) • e.val by change c+(t:ℂ)*e.val-(c+(r:ℂ)*e.val)=((t-r:ℝ):ℂ)*e.val;push_cast;ring,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.1),e.property,mul_one]
    have hh:d≤δ/2:=min_le_right _ _
    linarith only [ht.2,hh,hδ]
  have hzU:z∈U:=hUδ (mem_cthickening_of_dist_le z y δ _ hy hDist)
  have hDz:a/2<D z:=hzU.1.2
  have hNz:N z<2*b:=hzU.2.2
  change a/2≤fderiv ℝ G z e.val ∧ ‖fderiv ℝ G z‖≤2*b
  have hEq:jwUnitFromCenter c z=e:=jwUnitFromCenter_radial c e ht0
  exact ⟨by simpa [D,F,hEq] using hDz.le,hNz.le⟩

theorem jw_actual_equilibrium_disc_uniform_collar (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖)(hMass:0<(μ A).toReal):
    ∃d>0,d≤r/4 ∧ ∀e:jwUnitDirections,∀t∈Icc r (r+d),
      ((μ A).toReal/(3:ℝ)^64/r)/2≤
        fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+t • e.val) e.val ∧
      ‖fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+t • e.val)‖≤
        2*((3:ℝ)^64*(μ A).toReal/r):=by
  have hBound:∀e:jwUnitDirections,
      (μ A).toReal/(3:ℝ)^64/r≤fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+r • e.val) e.val ∧
      ‖fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+r • e.val)‖≤(3:ℝ)^64*(μ A).toReal/r:=by
    intro e
    obtain ⟨hL,hN,hU⟩:=jw_actual_equilibrium_disc_normal_derivative μ hA hJ hDisj hμ hMin hFin
      hDiam c hr hD hAeq hFar hMass e
    exact ⟨hL,hN.trans_le hU⟩
  exact jw_radial_gradient_uniform_collar (jwDiscReflectedGreen μ A J c r) c hr
    (by positivity) (by positivity)
    (jwDiscReflectedGreen_contDiffOn_collar μ hJ c hr (by linarith:2*r<D) hFar (A:=A)) hBound

end Caloric.Actual
