import Caloric.ActualJWUnitDiskAbsorption
import Caloric.ActualJWCapacityIsometry
import Caloric.ActualJWUnitLocalReplacement
/-! True removed-disk and removed-compact unit-scale absorption
estimates in the same spatial coordinates as the renewal law.
The compact case is transported from the checked genuine complex
Green representation; the disk case is the exact log-annulus exit
probability. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory

theorem jw_diskCoordinate_preimage_ball (r:ℝ):
    diskCoordinate ⁻¹' ball (0:ℂ) r=ball (0:Spatial 2) r:=by
  ext x
  simp only [mem_preimage,mem_ball,dist_zero_right,diskCoordinate.norm_map]

theorem jw_diskCoordinate_image_closedBall (r:ℝ):
    diskCoordinate '' closedBall (0:Spatial 2) r=closedBall (0:ℂ) r:=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa [mem_closedBall,dist_zero_right,diskCoordinate.norm_map] using hx
  · intro hz
    refine ⟨diskCoordinate.symm z,?_,diskCoordinate.apply_symm_apply z⟩
    simpa [mem_closedBall,dist_zero_right,diskCoordinate.symm.norm_map] using hz

theorem jw_spatial_unitAbsorption_eq (K:Set (Spatial 2))(hK:IsCompact K)
    (x:Spatial 2):
    jwUnitAbsorption (diskCoordinate '' K) (diskCoordinate x)=
      jwHitProb (jwInsideDomain K 1) K x:=by
  unfold jwUnitAbsorption complexBrownianMeasure jwHitProb
  rw [Measure.map_apply diskCoordinate.continuous.measurable
    (hK.image diskCoordinate.continuous).measurableSet, diskCoordinate.symm_apply_apply]
  have hh:diskCoordinate ⁻¹' (diskCoordinate '' K)=K:=Set.preimage_image_eq _ diskCoordinate.injective
  have hD:diskCoordinate ⁻¹' jwUnitKilledDomain (diskCoordinate '' K)=jwInsideDomain K 1:=by
    rw [jwUnitKilledDomain,preimage_sdiff,jw_diskCoordinate_preimage_ball,hh,jwInsideDomain]
  rw [hD,hh]

theorem jw_spatial_unitAbsorption_midpoint_bounds {K:Set (Spatial 2)}
    (hK:IsCompact K)(hN:K.Nonempty)(hC:0<jwLogCapacity K)
    {τ:ℝ}(hτ:0≤τ)(hτU:τ≤1/8)(hSmall:K⊆closedBall 0 τ)
    (hγ:2*τ^2< -Real.log (jwLogCapacity K))
    {x:Spatial 2}(hx:x∈sphere (0:Spatial 2) (1/2:ℝ)):
    (Real.log 2-6*τ)/(-Real.log (jwLogCapacity K)+2*τ^2)≤
      jwHitProb (jwInsideDomain K 1) K x ∧
    jwHitProb (jwInsideDomain K 1) K x≤
      (Real.log 2+6*τ)/(-Real.log (jwLogCapacity K)-2*τ^2):=by
  let J:=diskCoordinate '' K
  have hJ:IsCompact J:=hK.image diskCoordinate.continuous
  have hJN:J.Nonempty:=hN.image diskCoordinate
  have hJC:jwLogCapacity J=jwLogCapacity K:=jwLogCapacity_diskCoordinate hK hN
  obtain ⟨μ,hProb,hμ,hMin,hFin⟩:=jw_compact_energy_minimizer_finite J hJ hJN
    (by rwa [hJC])
  letI:=hProb
  have hEnergy:(jwLogEnergy μ).toReal=-Real.log (jwLogCapacity K):=by
    rw [hMin,jw_minEnergy_real_eq_neglog_capacity (by rwa [hJC]),hJC]
  have hSide:∀a∈J,‖a‖≤τ:=by
    rintro a ⟨u,hu,rfl⟩
    rw [diskCoordinate.norm_map]
    simpa [mem_closedBall,dist_zero_right] using hSmall hu
  have hX:‖diskCoordinate x‖=1/2:=by
    simpa [mem_sphere,dist_zero_right,diskCoordinate.norm_map] using hx
  have H:=jw_unitAbsorption_midpoint_bounds μ hJ hμ hMin hFin hτ hτU hSide
    (by rwa [hEnergy]) hX
  rw [hEnergy] at H
  simpa [J,jw_spatial_unitAbsorption_eq K hK x] using H

theorem jw_spatial_unitAbsorption_disk {r:ℝ}(hr:0<r)(hR:r<1/2)
    {x:Spatial 2}(hx:x∈sphere (0:Spatial 2) (1/2:ℝ)):
    jwHitProb (jwInsideDomain (closedBall 0 r) 1) (closedBall 0 r) x=
      Real.log 2/(-Real.log r):=by
  let z:=diskCoordinate x
  let D:=actualComplexAnnulus r 1
  have hz:‖z‖=1/2:=by
    simpa [z,mem_sphere,dist_zero_right,diskCoordinate.norm_map] using hx
  have hIn:z∈D:=by
    simp only [D,actualComplexAnnulus,mem_sdiff,mem_ball,mem_closedBall,dist_zero_right,hz,not_le]
    exact ⟨by norm_num,hR⟩
  let ω:=complexBrownianMeasure D z
  have hD:IsOpen D:=actualComplexAnnulus_open r 1
  have hAE:∀ᵐy∂ω,y∈sphere 0 r∪sphere 0 1:=
    (ae_iff.mpr (complexBrownianMeasure_frontier hD hIn)).mono
      fun y hy=>actualComplexAnnulus_frontier_subset r 1 hy
  have hI:(closedBall (0:ℂ) r).indicator (fun _=> (1:ℝ≥0∞))=ᵐ[ω]
    (sphere (0:ℂ) r).indicator (fun _=> (1:ℝ≥0∞)):=by
    filter_upwards [hAE] with y hy
    rcases hy with hy|hy
    · rw [Set.indicator_of_mem (sphere_subset_closedBall hy),Set.indicator_of_mem hy]
    · have hNo:y∉closedBall (0:ℂ) r:=by
        intro h
        have h1:‖y‖=1:=by simpa [mem_sphere,dist_zero_right] using hy
        have h2:‖y‖≤r:=by simpa [mem_closedBall,dist_zero_right] using h
        linarith
      have hNoS:y∉sphere (0:ℂ) r:=fun h=>hNo (sphere_subset_closedBall h)
      rw [Set.indicator_of_notMem hNo,Set.indicator_of_notMem hNoS]
  have hSet:ω (closedBall 0 r)=ω (sphere 0 r):=by
    rw [←lintegral_indicator_one isClosed_closedBall.measurableSet,
      ←lintegral_indicator_one isClosed_sphere.measurableSet]
    exact lintegral_congr_ae hI
  rw [←jw_spatial_unitAbsorption_eq (closedBall 0 r) (isCompact_closedBall (0:Spatial 2) r) x,
    jw_diskCoordinate_image_closedBall]
  change (ω (closedBall 0 r)).toReal=_
  rw [hSet]
  change (complexBrownianMeasure (actualComplexAnnulus r 1) z (sphere 0 r)).toReal=_
  rw [actual_annular_inner_hit hr (by linarith) (by rwa [hz]) (by rw [hz];norm_num),
    hz,show (1:ℝ)/(1/2)=2 by norm_num,Real.log_div one_ne_zero hr.ne',Real.log_one,zero_sub]
  exact ENNReal.toReal_ofReal (div_nonneg (Real.log_nonneg (by norm_num))
    (neg_nonneg.mpr (Real.log_nonpos hr.le (by linarith))))

#print axioms jw_spatial_unitAbsorption_eq
#print axioms jw_spatial_unitAbsorption_midpoint_bounds
#print axioms jw_spatial_unitAbsorption_disk
end Caloric.Actual
