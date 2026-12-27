import Caloric.ActualJWDiskMassPositive
import Caloric.ActualJWCapacityIsometry
/-! The actual arbitrary-anchor infinity harmonic law minimizes
the normalized true log energy on every diameter-one compact
having an interior disk. Translation is an isometry, so the
verified centered inversion-chart identity suffices even if
the original padding anchor was removed during stopping.
Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory Complex

theorem jwInfinityLawAt_equilibrium_of_diameter_one {K:Set ℂ}(hK:IsCompact K)
    {a:ℂ}{r:ℝ}(hr:0<r)(hInner:ball a r⊆K)
    (hDiam:∀x∈K,∀y∈K,dist x y≤1):
    jwLogEnergy (jwInfinityLawAt K a)=jwLogMinEnergy K∧
      jwLogEnergy (jwInfinityLawAt K a)≠∞:=by
  let L:=jwShiftCompact K a
  let T:=jwAffineHomeomorph 1 a one_ne_zero
  have hLc:IsCompact L:=jwShiftCompact_compact hK a
  have hLI:ball (0:ℂ) r⊆L:=jwShiftCompact_contains hInner
  have hLn:L.Nonempty:=⟨0,hLI (mem_ball_self hr)⟩
  have hCap:0<jwLogCapacity L:=jw_compact_contains_ball_positive_capacity hr hLI
  have hDiamL:∀x∈L,∀y∈L,dist x y≤1:=by
    intro x hx y hy
    have hxK:a+x∈K:=hx
    have hyK:a+y∈K:=hy
    have H:=hDiam (a+x) hxK (a+y) hyK
    simpa only [dist_add_left] using H
  have hB:=jwInfinityChart_bounded_of_inner_ball hr hLI
  obtain ⟨hP,hS,hEq,hFin⟩:=jw_actual_infinity_harmonic_equilibrium hLc hLn hCap hB hDiamL
  letI:=hP
  have hT:∀x:ℂ,T x=a+x:=by
    intro x;change (1:ℝ)•x+a=a+x
    simp [add_comm]
  have hTiso:Isometry T:=Isometry.of_dist_eq (fun x y=>by rw [hT,hT,dist_add_left])
  have hTSiso:Isometry T.symm:=Isometry.of_dist_eq (fun x y=>by
    rw [←hTiso.dist_eq (T.symm x) (T.symm y),T.apply_symm_apply,T.apply_symm_apply])
  have hTL:T '' L=K:=by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hT];exact hx
    · intro hy
      refine ⟨T.symm y,?_,T.apply_symm_apply y⟩
      change a+T.symm y∈K
      rw [←hT,T.apply_symm_apply]
      exact hy
  have hMin:jwLogMinEnergy K=jwLogMinEnergy L:=by
    rw [←hTL]
    exact jwLogMinEnergy_isometry_homeomorph T hTiso hTSiso hLc hLn
  have hLaw:jwInfinityLawAt K a=Measure.map T (jwInfinityChartLaw L):=by
    unfold jwInfinityLawAt
    congr 1
    exact funext (fun x=>(hT x).symm)
  rw [hLaw,jwLogEnergy_map_isometry _ hTiso,hEq,hMin]
  exact ⟨rfl,by simpa [hEq] using hFin⟩

#print axioms jwInfinityLawAt_equilibrium_of_diameter_one
end Caloric.Actual
