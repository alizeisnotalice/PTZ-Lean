import Caloric.ActualJWDiscMean

/-! Actual mean-scale positive annular boundary control. A finite
Harnack chain around the middle circle relates its genuine pointwise
values to the exact angular mean. The uniform zero inner boundary
trace forces the logarithmic constant to vanish; hence the mean at
radius t is precisely inner mass × log(t/r). -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxRecDepth 10000

theorem jw_annular_middle_circle_bounds (G:ℂ→ℝ)(c:ℂ){r:ℝ}(hr:0<r)
    (hG:HarmonicOnNhd G (jwAnnulus c r (3*r)))
    (hPos:∀z∈jwAnnulus c r (3*r),0≤G z)
    {z:ℂ}(hz:z∈sphere c (2*r)):
    Real.circleAverage G c (2*r)/(3:ℝ)^64≤G z ∧
      G z≤(3:ℝ)^64*Real.circleAverage G c (2*r):=by
  let R:ℝ:=2*r
  let C:ℝ:=3^64
  have hS:sphere c |R|⊆jwAnnulus c r (3*r):=by
    intro w hw
    have hN:‖w-c‖=2*r:=by simpa [mem_sphere,dist_eq_norm,R,abs_of_nonneg hr.le] using hw
    exact (jwAnnulus_mem c w r (3*r)).mpr ⟨by linarith,by linarith⟩
  have hGC:ContinuousOn G (sphere c |R|):=hG.continuousOn.mono hS
  have hGI:CircleIntegrable G c R:=hGC.circleIntegrable'
  have hInZ:z∈sphere c |R|:=by simpa [R,abs_of_nonneg hr.le] using hz
  have hPair:∀v∈sphere c |R|,∀w∈sphere c |R|,G w≤C*G v:=by
    intro v hv w hw
    rw [←image_circleMap_Ioc] at hv hw
    obtain ⟨θ,hθ,rfl⟩:=hv
    obtain ⟨φ,hφ,rfl⟩:=hw
    exact jw_annular_midcircle_harnack G c hr hG hPos (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hφ)
  have hL:Real.circleAverage G c R≤C*G z:=
    Real.circleAverage_mono_on_of_le_circle hGI (fun w hw=>hPair z hInZ w hw)
  have hU:G z/C≤Real.circleAverage G c R:=by
    rw [←Real.circleAverage_const (G z/C) c R]
    apply Real.circleAverage_mono (by exact intervalIntegrable_const) hGI
    intro v hv
    have hC:0<C:=by unfold C;positivity
    exact (div_le_iff₀ hC).2 ((hPair v hv z hInZ).trans_eq (mul_comm C (G v)))
  have hC:0<C:=by unfold C;positivity
  change Real.circleAverage G c R/C≤G z ∧ G z≤C*Real.circleAverage G c R
  exact ⟨(div_le_iff₀ hC).2 (hL.trans_eq (mul_comm C (G z))),
    ((div_le_iff₀ hC).mp hU).trans_eq (mul_comm _ _)⟩

theorem jwExteriorPotential_union (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    {z:ℂ}(hz:z∉A∪J):
    jwExteriorPotential μ (A∪J) z=jwExteriorPotential μ A z+jwExteriorPotential μ J z:=by
  unfold jwExteriorPotential
  exact setIntegral_union hDisj hJ.measurableSet
    (jwExteriorLog_integrableOn μ hA (fun h=>hz (Or.inl h)))
    (jwExteriorLog_integrableOn μ hJ (fun h=>hz (Or.inr h)))

theorem jw_actual_twoPiece_disc_mean_constant (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖):
    (μ A).toReal*Real.log r+jwExteriorPotential μ J c+(jwLogEnergy μ).toReal=0:=by
  let K:=A∪J
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let m:ℝ:=(μ A).toReal
  let G:=fun z=>jwExteriorPotential μ K z+γ
  have hK:IsCompact K:=hA.union hJ
  have hInside:∀a∈A,‖a-c‖≤r:=by
    intro a ha
    rw [hAeq,mem_closedBall,dist_eq_norm] at ha
    exact ha
  have hInner:sphere c r⊆K:=fun y hy=>Or.inl (by rw [hAeq];exact sphere_subset_closedBall hy)
  have hFree:∀x,r<‖x-c‖→‖x-c‖≤3*r→x∉K:=by
    intro x hx hX hKx
    rcases hKx with hxA|hxJ
    · exact hx.not_ge (hInside x hxA)
    · linarith [hFar x hxJ]
  obtain ⟨b,hb,hOuter⟩:=jw_equilibrium_annular_outer_bound_exists μ hK hμ hMin hFin c hr
    (by linarith: r<3*r) hFree
  let f:ℝ→ℝ:=fun R=>Real.circleAverage G c R
  have hFormula:∀R∈Ioo r (3*r),f R=m*Real.log R+jwExteriorPotential μ J c+γ:=by
    intro R hR
    have hR0:0<R:=hr.trans hR.1
    have hEq:EqOn G (jwTwoPiecePotential μ A J γ) (sphere c |R|):=by
      intro z hz
      have hN:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR0] using hz
      have hzK:z∉K:=hFree z (by rw [hN];exact hR.1) (by rw [hN];exact hR.2.le)
      unfold G jwTwoPiecePotential
      rw [jwExteriorPotential_union μ hA hJ hDisj hzK]
    unfold f
    rw [Real.circleAverage_congr_sphere hEq]
    exact jwTwoPiecePotential_disc_circleMean μ hA hJ c hr.le hR.1 (hR.2.trans hD) hInside hFar γ
  have hRange:∀R∈Ioo r (3*r),0≤f R ∧ f R≤b*(Real.log R-Real.log r)/(Real.log (3*r)-Real.log r):=by
    intro R hR
    have hR0:0<R:=hr.trans hR.1
    have hS:sphere c |R|⊆jwAnnulus c r (3*r):=by
      intro z hz
      have hN:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR0] using hz
      exact (jwAnnulus_mem c z r (3*r)).mpr ⟨by rw [hN];exact hR.1,by rw [hN];exact hR.2⟩
    have hG:ContinuousOn G (sphere c |R|):=by
      intro z hz
      have hzA:=(jwAnnulus_mem c z r (3*r)).mp (hS hz)
      exact (jwExteriorGreen_harmonicAt μ hK (hFree z hzA.1 hzA.2.le) γ).1.continuousAt.continuousWithinAt
    have hI:CircleIntegrable G c R:=hG.circleIntegrable'
    have hAll(z:ℂ)(hz:z∈sphere c |R|):
        0≤G z ∧ G z≤b*(Real.log R-Real.log r)/(Real.log (3*r)-Real.log r):=by
      have hN:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR0] using hz
      have hh:=hS hz
      have hComp:=jw_equilibrium_annular_comparison μ hK hμ hMin hFin hDiam c hr
        (by linarith:r<3*r) hInner hFree hb hOuter hh
      have h0:=jw_equilibrium_green_nonnegative hK μ hμ hMin hFin z
        (hFree z (by rw [hN];exact hR.1) (by rw [hN];exact hR.2.le))
      exact ⟨h0,by simpa [jwAnnularProfile,hN,mul_div_assoc] using hComp.2⟩
    constructor
    · rw [←Real.circleAverage_const 0 c R]
      exact Real.circleAverage_mono (by exact intervalIntegrable_const) hI
        (fun z hz=>(hAll z hz).1)
    · exact Real.circleAverage_mono_on_of_le_circle hI (fun z hz=>(hAll z hz).2)
  let ψ:ℝ→ℝ:=fun R=>m*Real.log R+jwExteriorPotential μ J c+γ
  have hE:∀ᶠR in 𝓝[>] r,R∈Ioo r (3*r):=
    (show ∀ᶠR in 𝓝[>] r,R∈Ioi r from self_mem_nhdsWithin).and
      ((show ∀ᶠR in 𝓝 r,R∈Iio (3*r) from Iio_mem_nhds (by linarith:r<3*r)).filter_mono nhdsWithin_le_nhds)
  have hψ:ContinuousAt ψ r:=((continuousAt_const.mul (Real.continuousAt_log hr.ne')).add
    continuousAt_const).add continuousAt_const
  have hT:Tendsto f (𝓝[>] r) (𝓝 (ψ r)):=hψ.continuousWithinAt.congr' (hE.mono fun R hR=>(hFormula R hR).symm)
  have hTop:Tendsto (fun R=>b*(Real.log R-Real.log r)/(Real.log (3*r)-Real.log r))
      (𝓝[>] r) (𝓝 0):=by
    have h:ContinuousAt (fun R=>b*(Real.log R-Real.log r)/(Real.log (3*r)-Real.log r)) r:=
      (continuousAt_const.mul ((Real.continuousAt_log hr.ne').sub continuousAt_const)).div_const _
    have hT:=h.continuousWithinAt (s:=Ioi r)
    change Tendsto _ _ (𝓝 (b*(Real.log r-Real.log r)/(Real.log (3*r)-Real.log r))) at hT
    simpa only [sub_self,mul_zero,zero_div] using hT
  have hT0:Tendsto f (𝓝[>] r) (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTop
      (hE.mono fun R hR=>(hRange R hR).1) (hE.mono fun R hR=>(hRange R hR).2)
  exact tendsto_nhds_unique hT hT0

end Caloric.Actual
