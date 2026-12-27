import Caloric.ActualJWDiscReflectionTrace

/-! Circular Schwarz reflection of the actual two-piece logarithmic
Green candidate. This uses the true finite-mass inverse harmonic
function, continuous actual approached trace and interior harmonic
disk comparison. The physical Green candidate, not just an abstract
local model, equals the smooth reflected expression outside. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxHeartbeats 2000000

def jwDiscInverseExtension (μ:Measure ℂ)(A J:Set ℂ)(c:ℂ)(r γ:ℝ)(w:ℂ):ℝ:=by
  classical
  exact if w∈ball 0 r then jwDiscInversePotential μ A c r w else jwDiscInverseBoundary μ A J c r γ w

theorem jwDiscInverseExtension_harmonicOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(c:ℂ){r:ℝ}(hr:0<r)(hInner:∀a∈A,‖a-c‖≤r)(γ:ℝ):
    HarmonicOnNhd (jwDiscInverseExtension μ A J c r γ) (ball 0 r):=by
  intro w hw
  have hEv:jwDiscInverseExtension μ A J c r γ=ᶠ[𝓝 w]jwDiscInversePotential μ A c r:=by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    simp [jwDiscInverseExtension,hu]
  exact (harmonicAt_congr_nhds hEv).mpr
    (jwDiscInversePotential_harmonic_interior μ hA c hr hInner w hw)

theorem jwDiscInverseExtension_continuousOn (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(c:ℂ){r R D:ℝ}
    (hr:0<r)(hR:r<R)(hD:r<D)
    (hInner:∀a∈A,‖a-c‖≤r)(hFar:∀a∈J,D≤‖a-c‖)(γ:ℝ)
    (hTrace:∀y∈sphere c r,Tendsto (jwTwoPiecePotential μ A J γ)
      (𝓝[jwAnnulus c r R] y) (𝓝 0)):
    ContinuousOn (jwDiscInverseExtension μ A J c r γ) (closedBall 0 r):=by
  let H:=jwDiscInverseExtension μ A J c r γ
  let B:=jwDiscInverseBoundary μ A J c r γ
  have hH:=jwDiscInverseExtension_harmonicOn μ hA c hr hInner γ (J:=J)
  intro w hw
  by_cases hwB:w∈ball (0:ℂ) r
  · exact (hH w hwB).1.continuousAt.continuousWithinAt
  · have hwS:w∈sphere (0:ℂ) r:=by
      rw [←ball_union_sphere] at hw
      exact hw.resolve_left hwB
    have hwN:‖w‖=r:=by simpa [mem_sphere,dist_zero_right] using hwS
    have hOff:c+conj w∉J:=fun h=>by
      have he:=hFar _ h
      rw [add_sub_cancel_left,Complex.norm_conj,hwN] at he
      linarith
    have hBC:ContinuousAt B w:=(jwDiscInverseBoundary_harmonicAt μ hJ c r γ hOff (A:=A)).1.continuousAt
    have hT:=jwDiscInversePotential_trace μ hJ c hr hR hD hFar γ hTrace hwS
    have hInside:Tendsto H (𝓝[ball 0 r] w) (𝓝 (B w)):=by
      apply hT.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [H,jwDiscInverseExtension,hu]
    have hOnSphere:Tendsto H (𝓝[sphere 0 r] w) (𝓝 (B w)):=by
      apply hBC.continuousWithinAt.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      have huN:u∉ball (0:ℂ) r:=by
        intro hh
        exact (mem_ball.mp hh).ne (mem_sphere.mp hu)
      simp [H,B,jwDiscInverseExtension,huN]
    change Tendsto H (𝓝[closedBall 0 r] w) (𝓝 (H w))
    rw [show H w=B w by simp [H,B,jwDiscInverseExtension,hwB],←ball_union_sphere,nhdsWithin_union]
    exact tendsto_sup.mpr ⟨hInside,hOnSphere⟩

theorem jwDiscInverseExtension_exact (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(c:ℂ){r R D:ℝ}
    (hr:0<r)(hR:r<R)(hD:r<D)
    (hInner:∀a∈A,‖a-c‖≤r)(hFar:∀a∈J,D≤‖a-c‖)(γ:ℝ)
    (hTrace:∀y∈sphere c r,Tendsto (jwTwoPiecePotential μ A J γ)
      (𝓝[jwAnnulus c r R] y) (𝓝 0))
    {w:ℂ}(hw:w∈ball 0 r):
    jwDiscInversePotential μ A c r w=jwDiscInverseBoundary μ A J c r γ w:=by
  let H:=jwDiscInverseExtension μ A J c r γ
  let B:=jwDiscInverseBoundary μ A J c r γ
  have hHC:=jwDiscInverseExtension_continuousOn μ hA hJ c hr hR hD hInner hFar γ hTrace
  have hHH:=jwDiscInverseExtension_harmonicOn μ hA c hr hInner γ (J:=J)
  have hB:∀w∈closedBall (0:ℂ) r,HarmonicAt B w:=by
    intro u hu
    have hN:‖u‖≤r:=by simpa [mem_closedBall,dist_zero_right] using hu
    have hOff:c+conj u∉J:=fun h=>by
      have he:=hFar _ h
      rw [add_sub_cancel_left,Complex.norm_conj] at he
      linarith
    exact jwDiscInverseBoundary_harmonicAt μ hJ c r γ hOff
  have hBC:ContinuousOn B (closedBall 0 r):=fun u hu=>
    (hB u hu).1.continuousAt.continuousWithinAt
  have hBH:HarmonicOnNhd B (ball 0 r):=fun u hu=>hB u (ball_subset_closedBall hu)
  have hEq:∀u∈sphere (0:ℂ) r,H u=B u:=by
    intro u hu
    have huN:u∉ball (0:ℂ) r:=by
      intro hh; exact (mem_ball.mp hh).ne (mem_sphere.mp hu)
    simp [H,B,jwDiscInverseExtension,huN]
  have hL:=jw_harmonic_disk_comparison hr hHC hBC hHH hBH (fun u hu=>(hEq u hu).le) hw
  have hU:=jw_harmonic_disk_comparison hr hBC hHC hBH hHH (fun u hu=>(hEq u hu).ge) hw
  have hE:H w=B w:=le_antisymm hL hU
  simpa [H,B,jwDiscInverseExtension,hw] using hE

def jwDiscPhysicalReflection (c:ℂ)(r:ℝ)(z:ℂ):ℂ:=c+((r:ℂ)^2)/(conj (z-c))

def jwDiscReflectedGreen (μ:Measure ℂ)(A J:Set ℂ)(c:ℂ)(r:ℝ)(z:ℂ):ℝ:=
  (μ A).toReal*(Real.log ‖z-c‖-Real.log r)+
    jwExteriorPotential μ J z-jwExteriorPotential μ J (jwDiscPhysicalReflection c r z)

theorem jwDiscPhysicalReflection_norm (c:ℂ)(r:ℝ)(z:ℂ):
    ‖jwDiscPhysicalReflection c r z-c‖=r^2/‖z-c‖:=by
  unfold jwDiscPhysicalReflection
  rw [add_sub_cancel_left,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.norm_conj]

theorem jwDiscPhysicalReflection_boundary (c:ℂ){r:ℝ}(hr:0<r){z:ℂ}
    (hz:‖z-c‖=r):jwDiscPhysicalReflection c r z=z:=by
  have hN:‖conj (z-c)‖=r:=by rwa [Complex.norm_conj]
  have hInv:=jwDiscInversion_circle c hr hN
  change jwDiscPhysicalReflection c r z=c+conj (conj (z-c)) at hInv
  simpa only [conj_conj,add_sub_cancel] using hInv

theorem jw_actual_disk_Green_reflection (μ:Measure ℂ)[IsFiniteMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(c:ℂ){r R D:ℝ}
    (hr:0<r)(hR:r<R)(hD:r<D)
    (hInner:∀a∈A,‖a-c‖≤r)(hFar:∀a∈J,D≤‖a-c‖)(γ:ℝ)
    (hTrace:∀y∈sphere c r,Tendsto (jwTwoPiecePotential μ A J γ)
      (𝓝[jwAnnulus c r R] y) (𝓝 0))
    {z:ℂ}(hz:r<‖z-c‖):
    jwTwoPiecePotential μ A J γ z=jwDiscReflectedGreen μ A J c r z:=by
  let w:ℂ:=((r:ℂ)^2)/(z-c)
  have hZ:z-c≠0:=norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz))
  have hR2:(r:ℂ)^2≠0:=pow_ne_zero _ (by exact_mod_cast hr.ne')
  have hwNe:w≠0:=div_ne_zero hR2 hZ
  have hw:‖w‖<r:=by
    unfold w
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply (div_lt_iff₀ (hr.trans hz)).2
    nlinarith [mul_pos hr (sub_pos.mpr hz)]
  have hwB:w∈ball (0:ℂ) r:=by simpa [mem_ball,dist_zero_right] using hw
  have hTw:jwDiscInversion c r w=z:=by
    unfold jwDiscInversion w
    field_simp [hR2,hZ,show (r:ℂ)≠0 by exact_mod_cast hr.ne'] <;> ring
  have hFw:c+conj w=jwDiscPhysicalReflection c r z:=by
    simp [w,jwDiscPhysicalReflection,map_div₀,map_pow,Complex.conj_ofReal]
  have h:=jwDiscInverseExtension_exact μ hA hJ c hr hR hD hInner hFar γ hTrace hwB
  rw [jwDiscInversePotential,if_neg hwNe,hTw,jwDiscInverseBoundary,hFw] at h
  unfold jwDiscReflectedGreen jwTwoPiecePotential
  linarith only [h]

end Caloric.Actual
