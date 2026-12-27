import Caloric.ActualJWDiscBoundaryDerivative

/-! Literal separated circular-obstacle gradient bound for the
actual normalized equilibrium Green potential. The outward derivative
and full gradient are comparable to the true local harmonic mass/r,
with a uniform explicitly valid constant 3^64. No assumed Harnack,
Hopf, or boundary gradient conclusion. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ComplexConjugate
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem jw_actual_equilibrium_disc_reflection (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖):
    ∀z∈jwAnnulus c r (3*r),
      jwExteriorPotential μ (A∪J) z+(jwLogEnergy μ).toReal=
        jwDiscReflectedGreen μ A J c r z:=by
  let K:=A∪J
  let γ:ℝ:=(jwLogEnergy μ).toReal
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
    · linarith only [hFar x hxJ,hX,hD]
  have hEq:∀z∈jwAnnulus c r (3*r),G z=jwTwoPiecePotential μ A J γ z:=by
    intro z hz
    have hh:=(jwAnnulus_mem c z r (3*r)).mp hz
    have hn:z∉K:=hFree z hh.1 hh.2.le
    unfold G jwTwoPiecePotential
    rw [jwExteriorPotential_union μ hA hJ hDisj hn]
  have hTrace:∀y∈sphere c r,Tendsto (jwTwoPiecePotential μ A J γ)
      (𝓝[jwAnnulus c r (3*r)] y) (𝓝 0):=by
    intro y hy
    have h:=jw_equilibrium_circular_boundary_regular μ hK hμ hMin hFin hDiam
      c hr (by linarith:r<3*r) hInner hFree hy
    exact h.congr' ((show ∀ᶠz in 𝓝[jwAnnulus c r (3*r)] y,z∈jwAnnulus c r (3*r) from self_mem_nhdsWithin).mono (fun z hz=>hEq z hz))
  intro z hz
  change G z=_
  rw [hEq z hz]
  exact jw_actual_disk_Green_reflection μ hA hJ c hr (by linarith:r<3*r)
    (by linarith:r<D) hInside hFar γ hTrace ((jwAnnulus_mem c z r (3*r)).mp hz).1

theorem jw_actual_equilibrium_disc_annular_log_bounds (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖)(hMass:0<(μ A).toReal):
    ∀z∈jwAnnulus c r (2*r),
      ((μ A).toReal/(3:ℝ)^64)*(Real.log ‖z-c‖-Real.log r)≤
        jwDiscReflectedGreen μ A J c r z ∧
      jwDiscReflectedGreen μ A J c r z≤
        ((3:ℝ)^64*(μ A).toReal)*(Real.log ‖z-c‖-Real.log r):=by
  let K:=A∪J
  let γ:ℝ:=(jwLogEnergy μ).toReal
  let G:=fun z=>jwExteriorPotential μ K z+γ
  let m:ℝ:=(μ A).toReal
  let C:ℝ:=3^64
  have hC:0<C:=by unfold C;positivity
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
    · linarith only [hFar x hxJ,hX,hD]
  have hOuterFree:∀x,r<‖x-c‖→‖x-c‖≤2*r→x∉K:=fun x hx hX=>
    hFree x hx (by linarith only [hr,hX])
  have hH:HarmonicOnNhd G (jwAnnulus c r (3*r)):=by
    intro z hz
    have hh:=(jwAnnulus_mem c z r (3*r)).mp hz
    exact jwExteriorGreen_harmonicAt μ hK (hFree z hh.1 hh.2.le) γ
  have hPos:∀z∈jwAnnulus c r (3*r),0≤G z:=by
    intro z hz
    have hh:=(jwAnnulus_mem c z r (3*r)).mp hz
    exact jw_equilibrium_green_nonnegative hK μ hμ hMin hFin z (hFree z hh.1 hh.2.le)
  have hConst:m*Real.log r+jwExteriorPotential μ J c+γ=0:=
    jw_actual_twoPiece_disc_mean_constant μ hA hJ hDisj hμ hMin hFin hDiam c hr hD hAeq hFar
  have hMean:Real.circleAverage G c (2*r)=m*Real.log 2:=by
    have hEq:EqOn G (jwTwoPiecePotential μ A J γ) (sphere c |2*r|):=by
      intro y hy
      have hN:‖y-c‖=2*r:=by simpa [mem_sphere,dist_eq_norm,abs_of_nonneg (by positivity:0≤2*r)] using hy
      have hOff:y∉K:=hFree y (by rw [hN];linarith) (by rw [hN];linarith)
      unfold G jwTwoPiecePotential
      rw [jwExteriorPotential_union μ hA hJ hDisj hOff]
    rw [Real.circleAverage_congr_sphere hEq,
      jwTwoPiecePotential_disc_circleMean μ hA hJ c hr.le (by linarith:r<2*r)
        (by linarith:2*r<D) hInside hFar γ,Real.log_mul (by norm_num) hr.ne']
    change m*(Real.log 2+Real.log r)+jwExteriorPotential μ J c+γ=m*Real.log 2
    linarith only [hConst]
  have hBd:∀z∈sphere c (2*r),(m*Real.log 2)/C≤G z ∧ G z≤C*(m*Real.log 2):=by
    intro z hz
    have h:=jw_annular_middle_circle_bounds G c hr hH hPos hz
    rw [hMean] at h
    exact h
  have hLog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hab:(m*Real.log 2)/C≤C*(m*Real.log 2):=by
    have hP:0≤m*Real.log 2:=mul_nonneg hMass.le hLog2.le
    have hC1:1≤C:=by unfold C;norm_num
    apply (div_le_iff₀ hC).2
    have hCC:1≤C*C:=by simpa using mul_le_mul hC1 hC1 zero_le_one hC.le
    calc
      m*Real.log 2=1*(m*Real.log 2):=by ring
      _≤(C*C)*(m*Real.log 2):=mul_le_mul_of_nonneg_right hCC hP
      _=C*(m*Real.log 2)*C:=by ring
  intro z hz
  have hRng:=(jwAnnulus_mem c z r (2*r)).mp hz
  have hz':z∈jwAnnulus c r (3*r):=(jwAnnulus_mem c z r (3*r)).mpr
    ⟨hRng.1,by linarith only [hRng.2,hr]⟩
  have h:=jw_equilibrium_annular_comparison μ hK hμ hMin hFin hDiam c hr
      (by linarith:r<2*r) hInner hOuterFree hab hBd hz
  have hRef:=jw_actual_equilibrium_disc_reflection μ hA hJ hDisj hμ hMin hFin hDiam c hr hD hAeq hFar z hz'
  change (m*Real.log 2)/C*jwAnnularProfile c r (2*r) z≤G z ∧
    G z≤C*(m*Real.log 2)*jwAnnularProfile c r (2*r) z at h
  rw [show G z=jwDiscReflectedGreen μ A J c r z from hRef] at h
  have hp:jwAnnularProfile c r (2*r) z=(Real.log ‖z-c‖-Real.log r)/Real.log 2:=by
    unfold jwAnnularProfile
    rw [Real.log_mul (by norm_num) hr.ne']
    ring_nf
  rw [hp] at h
  constructor
  · calc
      _=(m*Real.log 2)/C*((Real.log ‖z-c‖-Real.log r)/Real.log 2):=by
        field_simp [hLog2.ne',hC.ne'] <;> ring
      _≤_:=h.1
  · calc
      _≤C*(m*Real.log 2)*((Real.log ‖z-c‖-Real.log r)/Real.log 2):=h.2
      _=_:=by field_simp [hLog2.ne'] <;> ring

theorem jw_actual_equilibrium_disc_normal_derivative (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {A J:Set ℂ}(hA:IsCompact A)(hJ:IsCompact J)(hDisj:Disjoint A J)
    (hμ:μ (A∪J)ᶜ=0)(hMin:jwLogEnergy μ=jwLogMinEnergy (A∪J))(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈A∪J,∀a∈A∪J,‖x-a‖≤1)
    (c:ℂ){r D:ℝ}(hr:0<r)(hD:3*r<D)
    (hAeq:A=closedBall c r)(hFar:∀a∈J,D≤‖a-c‖)(hMass:0<(μ A).toReal)
    (e:jwUnitDirections):
    let L:=fderiv ℝ (jwDiscReflectedGreen μ A J c r) (c+r • e.val)
    (μ A).toReal/(3:ℝ)^64/r≤L e.val ∧
    ‖L‖=L e.val ∧ L e.val≤(3:ℝ)^64*(μ A).toReal/r:=by
  let G:=jwDiscReflectedGreen μ A J c r
  let L:=fderiv ℝ G (c+r • e.val)
  let f:ℝ→ℝ:=fun t=>G (c+t • e.val)
  have hD':2*r<D:=by linarith
  have hC:=jwDiscReflectedGreen_contDiffOn_collar μ hJ c hr hD' hFar (A:=A)
  have hN:‖c+r • e.val-c‖=r:=jwPolar_norm c e hr.le
  have hMem:c+r • e.val∈jwAnnulus c (r/2) (2*r):=(jwAnnulus_mem c _ _ _).mpr
    (by rw [hN];constructor <;> linarith)
  have hG:DifferentiableAt ℝ G (c+r • e.val):=
    (hC.contDiffAt ((jwAnnulus_open c (r/2) (2*r)).mem_nhds hMem)).differentiableAt (by norm_num)
  have hP:HasDerivAt (fun t:ℝ=>c+t • e.val) e.val r:=by
    simpa using ((hasDerivAt_id r).smul_const e.val).const_add c
  have hFD:HasDerivAt f (L e.val) r:=by
    change HasDerivAt (G∘(fun t:ℝ=>c+t • e.val)) (L e.val) r
    exact hG.hasFDerivAt.comp_hasDerivAt r hP
  have h0:f r=0:=jwDiscReflectedGreen_boundary_zero μ A J c hr hN
  have hBd:∀t∈Ioo r (2*r),((μ A).toReal/(3:ℝ)^64)*(Real.log t-Real.log r)≤f t ∧
      f t≤((3:ℝ)^64*(μ A).toReal)*(Real.log t-Real.log r):=by
    intro t ht
    have htN:‖c+t • e.val-c‖=t:=jwPolar_norm c e (hr.le.trans ht.1.le)
    have hMem:c+t • e.val∈jwAnnulus c r (2*r):=(jwAnnulus_mem c _ _ _).mpr
      (by rwa [htN])
    have h:=jw_actual_equilibrium_disc_annular_log_bounds μ hA hJ hDisj hμ hMin hFin
      hDiam c hr hD hAeq hFar hMass _ hMem
    rwa [htN] at h
  obtain ⟨hLo,hUp⟩:=jw_sandwich_radial_derivative f hr (by linarith:r<2*r)
    h0 hFD.differentiableAt hBd
  rw [hFD.deriv] at hLo hUp
  have hL:0<L e.val:=(div_pos (div_pos hMass (by positivity)) hr).trans_le hLo
  have hTang:L (e.val*I)=0:=jwDiscReflectedGreen_tangent_zero μ hJ c hr hD' hFar e (A:=A)
  exact ⟨hLo,jw_radial_CLM_norm L e.val e.property hTang hL.le,hUp⟩

end Caloric.Actual
