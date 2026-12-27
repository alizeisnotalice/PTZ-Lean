import Caloric.ActualJWNonboundaryLevel

/-! Quantitative strict radial derivative throughout the genuine open
annulus, strengthening the strict monotonicity used to obtain the
original JW nonboundary root. All hypotheses are the actual source
piece support, growth and mass hypotheses, not derivative premises. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_actual_nonboundary_radial_lower (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hBudget:(4*M*N)*L≤(μ K).toReal/4)
    (e:jwUnitDirections)(t:ℝ)(ht':t∈Ioo α L):
    (μ K).toReal/(4*L)≤
      fderiv ℝ (jwTwoPiecePotential μ K J γ) (c+t • e.val) e.val:=by
  let m:ℝ:=(μ K).toReal
  let B:ℝ:=4*M*N
  let u:=jwExteriorPotential μ K
  let v:=jwExteriorPotential μ J
  let G:=jwTwoPiecePotential μ K J γ
  have hm:0<m:=hMass
  have hB:0≤B:=by unfold B;positivity
  have hL0:0<L:=hα.trans hL
  have hBL:B*L≤m/4:=hBudget
  have hαr:0<α-r:=by linarith
  have hsK (z:ℂ)(hz:z∈jwClosedAnnulus c α L):∀a∈K,α-r≤‖z-a‖:=by
    intro a ha
    exact (sub_le_sub_right hz.1 r).trans (jwDiscLog_distance_lower c z a (hInner a ha))
  have hsJ (z:ℂ)(hz:z∈jwClosedAnnulus c α L):∀a∈J,D/2≤‖z-a‖:=by
    intro a ha
    have hh:‖a-c‖≤‖a-z‖+‖z-c‖:=calc
      _=‖a-z+(z-c)‖:=by rw [sub_add_sub_cancel]
      _≤_:=norm_add_le _ _
    rw [norm_sub_rev a z] at hh
    have hFar':D≤‖a-c‖:=by simpa only [dist_eq_norm] using (hFar a ha).1
    linarith [hz.2,hFar']
  have hDu (z:ℂ)(hz:z∈jwClosedAnnulus c α L):
      HasFDerivAt u (jwExteriorPotentialDerivative μ K z) z:=
    jwExteriorPotential_hasFDerivAt μ hK hαr (hsK z hz)
  have hDv (z:ℂ)(hz:z∈jwClosedAnnulus c α L):
      HasFDerivAt v (jwExteriorPotentialDerivative μ J z) z:=
    jwExteriorPotential_hasFDerivAt μ hJ (half_pos hD) (hsJ z hz)
  have hDG (z:ℂ)(hz:z∈jwClosedAnnulus c α L):
      HasFDerivAt G (jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z) z:=
    ((hDu z hz).add (hDv z hz)).add_const γ
  have hCont:ContinuousOn G (jwClosedAnnulus c α L):=fun z hz=>(hDG z hz).continuousAt.continuousWithinAt
  have hFarNorm (z:ℂ)(hz:z∈jwClosedAnnulus c α L):
      ‖jwExteriorPotentialDerivative μ J z‖≤B:=
    jwExteriorFar_derivative_bound μ hJ c z hD hM N (hz.2.trans hFarScale) hFar hGrowth
  have hPolar (e:jwUnitDirections)(t:ℝ)(ht:t∈Icc α L):c+t • e.val∈jwClosedAnnulus c α L:=by
    change α≤‖c+t • e.val-c‖ ∧ ‖c+t • e.val-c‖≤L
    rw [jwPolar_norm c e (hα.le.trans ht.1)]
    exact ht
  let z:=c+t • e.val
  have hz:z∈jwClosedAnnulus c α L:=hPolar e t (Ioo_subset_Icc_self ht')
  have ht0:0<t:=hα.trans ht'.1
  have hR:‖z-c‖=t:=jwPolar_norm c e ht0.le
  have hZ:r<‖z-c‖:=by rw [hR];linarith [ht'.1]
  have hU:=jwDiscPotential_radial_lower μ hK c z hr hInner hZ
  rw [hR,show z-c=t • e.val by unfold z;abel,map_smul,smul_eq_mul] at hU
  change m*(t/(t+r))≤t*jwExteriorPotentialDerivative μ K z e.val at hU
  have htR:2*r≤t:=hrα.trans ht'.1.le
  have hHalf:1/2≤t/(t+r):=(le_div_iff₀ (by positivity)).2 (by linarith)
  have hU':m/2≤t*jwExteriorPotentialDerivative μ K z e.val:=by
    have hmul:=mul_le_mul_of_nonneg_left hHalf hm.le
    linarith
  have hUD:0<jwExteriorPotentialDerivative μ K z e.val:=by
    apply pos_of_mul_pos_right (lt_of_lt_of_le (half_pos hm) hU') ht0.le
  have hUL:m/(2*L)≤jwExteriorPotentialDerivative μ K z e.val:=by
    apply (div_le_iff₀ (by positivity)).2
    have hh:=mul_le_mul_of_nonneg_right ht'.2.le hUD.le
    nlinarith
  have hV:= (jwExteriorPotentialDerivative μ J z).le_opNorm e.val
  rw [e.property,mul_one,Real.norm_eq_abs] at hV
  have hV':-B≤jwExteriorPotentialDerivative μ J z e.val:=by
    have hh:=abs_le.mp (hV.trans (hFarNorm z hz))
    exact hh.1
  have hBS:B≤m/(4*L):=(le_div_iff₀ (by positivity)).2 (by linarith [hBL])
  change m/(4*L)≤fderiv ℝ G z e.val
  rw [(hDG z hz).fderiv,ContinuousLinearMap.add_apply]
  have hLid:m/(2*L)=2*(m/(4*L)):=by field_simp [hL0.ne'] <;> ring
  linarith

end Caloric.Actual
