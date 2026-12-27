import Caloric.ActualJWLevelGraph

/-! Actual non-boundary level branch of JW §3. The assumed input is
the literal two compact source pieces, their spatial separation,
linear ball-growth budget and scalar scale comparison. The real
log potentials, differentiability, strict monotonicity, level
bracket, root graph and gradient estimate are all derived. The
remaining special boundary-disc Harnack/flux branch and global
Green/entropy counting are not supplied as premises. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwTwoPiecePotential (μ:Measure ℂ)(K J:Set ℂ)(γ:ℝ)(z:ℂ):ℝ:=
  jwExteriorPotential μ K z+jwExteriorPotential μ J z+γ

theorem jw_actual_nonboundary_level (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K J:Set ℂ}(hK:IsCompact K)(hJ:IsCompact J)(c:ℂ){r α L D M γ:ℝ}
    (hr:0≤r)(hα:0<α)(hrα:2*r≤α)(hL:α<L)
    (hD:0<D)(hFarScale:L≤D/2)(hM:0≤M)(N:ℕ)
    (hInner:∀a∈K,‖a-c‖≤r)(hMass:0<(μ K).toReal)
    (hFar:∀a∈J,D≤dist a c ∧ dist a c<(2:ℝ)^N*D)
    (hGrowth:∀j<N,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤M*((2:ℝ)^(j+1)*D))
    (hLog:4≤Real.log L-Real.log α)(hBudget:(4*M*N)*L≤(μ K).toReal/4):
    ∃h:ℝ,∃ρ:jwUnitDirections→ℝ,
      Continuous ρ ∧
      (∀e,ρ e∈Ioo α L ∧ jwTwoPiecePotential μ K J γ (c+ρ e • e.val)=h) ∧
      Continuous (fun e=>c+ρ e • e.val) ∧ Function.Injective (fun e=>c+ρ e • e.val) ∧
      (∀e,‖fderiv ℝ (jwTwoPiecePotential μ K J γ) (c+ρ e • e.val)‖≤
        (μ K).toReal/(α-r)+4*M*N):=by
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
  let h:ℝ:=m*(Real.log α+2)+v c+γ
  have hBracket:(∀z:ℂ,‖z-c‖=α→G z<h) ∧ (∀z:ℂ,‖z-c‖=L→h<G z):=
    jw_level_annulus_bracket hm hα hr hrα hL hLog hB hBL u v c
      (fun z hz hZ=>jwDiscPotential_point_error μ hK c z hr hInner (hα.trans_le hz) (hrα.trans hz))
      (fun z hz=>jwFarPotential_difference_bound μ hJ c z hD hM N (hz.trans hFarScale) hFar hGrowth)
  have hPolar (e:jwUnitDirections)(t:ℝ)(ht:t∈Icc α L):c+t • e.val∈jwClosedAnnulus c α L:=by
    change α≤‖c+t • e.val-c‖ ∧ ‖c+t • e.val-c‖≤L
    rw [jwPolar_norm c e (hα.le.trans ht.1)]
    exact ht
  have hMono (e:jwUnitDirections):StrictMonoOn (fun t:ℝ=>G (c+t • e.val)) (Icc α L):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact hCont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn (hPolar e)
    · intro t ht
      have ht':t∈Ioo α L:=by simpa [interior_Icc] using ht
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
      have hGap:B<m/(2*L):=hBS.trans_lt (by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_pos hm hL0])
      have hPath:HasDerivAt (fun s:ℝ=>c+s • e.val) e.val t:=by
        simpa using ((hasDerivAt_id t).smul_const e.val).const_add c
      have hChain:HasDerivAt (fun s:ℝ=>G (c+s • e.val))
          ((jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z) e.val) t:=by
        have hDG':HasFDerivAt G (jwExteriorPotentialDerivative μ K z+jwExteriorPotentialDerivative μ J z)
            (c+t • e.val):=hDG z hz
        simpa only [Function.comp_def] using hDG'.comp_hasDerivAt t hPath
      rw [hChain.deriv,ContinuousLinearMap.add_apply]
      linarith
  obtain ⟨ρ,hρC,hρ,hGraphC,hInject⟩:=jw_level_radial_graph G c hα hL hCont hMono hBracket
  refine ⟨h,ρ,hρC,hρ,hGraphC,hInject,?_⟩
  intro e
  let z:=c+ρ e • e.val
  have hz:z∈jwClosedAnnulus c α L:=hPolar e (ρ e) (Ioo_subset_Icc_self (hρ e).1)
  have hZ:r<‖z-c‖:=by linarith [hz.1]
  have hU:=jwDiscPotential_derivative_upper μ hK c z hInner hZ
  have hU':‖jwExteriorPotentialDerivative μ K z‖≤m/(α-r):=hU.trans
    (div_le_div_of_nonneg_left hm.le hαr (sub_le_sub_right hz.1 r))
  change ‖fderiv ℝ G z‖≤m/(α-r)+B
  rw [(hDG z hz).fderiv]
  exact (norm_add_le _ _).trans (add_le_add hU' (hFarNorm z hz))

end Caloric.Actual
