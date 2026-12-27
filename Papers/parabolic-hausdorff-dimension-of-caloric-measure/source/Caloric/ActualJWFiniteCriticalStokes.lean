import Caloric.ActualJWCircleGreenAverage
import Caloric.ActualJWGreenSmoothStokes

/-! Actual sum of exterior contour fluxes with the critical residues
removed. First keep an actual enclosing outer circle fixed and shrink
all finitely many critical holes simultaneously; then let the outer
radius tend to infinity. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real Complex
set_option maxHeartbeats 2000000

theorem jw_actual_finite_critical_Stokes {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)
    (hConn:IsPreconnected Kᶜ)(γ:ℝ){R:ℝ}(hR:0≤R)(hKRad:∀z∈K,‖z‖≤R)
    (c:ι→ℂ)(r:ι→ℝ)(hr:∀i,0<r i)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (r i)) (ball (c j) (r j))))
    (hCover:K⊆⋃i,ball (c i) (r i))
    (Z:Finset ℂ)(m:ℂ→ℕ)
    (hZoff:∀ξ∈Z,ξ∉K)
    (hZsep:∀ξ∈Z,∀i,r i<dist ξ (c i))
    (hZzero:∀ξ∈Z,jwCauchy μ K ξ=0)
    (hZord:∀ξ∈Z,analyticOrderAt (jwCauchy μ K) ξ=m ξ)
    (hExhaust:∀z,z∉(⋃i,ball (c i) (r i))→jwCauchy μ K z=0→z∈Z):
    ∑i,jwNormalizedCircleGreen μ K γ (c i) (r i)=
      γ+∑ξ∈Z,(m ξ:ℝ)*(jwExteriorPotential μ K ξ+γ):=by
  classical
  let H:=jwNormalizedCircleGreen μ K γ
  let C:ℝ:=∑i,H (c i) (r i)
  let V:ℝ:=∑ξ∈Z,(m ξ:ℝ)*(jwExteriorPotential μ K ξ+γ)
  have hSep:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ξ:↥Z,∀i,ε+r i<dist ξ.val (c i):=by
    apply eventually_all.2
    intro ξ
    apply eventually_all.2
    intro i
    have h:0<dist ξ.val (c i)-r i:=sub_pos.mpr (hZsep ξ.val ξ.property i)
    filter_upwards [(show ∀ᶠ ε:ℝ in 𝓝 0,ε<dist ξ.val (c i)-r i from Iio_mem_nhds h).filter_mono nhdsWithin_le_nhds] with ε he
    linarith
  have hPair:∀ᶠ ε:ℝ in 𝓝[>] 0,∀ξ η:↥Z,ξ≠η→2*ε<dist ξ.val η.val:=by
    apply eventually_all.2
    intro ξ
    apply eventually_all.2
    intro η
    by_cases h:ξ=η
    · exact Eventually.of_forall fun ε hn=>False.elim (hn h)
    · have he:0<dist ξ.val η.val/2:=half_pos (dist_pos.mpr (fun he=>h (Subtype.ext he)))
      filter_upwards [(show ∀ᶠ ε:ℝ in 𝓝 0,ε<dist ξ.val η.val/2 from Iio_mem_nhds he).filter_mono nhdsWithin_le_nhds] with ε he'
      intro _
      linarith
  have hBig:∀ᶠ S:ℝ in atTop,0<S ∧ (∀i,‖c i‖+r i<S) ∧ (∀ξ:↥Z,‖ξ.val‖+1<S):=by
    have hi:∀ᶠ S:ℝ in atTop,∀i,‖c i‖+r i<S:=by
      exact eventually_all.2 (fun i=>eventually_gt_atTop _)
    have hz:∀ᶠ S:ℝ in atTop,∀ξ:↥Z,‖ξ.val‖+1<S:=by
      exact eventually_all.2 (fun ξ=>eventually_gt_atTop _)
    exact (eventually_gt_atTop (0:ℝ)).and (hi.and hz)
  have hEquation:∀ᶠ S:ℝ in atTop,H 0 S=C-V:=by
    filter_upwards [hBig] with S hS
    have hEq:∀ᶠ ε:ℝ in 𝓝[>] 0,H 0 S=C+∑ξ∈Z,H ξ ε:=by
      have hε:∀ᶠ ε:ℝ in 𝓝[>] 0,0<ε ∧ ε<1:=
        (show ∀ᶠ ε:ℝ in 𝓝[>] 0,ε∈Ioi 0 from self_mem_nhdsWithin).and
          ((show ∀ᶠ ε:ℝ in 𝓝 0,ε<1 from Iio_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
      filter_upwards [hε,hSep,hPair] with ε hε hSep hPair
      let c':ι⊕↥Z→ℂ:=Sum.elim c (fun ξ=>ξ.val)
      let r':ι⊕↥Z→ℝ:=Sum.elim r (fun _=>ε)
      have hr':∀i,0<r' i:=by intro i;cases i with | inl j=>exact hr j | inr ξ=>exact hε.1
      have hContain:∀i,closedBall (c' i) (r' i)⊆ball (0:ℂ) S:=by
        intro i z hz
        rw [mem_ball,dist_zero_right]
        have ht:=norm_add_le (z-c' i) (c' i)
        rw [sub_add_cancel] at ht
        have hN:‖z-c' i‖≤r' i:=by simpa only [mem_closedBall,dist_eq_norm] using hz
        cases i with
        | inl i=>
          change ‖z-c i‖+‖c i‖≥‖z‖ at ht
          change ‖z-c i‖≤r i at hN
          linarith [hS.2.1 i]
        | inr ξ=>
          change ‖z-ξ.val‖+‖ξ.val‖≥‖z‖ at ht
          change ‖z-ξ.val‖≤ε at hN
          linarith [hS.2.2 ξ]
      have hDisj':Pairwise (fun i j=>Disjoint (ball (c' i) (r' i)) (ball (c' j) (r' j))):=by
        intro i j hij
        cases i with
        | inl i=>
          cases j with
          | inl j=>exact hDisj (fun he=>hij (congrArg Sum.inl he))
          | inr η=>
            apply Set.disjoint_left.mpr
            intro z hz hz'
            have ht:=dist_triangle η.val z (c i)
            have hu:dist z (c i)<r i:=hz
            have hv:dist z η.val<ε:=hz'
            rw [dist_comm η.val z] at ht
            linarith [hSep η i]
        | inr ξ=>
          cases j with
          | inl j=>
            apply Set.disjoint_left.mpr
            intro z hz hz'
            have ht:=dist_triangle ξ.val z (c j)
            have hu:dist z ξ.val<ε:=hz
            have hv:dist z (c j)<r j:=hz'
            rw [dist_comm ξ.val z] at ht
            linarith [hSep ξ j]
          | inr η=>
            apply Set.disjoint_left.mpr
            intro z hz hz'
            have ht:=dist_triangle ξ.val z η.val
            have hu:dist z ξ.val<ε:=hz
            have hv:dist z η.val<ε:=hz'
            rw [dist_comm ξ.val z] at ht
            linarith [hPair ξ η (fun he=>hij (congrArg Sum.inr he))]
      have hSafe:∀z∈jwCircleSafe 0 S c' r',z∉K∧jwCauchy μ K z≠0:=by
        intro z hz
        have hOff:∀i,z∉ball (c' i) (r' i):=fun i hi=>hz.2 (mem_iUnion.mpr ⟨i,hi⟩)
        have hOutside:z∉⋃i,ball (c i) (r i):=fun hz=>by
          obtain ⟨i,hi⟩:=mem_iUnion.mp hz
          exact hOff (Sum.inl i) hi
        refine ⟨fun hz=>hOutside (hCover hz),fun hZero=>?_⟩
        let ξ:↥Z:=⟨z,hExhaust z hOutside hZero⟩
        exact hOff (Sum.inr ξ) (mem_ball_self hε.1)
      have hSt:=jw_actual_Green_finite_circle_stokes μ hK γ 0 hS.1 c' r' hr' hContain hDisj' hSafe
      have hNorm:=congrArg (fun x:ℝ=>(2*π)⁻¹*x) hSt
      change H 0 S=(2*π)⁻¹*∑i:ι⊕↥Z,∫θ in (0:ℝ)..2*π,
        jwActualGreenOneForm μ K γ (circleMap (c' i) (r' i) θ) (circleMap 0 (r' i) θ*I) at hNorm
      rw [Finset.mul_sum,Fintype.sum_sum_type] at hNorm
      change H 0 S=C+∑ξ:↥Z,H ξ.val ε at hNorm
      rw [Finset.sum_coe_sort Z (fun ξ:ℂ=>H ξ ε)] at hNorm
      exact hNorm
    have hT:Tendsto (fun ε:ℝ=>∑ξ∈Z,H ξ ε) (𝓝[>] 0) (𝓝 (-V)):=by
      rw [show -V=∑ξ∈Z,-(m ξ:ℝ)*(jwExteriorPotential μ K ξ+γ) by unfold V;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro ξ _;ring]
      exact tendsto_finsetSum _ fun ξ hξ=>jwNormalizedCircleGreen_critical μ hK hMass hConn hR hKRad γ
        (hZoff ξ hξ) (hZzero ξ hξ) (hZord ξ hξ)
    have hConst:Tendsto (fun _:ℝ=>H 0 S) (𝓝[>] 0) (𝓝 (C+(-V))):=
      (hT.const_add C).congr' (hEq.mono fun _ h=>h.symm)
    simpa only [sub_eq_add_neg] using tendsto_nhds_unique tendsto_const_nhds hConst
  have hT:=jwNormalizedCircleGreen_infty (γ:=γ) μ hK hMass hR hKRad
  have hT':Tendsto (H 0) atTop (𝓝 (C-V)):=tendsto_const_nhds.congr' (hEquation.mono fun _ h=>h.symm)
  have he:γ=C-V:=tendsto_nhds_unique hT hT'
  change C=γ+V
  linarith
end Caloric.Actual
