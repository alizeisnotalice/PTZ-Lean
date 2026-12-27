import Caloric.ActualPlanarPerronComparison
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Compare any actual bounded-below extended-real analytic upper
Perron member with a continuous real strict-submean lower test.
No regularity of D's boundary and no stochastic optional-stopping
premise. The negative sublevel is separated from the true frontier,
so a compact minimum and analytic disk minorant give a contradiction.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric
set_option maxHeartbeats 3000000

def planarBoundaryUpper (D:Set (Spatial 2))(f W:Spatial 2→ℝ):Prop:=
  ∀e∈frontier D,∀ε:ℝ,0<ε→∀ᶠ y in 𝓝[D] e,W y≤f e+ε

theorem planarBoundaryUpper_neg {D:Set (Spatial 2)}{f W:Spatial 2→ℝ}
    (h:ellipticBoundaryLower D (fun y=>-f y) (fun y=>(W y:EReal))):
    planarBoundaryUpper D f (fun y=>-W y):=by
  intro e he ε hε
  filter_upwards [h e he ε hε] with y hy
  have hy':-f e-ε≤W y:=EReal.coe_le_coe_iff.mp hy
  linarith

theorem planarUpper_dominates_strictSubmean {D:Set (Spatial 2)}
    (hD:IsOpen D)(hB:Bornology.IsBounded D){f:Spatial 2→ℝ}
    {v:Spatial 2→EReal}(hv:planarUpperClass D f v)
    {W:Spatial 2→ℝ}(hW:ContinuousOn W D)(hStrict:planarStrictSubmean D W)
    (hBoundary:planarBoundaryUpper D f W){x:Spatial 2}(hx:x∈D):
    (W x:EReal)≤v x:=by
  by_contra! hBad
  let F(y:Spatial 2):EReal:=v y+((-W y:ℝ):EReal)
  have hL:LowerSemicontinuousOn F D:=hv.1.add'
    ((continuous_coe_real_ereal.comp_continuousOn hW.neg).lowerSemicontinuousOn)
    (fun y hy=>EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
  obtain ⟨L,hL0⟩:=hv.2.2.1
  have hBot(y:Spatial 2)(hy:y∈D):v y≠⊥:=ne_bot_of_le_ne_bot (EReal.coe_ne_bot L) (hL0 y hy)
  have hTop:v x≠⊤:=ne_top_of_lt hBad
  have hEqX:((v x).toReal:EReal)=v x:=by
    exact EReal.coe_toReal hTop (hBot x hx)
  have hBad':(v x).toReal<W x:=EReal.coe_lt_coe_iff.mp (by rwa [hEqX])
  let ε:ℝ:=(W x-(v x).toReal)/2
  have hε:0<ε:=by unfold ε;linarith
  have hFx:F x<((-ε:ℝ):EReal):=by
    unfold F
    rw [←hEqX,←EReal.coe_add,EReal.coe_lt_coe_iff]
    unfold ε
    linarith
  let K:Set (Spatial 2):={y∈D|F y≤((-ε:ℝ):EReal)}
  have hxK:x∈K:=⟨hx,hFx.le⟩
  have hKD:K⊆D:=fun _ hy=>hy.1
  have hCl:closure K⊆D:=by
    intro e he
    have heC:e∈closure D:=closure_mono hKD he
    by_contra heD
    have hFr:e∈frontier D:=by rw [frontier,hD.interior_eq];exact ⟨heC,heD⟩
    have hV:=hv.2.2.2 e hFr (ε/4) (by positivity)
    have hWb:=hBoundary e hFr (ε/4) (by positivity)
    have hEv:∀ᶠy in 𝓝[D] e,((-ε/2:ℝ):EReal)≤F y:=by
      filter_upwards [hV,hWb] with y hy hyW
      have hyW':(-f e-ε/4:ℝ)≤ -W y:=by linarith
      have hA:=add_le_add hy (EReal.coe_le_coe_iff.mpr hyW')
      unfold F
      rw [←EReal.coe_add] at hA
      convert hA using 1 <;> congr 1 <;> ring
    have hEvK:∀ᶠy in 𝓝[K] e,((-ε/2:ℝ):EReal)≤F y:=
      hEv.filter_mono (nhdsWithin_mono _ hKD)
    haveI:NeBot (𝓝[K] e):=mem_closure_iff_nhdsWithin_neBot.mp he
    have hMem:∀ᶠy in 𝓝[K] e,y∈K:=self_mem_nhdsWithin
    have hEvK':∀ᶠy in 𝓝[K] e,F y≤((-ε:ℝ):EReal):=hMem.mono fun y hy=>hy.2
    obtain ⟨y,hy⟩:∃y,((-ε/2:ℝ):EReal)≤F y∧F y≤((-ε:ℝ):EReal):=(hEvK.and hEvK').exists
    have hh:=EReal.coe_le_coe_iff.mp (hy.1.trans hy.2)
    linarith
  have hCompact:IsCompact (closure K):=(hB.subset hKD).isCompact_closure
  obtain ⟨z,hz,hMin⟩:=LowerSemicontinuousOn.exists_isMinOn
    ⟨x,subset_closure hxK⟩ hCompact (hL.mono hCl)
  have hzD:z∈D:=hCl hz
  have hFz:F z≤F x:=hMin (subset_closure hxK)
  have hFzlt:F z<((-ε:ℝ):EReal):=hFz.trans_lt hFx
  have hMinAll:∀y∈D,F z≤F y:=by
    intro y hy
    by_cases hY:y∈K
    · exact hMin (subset_closure hY)
    · have hGt:((-ε:ℝ):EReal)<F y:=lt_of_not_ge (fun h=>hY ⟨hy,h⟩)
      exact hFzlt.le.trans hGt.le
  have hzTop:v z≠⊤:=by
    intro h
    simp [F,h] at hFzlt
  let m:ℝ:=(v z).toReal-W z
  have hzEq:(v z: EReal)=((v z).toReal:EReal):=(EReal.coe_toReal hzTop (hBot z hzD)).symm
  have hm:F z=(m:EReal):=by unfold F m;rw [hzEq,←EReal.coe_add];simp [sub_eq_add_neg]
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hD z hzD
  let t:=r/2
  have ht:0<t:=half_pos hr
  have htSub:closedBall z t⊆D:=(closedBall_subset_ball (by unfold t;linarith)).trans hball
  obtain ⟨g,hg⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere z t)
    ((hW.mono (sphere_subset_closedBall.trans htSub)).add continuousOn_const :
      ContinuousOn (fun y=>W y+m) (sphere z t))
  have hG:∀y∈sphere z t,(g y:EReal)≤v y:=by
    intro y hy
    rw [hg y hy]
    have h:=hMinAll y (htSub (sphere_subset_closedBall hy))
    rw [hm] at h
    have hh:(m:EReal)≤v y-(W y:EReal):=by
      simpa [F,sub_eq_add_neg,EReal.coe_neg] using h
    have he:=EReal.add_le_of_le_sub hh
    rw [←EReal.coe_add] at he
    simpa [add_comm] using he
  have H:=planarComparison_BCF_center hv.2.1 z ht htSub g hG
  have hFull:∀ᵐy∂harmonicMeasure (ball z t) z,y∈sphere z t:=by
    have H:=ellipticMeasure_frontier_full isOpen_ball (show z∈ball z t by simp [ht])
    rw [frontier_ball _ ht.ne'] at H
    exact ae_iff.mpr H
  obtain ⟨w,hw⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere z t)
    (hW.mono (sphere_subset_closedBall.trans htSub))
  have hEqG:ellipticRealExit (ball z t) g z=
      ellipticRealExit (ball z t) W z+m:=by
    have h1:ellipticRealExit (ball z t) g z=
      ellipticRealExit (ball z t) (fun y=>w y+m) z:=integral_congr_ae
      (hFull.mono fun y hy=>by
        rw [hg y hy]
        change W y+m=w y+m
        rw [hw y hy])
    rw [h1,ellipticRealExit_add_const (by norm_num) isOpen_ball isBounded_ball z
      w.continuous.measurable w.norm_coe_le_norm,
      show ellipticRealExit (ball z t) w z=ellipticRealExit (ball z t) W z from
        integral_congr_ae (hFull.mono fun y hy=>hw y hy)]
  rw [hEqG,hzEq,EReal.coe_le_coe_iff] at H
  have hSt:=hStrict z t ht htSub
  unfold m at H
  linarith

theorem planarUpper_strict_candidate {D:Set (Spatial 2)}{f W:Spatial 2→ℝ}
    (hW:ContinuousOn W D)(hStrict:planarStrictSupermean D W)
    (hBound:∃L:ℝ,∀y∈D,L≤W y)
    (hBoundary:ellipticBoundaryLower D f (fun y=>(W y:EReal))):
    planarUpperClass D f (fun y=>(W y:EReal)):=by
  refine ⟨(continuous_coe_real_ereal.comp_continuousOn hW).lowerSemicontinuousOn,
    planarStrictSupermean_comparison hW hStrict,?_,hBoundary⟩
  obtain ⟨L,hL⟩:=hBound
  exact ⟨L,fun y hy=>EReal.coe_le_coe_iff.mpr (hL y hy)⟩

#print axioms planarUpper_dominates_strictSubmean
#print axioms planarUpper_strict_candidate
end Caloric.Actual
