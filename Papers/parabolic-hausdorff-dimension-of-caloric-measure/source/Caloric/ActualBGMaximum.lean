import Caloric.ActualBGPerronDefs
import Caloric.ActualPositiveHeatClassical

/-! Analytic parabolic maximum principle on the genuine compact
interior cylinder. The time derivative sign is one-sided at the
truncated top, never incorrectly set to zero. Every spatial second
derivative is nonpositive at the maximizing point. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1800000

def bgLineRegular {n:ℕ}(U:Set (OrdinaryST n))(h:OrdinaryST n→ℝ):Prop:=
  ∀ z∈U,DifferentiableAt ℝ (fun t:ℝ=>h (z.1,t)) z.2 ∧
    ∀i:Fin n,ContDiffAt ℝ 2 (bgSpatialLine h z i) 0

theorem bgC21_lineRegular {n:ℕ}{U:Set (OrdinaryST n)}(hU:IsOpen U)
    {h:OrdinaryST n→ℝ}(hh:bgC21 U h):bgLineRegular U h:=by
  intro z hz
  have htOpen:IsOpen {t:ℝ|(z.1,t)∈U}:=hU.preimage (continuous_const.prodMk continuous_id)
  have hxOpen:IsOpen {x:Spatial n|(x,z.2)∈U}:=hU.preimage (continuous_id.prodMk continuous_const)
  have ht:ContDiffAt ℝ 1 (fun t:ℝ=>h (z.1,t)) z.2:=
    (hh.2.2.1 z.1).contDiffAt (htOpen.mem_nhds hz)
  refine ⟨ht.differentiableAt (by norm_num),?_⟩
  intro i
  have hx:ContDiffAt ℝ 2 (fun x:Spatial n=>h (x,z.2)) z.1:=
    (hh.2.1 z.2).contDiffAt (hxOpen.mem_nhds hz)
  have he:ContDiffAt ℝ 2 (fun s:ℝ=>z.1+s • (EuclideanSpace.basisFun (Fin n) ℝ) i) 0:=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hx':ContDiffAt ℝ 2 (fun x:Spatial n=>h (x,z.2))
      ((fun s:ℝ=>z.1+s • (EuclideanSpace.basisFun (Fin n) ℝ) i) 0):=by simpa using hx
  change ContDiffAt ℝ 2 ((fun x:Spatial n=>h (x,z.2))∘fun s:ℝ=>z.1+s • (EuclideanSpace.basisFun (Fin n) ℝ) i) 0
  exact hx'.comp 0 he

theorem bgSmooth_lineRegular {n:ℕ}{U:Set (OrdinaryST n)}{h:OrdinaryST n→ℝ}
    (hh:ContDiff ℝ 2 h):bgLineRegular U h:=by
  intro z hz
  refine ⟨(hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) _,?_⟩
  intro i
  exact (hh.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const)).contDiffAt

theorem bgSmooth_C21 {n:ℕ}{U:Set (OrdinaryST n)}{h:OrdinaryST n→ℝ}
    (hh:ContDiff ℝ 2 h):bgC21 U h:=by
  refine ⟨hh.continuous.continuousOn,?_⟩
  refine ⟨fun t=>(hh.comp (contDiff_id.prodMk contDiff_const)).contDiffOn,
    fun x=>((hh.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)).contDiffOn,?_⟩
  let e:Spatial n→L[ℝ] OrdinaryST n:=ContinuousLinearMap.inl ℝ (Spatial n) ℝ
  have he (z:OrdinaryST n):fderiv ℝ (fun x:Spatial n=>h (x,z.2)) z.1=(fderiv ℝ h z).comp e:=by
    have hA:HasFDerivAt (fun x:Spatial n=>(x,z.2)) e z.1:=by
      have hh : HasFDerivAt (fun x:Spatial n=>e x+(0,z.2)) e z.1:=e.hasFDerivAt.add_const _
      convert hh using 1
      ext x <;> simp [e]
    exact ((hh.differentiable (by norm_num) z).hasFDerivAt.comp z.1 hA).fderiv
  have hcont1:Continuous (fun z:OrdinaryST n=>fderiv ℝ (fun x:Spatial n=>h (x,z.2)) z.1):=by
    simp_rw [he]
    exact (hh.continuous_fderiv (by norm_num)).clm_comp continuous_const
  refine ⟨hcont1.continuousOn,?_⟩
  -- Mixed spatial derivatives remain spatial restrictions of the
  -- actual total Hessian, a continuous bilinear form.
  let E:((OrdinaryST n)→L[ℝ]ℝ)→L[ℝ](Spatial n→L[ℝ]ℝ):=
    (ContinuousLinearMap.compL ℝ (Spatial n) (OrdinaryST n) ℝ).flip e
  have hD (z:OrdinaryST n):fderiv ℝ (fun x:Spatial n=>
      fderiv ℝ (fun y:Spatial n=>h (y,z.2)) x) z.1=
      E.comp ((fderiv ℝ (fderiv ℝ h) z).comp e):=by
    have hA:HasFDerivAt (fun x:Spatial n=>(x,z.2)) e z.1:=by
      have hh : HasFDerivAt (fun x:Spatial n=>e x+(0,z.2)) e z.1:=e.hasFDerivAt.add_const _
      convert hh using 1
      ext x <;> simp [e]
    have he':(fun x:Spatial n=>fderiv ℝ (fun y:Spatial n=>h (y,z.2)) x)=
      fun x=>E (fderiv ℝ h (x,z.2)):=funext fun x=>he (x,z.2)
    rw [he']
    exact (E.hasFDerivAt.comp z.1
      (((hh.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt.comp z.1 hA)).fderiv
  have hcont2:Continuous (fun z:OrdinaryST n=>fderiv ℝ (fun x:Spatial n=>
      fderiv ℝ (fun y:Spatial n=>h (y,z.2)) x) z.1):=by
    simp_rw [hD]
    exact continuous_const.clm_comp (((hh.fderiv_right (m:=1) (by norm_num)).continuous_fderiv
      (by norm_num)).clm_comp continuous_const)
  refine ⟨hcont2.continuousOn,?_⟩
  have ht(z:OrdinaryST n):bgTimePartial h z=ordinaryPartial (physTimeDir n) h z:=by
    have hA:HasDerivAt (fun t:ℝ=>(z.1,t)) (physTimeDir n) z.2:=by
      change HasDerivAt (fun t:ℝ=>(z.1,t)) (0,1) z.2
      exact (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hh.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.2 hA).deriv
  rw [show bgTimePartial h=ordinaryPartial (physTimeDir n) h from funext ht]
  exact (ordinaryPartial_continuous _ (hh.of_le (by norm_num))).continuousOn

theorem bgSmooth_lineDefect_eq {n:ℕ}{h:OrdinaryST n→ℝ}
    (hh:ContDiff ℝ 2 h)(z:OrdinaryST n):bgLineDefect h z=physDefect h z:=by
  have ht: bgTimePartial h z=ordinaryPartial (physTimeDir n) h z:=by
    have hA:HasDerivAt (fun t:ℝ=>(z.1,t)) (physTimeDir n) z.2:=by
      change HasDerivAt (fun t:ℝ=>(z.1,t)) (0,1) z.2
      exact (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hh.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt z.2 hA).deriv
  have hs(i:Fin n):bgSpaceSecond h z i=ordinarySecond (physSpaceDir n i) h z:=by
    unfold bgSpaceSecond ordinarySecond
    rw [ordinaryPartial_line_eq ((ordinaryPartial_contDiff _ hh).differentiable (by norm_num) z)]
    have hd(s:ℝ):deriv (bgSpatialLine h z i) s=
      ordinaryPartial (physSpaceDir n i) h (z+s • physSpaceDir n i):=by
      let e:OrdinaryST n:=physSpaceDir n i
      have hA:HasDerivAt (fun u:ℝ=>z+u • e) e s:=by simpa using ((hasDerivAt_id s).smul_const e).const_add z
      have hD:=((hh.differentiable (by norm_num) (z+s • e)).hasFDerivAt.comp_hasDerivAt s hA).deriv
      have heq:bgSpatialLine h z i=(fun u:ℝ=>h (z+u • e)):=by
        funext u
        unfold bgSpatialLine e physSpaceDir
        congr 1
        ext <;> simp
      rw [heq]
      exact hD
    rw [funext hd]
  simp [bgLineDefect,physDefect,physLap,ht,hs]

/-- Local version of the second derivative maximum test, requiring
only a neighborhood (the cylinder has actual spatial sides). -/
theorem bgLocalMax_second_nonpos {f:ℝ→ℝ}(hf:ContDiffAt ℝ 2 f 0)
    (hm:IsLocalMax f 0):deriv (deriv f) 0≤0:=by
  by_contra! hp
  have hzero:=hm.deriv_eq_zero
  have he:=deriv_pos_right_of_sign_deriv
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hp hzero))
  have hM:∀ᶠt in 𝓝[Set.Ioi 0] 0,f t≤f 0:=nhdsWithin_le_nhds hm
  have hC:∀ᶠt in 𝓝 0,ContDiffAt ℝ 2 f t:=hf.eventually (by norm_num)
  have hC':∀ᶠt in 𝓝[Set.Ioi 0] 0,ContDiffAt ℝ 2 f t:=nhdsWithin_le_nhds hC
  obtain ⟨b,hb,hSub⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and (hM.and hC'))
  let c:=b/2
  have hc:0<c:=half_pos hb
  have hcb:c<b:=half_lt_self hb
  have hcont:ContinuousOn f (Icc 0 c):=by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with heq|hpos
    · rw [←heq]
      exact hf.continuousAt.continuousWithinAt
    · exact (hSub ⟨hpos,ht.2.trans_lt hcb⟩).2.2.continuousAt.continuousWithinAt
  have hmono:=strictMonoOn_of_deriv_pos (convex_Icc 0 c) hcont (fun t ht=>by
    rw [interior_Icc] at ht
    exact (hSub ⟨ht.1,ht.2.trans hcb⟩).1)
  exact (not_lt_of_ge (hSub ⟨hc,hcb⟩).2.1) (hmono ⟨le_rfl,hc.le⟩ ⟨hc.le,le_rfl⟩ hc)

theorem bgLineRegular_sub_time {n:ℕ}{U:Set (OrdinaryST n)}{h v:OrdinaryST n→ℝ}
    (hh:bgLineRegular U h)(hv:bgLineRegular U v)(a ε:ℝ):
    bgLineRegular U (fun z=>h z-v z-ε*(z.2-a)):=by
  intro z hz
  have hh' := hh z hz
  have hv' := hv z hz
  have hpoly:HasDerivAt (fun t:ℝ=>ε*(t-a)) ε z.2:=by simpa using ((hasDerivAt_id z.2).sub_const a).const_mul ε
  refine ⟨(hh'.1.sub hv'.1).sub hpoly.differentiableAt,?_⟩
  intro i
  change ContDiffAt ℝ 2 (fun t=>bgSpatialLine h z i t-bgSpatialLine v z i t-ε*(z.2-a)) 0
  exact ((hh'.2 i).sub (hv'.2 i)).sub contDiffAt_const

theorem bgLineDefect_sub_time {n:ℕ}{U:Set (OrdinaryST n)}{h v:OrdinaryST n→ℝ}
    (hh:bgLineRegular U h)(hv:bgLineRegular U v){z:OrdinaryST n}(hz:z∈U)(a ε:ℝ):
    bgLineDefect (fun w=>h w-v w-ε*(w.2-a)) z=
      bgLineDefect h z-bgLineDefect v z+ε:=by
  have hh' := hh z hz
  have hv' := hv z hz
  have hp:HasDerivAt (fun t:ℝ=>ε*(t-a)) ε z.2:=by simpa using (((hasDerivAt_id z.2).sub_const a).const_mul ε)
  have ht:=((hh'.1.hasDerivAt.sub hv'.1.hasDerivAt).sub hp).deriv
  have hs(i:Fin n):bgSpaceSecond (fun w=>h w-v w-ε*(w.2-a)) z i=
      bgSpaceSecond h z i-bgSpaceSecond v z i:=by
    let f:=bgSpatialLine h z i
    let g:=bgSpatialLine v z i
    have hf:ContDiffAt ℝ 2 f 0:=hh'.2 i
    have hg:ContDiffAt ℝ 2 g 0:=hv'.2 i
    have hd:deriv (bgSpatialLine (fun w=>h w-v w-ε*(w.2-a)) z i)=ᶠ[𝓝 0]
        (fun t=>deriv f t-deriv g t):=by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with t ht hu
      exact (((ht.differentiableAt (by norm_num)).hasDerivAt.sub
        (hu.differentiableAt (by norm_num)).hasDerivAt).sub_const _).deriv
    unfold bgSpaceSecond
    rw [hd.deriv_eq]
    exact ((hf.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.sub
      ((hg.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt |>.deriv
  unfold bgLineDefect
  rw [show bgTimePartial (fun w=>h w-v w-ε*(w.2-a)) z=bgTimePartial h z-bgTimePartial v z-ε from ht]
  simp_rw [hs,Finset.sum_sub_distrib]
  ring

/-- Strongly subcaloric test cannot attain a positive maximum away
from bottom and lateral boundary, even at its latest admissible time. -/
theorem bg_strict_maximum {n:ℕ}(x:Spatial n){r a b:ℝ}(hr:0<r)(hab:a<b)
    {g:OrdinaryST n→ℝ}(hc:ContinuousOn g (bgClosedCylinder x r a b))
    (hg:bgLineRegular (bgCylinder x r a b) g)
    (hP:∀z∈bgCylinder x r a b,0<bgLineDefect g z)
    (hB:∀z∈bgParabolicCylinderBoundary x r a b,g z≤0):
    ∀z∈bgCylinder x r a b,g z≤0:=by
  intro z hz
  by_contra! hpos
  let K:=bgClosedCylinder x r a z.2
  have hzK:z∈K:=⟨ball_subset_closedBall hz.1,hz.2.1.le,le_rfl⟩
  have hK:K⊆bgClosedCylinder x r a b:=by
    rintro w ⟨hw,ht⟩
    exact ⟨hw,ht.1,ht.2.trans hz.2.2.le⟩
  obtain ⟨w,hw,hmax⟩:∃w∈K,IsMaxOn g K w:=
    (bgClosedCylinder_compact x r a z.2).exists_isMaxOn ⟨z,hzK⟩ (hc.mono hK)
  have hwpos:0<g w:=hpos.trans_le (hmax hzK)
  have hwOpen:w∈bgCylinder x r a b:=by
    refine ⟨?_ ,?_ ,hw.2.2.trans_lt hz.2.2⟩
    · change dist w.1 x<r
      have hwle:dist w.1 x≤r:=hw.1
      apply lt_of_le_of_ne hwle
      intro he
      exact hwpos.not_ge (hB w (Or.inr ⟨he,(hK hw).2⟩))
    · apply lt_of_le_of_ne hw.2.1
      intro he
      exact hwpos.not_ge (hB w (Or.inl ⟨hw.1,he.symm⟩))
  have hwreg:=hg w hwOpen
  have htime:0≤bgTimePartial g w:=by
    let f(t:ℝ):=g (w.1,t)
    have hmax':IsMaxOn f (Icc a w.2) w.2:=fun t ht=>hmax ⟨hw.1,ht.1,ht.2.trans hw.2.2⟩
    have hcone:a-w.2∈posTangentConeAt (Icc a w.2) w.2:=by
      apply sub_mem_posTangentConeAt_of_segment_subset
      rw [segment_symm,segment_eq_Icc hwOpen.2.1.le]
    have hF:=hmax'.isLocalMaxOn.hasFDerivWithinAt_nonpos
      hwreg.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hcone
    change (a-w.2)*bgTimePartial g w≤0 at hF
    by_contra! hn
    exact (not_lt_of_ge hF) (mul_pos_of_neg_of_neg (sub_neg.mpr hwOpen.2.1) hn)
  have hspace(i:Fin n):bgSpaceSecond g w i≤0:=by
    let e:= (EuclideanSpace.basisFun (Fin n) ℝ) i
    have hnear:∀ᶠ t:ℝ in 𝓝 0,w.1+t • e∈ball x r:=by
      have hh:Continuous (fun t:ℝ=>w.1+t • e):=by fun_prop
      have hN:ball x r∈𝓝 w.1:=isOpen_ball.mem_nhds hwOpen.1
      have hT:Tendsto (fun t:ℝ=>w.1+t • e) (𝓝 0) (𝓝 w.1):=by simpa using (hh.continuousAt (x:=0)).tendsto
      exact hT.eventually hN
    have hloc:IsLocalMax (bgSpatialLine g w i) 0:=by
      filter_upwards [hnear] with t ht
      have h:=hmax (show (w.1+t • e,w.2)∈K from ⟨ball_subset_closedBall ht,hw.2⟩)
      simpa [bgSpatialLine,e] using h
    exact bgLocalMax_second_nonpos (hwreg.2 i) hloc
  have hsum:∑i:Fin n,bgSpaceSecond g w i≤0:=Finset.sum_nonpos fun i _=>hspace i
  have hh:=hP w hwOpen
  unfold bgLineDefect at hh
  linarith

theorem bg_classical_comparison {n:ℕ}(x:Spatial n){r a b:ℝ}(hr:0<r)(hab:a<b)
    {h v:OrdinaryST n→ℝ}
    (hh:ContinuousOn h (bgClosedCylinder x r a b))
    (hv:ContinuousOn v (bgClosedCylinder x r a b))
    (hhr:bgLineRegular (bgCylinder x r a b) h)
    (hvr:bgLineRegular (bgCylinder x r a b) v)
    (hP:∀z∈bgCylinder x r a b,bgLineDefect v z≤bgLineDefect h z)
    (hB:∀z∈bgParabolicCylinderBoundary x r a b,h z≤v z):
    ∀z∈bgCylinder x r a b,h z≤v z:=by
  intro z hz
  by_contra! hn
  let ε:ℝ:=(h z-v z)/(2*(z.2-a))
  have hε:0<ε:=div_pos (sub_pos.mpr hn) (by linarith [hz.2.1])
  let g (w:OrdinaryST n):=h w-v w-ε*(w.2-a)
  have hc:ContinuousOn g (bgClosedCylinder x r a b):=
    (hh.sub hv).sub (continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn
  have hg:=bgLineRegular_sub_time hhr hvr a ε
  have hi:∀w∈bgCylinder x r a b,0<bgLineDefect g w:=by
    intro w hw
    rw [bgLineDefect_sub_time hhr hvr hw]
    linarith [hP w hw]
  have hb:∀w∈bgParabolicCylinderBoundary x r a b,g w≤0:=by
    intro w hw
    have hTime:= (bgParabolicCylinderBoundary_subset x r a b hab.le hw).2.1
    unfold g
    linarith [hB w hw,mul_nonneg hε.le (sub_nonneg.mpr hTime)]
  have h:=bg_strict_maximum x hr hab hc hg hi hb z hz
  have hden: z.2-a≠0:=sub_ne_zero.mpr hz.2.1.ne'
  dsimp [g,ε] at h
  field_simp [hden] at h
  nlinarith [hz.2.1]

theorem bg_hypertemperature_of_smooth_supersolution {n:ℕ}(Ω:Set (SpaceTime n))
    (v:OrdinaryST n→ℝ)(hv:ContDiff ℝ 2 v)(hPDE:∀z,physDefect v z≤0):
    bgHypertemperature Ω (fun z=>(v (paraValue z):EReal)):=by
  have hV:Continuous (fun z:SpaceTime n=>(v (paraValue z):EReal)):=
    continuous_coe_real_ereal.comp (hv.continuous.comp continuous_paraValue)
  refine ⟨hV.lowerSemicontinuous.lowerSemicontinuousOn Ω,?_⟩
  intro x r a b hr hab hS h hc hTemp hB z hz
  have hOpen:IsOpen (bgCylinder x r a b):=isOpen_ball.prod isOpen_Ioo
  apply EReal.coe_le_coe_iff.mpr
  apply bg_classical_comparison x hr hab hc hv.continuous.continuousOn
    (bgC21_lineRegular hOpen hTemp.1) (bgSmooth_lineRegular hv) _ _ z hz
  · intro w hw
    rw [hTemp.2 w hw,bgSmooth_lineDefect_eq hv w]
    exact hPDE w
  · intro w hw
    exact EReal.coe_le_coe_iff.mp (by simpa using hB w hw)

end Caloric.Actual
