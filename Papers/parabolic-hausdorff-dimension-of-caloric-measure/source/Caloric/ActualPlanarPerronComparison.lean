import Caloric.ActualEllipticPerronDefs
import Caloric.ActualEllipticPoissonApprox
import Caloric.ActualEllipticDCApprox
import Caloric.ActualEllipticMollify
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-! The literal classical planar harmonic Perron class, in the
real-linear isometric spatial chart diskCoordinate : R² ≃ ℂ.
Classical tests use Mathlib's complex-plane real Laplacian. Neither
the normalized circle measure nor Brownian appears in the class
definition. Actual analytic approximation gives its exact centered
exit comparison for arbitrary continuous sphere data. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Complex Real InnerProductSpace
set_option maxHeartbeats 4000000

def planarBallComparison (D:Set (Spatial 2))(v:Spatial 2→EReal):Prop:=
  ∀(c:Spatial 2)(r:ℝ),0<r→closedBall c r⊆D→
    ∀h:ℂ→ℝ,ContinuousOn h (closedBall (diskCoordinate c) r)→
      HarmonicOnNhd h (ball (diskCoordinate c) r)→
      (∀y∈sphere c r,(h (diskCoordinate y):EReal)≤v y)→
      ∀y∈ball c r,(h (diskCoordinate y):EReal)≤v y

def planarUpperClass (D:Set (Spatial 2))(f:Spatial 2→ℝ)(v:Spatial 2→EReal):Prop:=
  LowerSemicontinuousOn v D∧planarBallComparison D v∧
    (∃L:ℝ,∀y∈D,(L:EReal)≤v y)∧ellipticBoundaryLower D f v

def planarPerronUpper (D:Set (Spatial 2))(f:Spatial 2→ℝ)(x:Spatial 2):EReal:=
  sInf {a|∃v:Spatial 2→EReal,planarUpperClass D f v∧a=v x}

def planarPerronLower (D:Set (Spatial 2))(f:Spatial 2→ℝ)(x:Spatial 2):EReal:=
  -planarPerronUpper D (fun y=>-f y) x

theorem planarPerronUpper_le_member {D:Set (Spatial 2)}{f:Spatial 2→ℝ}
    {v:Spatial 2→EReal}(hv:planarUpperClass D f v)(x:Spatial 2):
    planarPerronUpper D f x≤v x:=sInf_le ⟨v,hv,rfl⟩

theorem planarCoordinate_ball {c y:Spatial 2}{r:ℝ}:
    diskCoordinate y∈ball (diskCoordinate c) r↔y∈ball c r:=by
  simp [mem_ball,diskCoordinate.dist_map]

theorem planarCoordinate_sphere {c y:Spatial 2}{r:ℝ}:
    diskCoordinate y∈sphere (diskCoordinate c) r↔y∈sphere c r:=by
  rw [mem_sphere,mem_sphere,diskCoordinate.dist_map]

theorem planarCoordinate_closedBall {c y:Spatial 2}{r:ℝ}:
    diskCoordinate y∈closedBall (diskCoordinate c) r↔y∈closedBall c r:=by
  simp [mem_closedBall,diskCoordinate.dist_map]

theorem planarHarmonic_disk_minorant (c:Spatial 2){r:ℝ}(hr:0<r)
    (f:Spatial 2→ᵇℝ){ε:ℝ}(hε:0<ε):
    ∃h:ℂ→ℝ,ContinuousOn h (closedBall (diskCoordinate c) r)∧
      HarmonicOnNhd h (ball (diskCoordinate c) r)∧
      (∀y∈sphere c r,h (diskCoordinate y)≤f y)∧
      h (diskCoordinate c)=ellipticRealExit (ball c r) f c-ε:=by
  let T:ℂ→Spatial 2:=fun z=>c+r • diskCoordinate.symm z
  have hT:Continuous T:=continuous_const.add (diskCoordinate.symm.continuous.const_smul r)
  let g:ℂ→ᵇℝ:=f.compContinuous ⟨T,hT⟩
  obtain ⟨κ,hκ,hκ1,hApprox⟩:=ellipticPoisson_uniform_radial g hε
  let F:ℂ→ℂ:=fun z=>(κ/r:ℝ) • (z-diskCoordinate c)
  have hF:∀z∈closedBall (diskCoordinate c) r,F z∈ball (0:ℂ) 1:=by
    intro z hz
    have hZ:‖z-diskCoordinate c‖≤r:=by simpa [dist_eq_norm] using mem_closedBall.mp hz
    rw [mem_ball,dist_zero_right]
    rw [show ‖F z‖=(κ/r)*‖z-diskCoordinate c‖ from by
      unfold F;rw [norm_smul,Real.norm_of_nonneg (div_nonneg hκ.le hr.le)]]
    have he:=mul_le_mul_of_nonneg_left hZ (div_nonneg hκ.le hr.le)
    exact he.trans_lt (by field_simp;exact hκ1)
  have hFa:∀z:ℂ,AnalyticAt ℂ F z:=by
    intro z
    change AnalyticAt ℂ (fun z=>(↑(κ/r):ℂ)*(z-diskCoordinate c)) z
    exact analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  let H:ℂ→ℂ:=ellipticHerglotz g∘F
  have hHa:∀z∈closedBall (diskCoordinate c) r,AnalyticAt ℂ H z:=fun z hz=>
    ((ellipticHerglotz_analytic g) (F z) (hF z hz)).comp (hFa z)
  let h:ℂ→ℝ:=fun z=>(H z).re-ε
  have hH:∀z∈closedBall (diskCoordinate c) r,HarmonicAt h z:=fun z hz=>
    (hHa z hz).harmonicAt_re.sub (harmonicAt_const ε)
  refine ⟨h,(show HarmonicOnNhd h (closedBall (diskCoordinate c) r) from hH).continuousOn,
    fun z hz=>hH z (ball_subset_closedBall hz),?_,?_⟩
  · intro y hy
    let ζ:ℂ:=(1/r:ℝ) • (diskCoordinate y-diskCoordinate c)
    have hY:‖diskCoordinate y-diskCoordinate c‖=r:=by
      simpa [dist_eq_norm] using mem_sphere.mp (planarCoordinate_sphere.mpr hy)
    have hζ:ζ∈sphere (0:ℂ) 1:=by
      rw [mem_sphere,dist_zero_right]
      unfold ζ
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg zero_le_one hr.le),hY]
      field_simp
    have hFζ:F (diskCoordinate y)=κ • ζ:=by
      unfold F ζ
      rw [smul_smul]
      congr 1
      ring
    have hgζ:g ζ=f y:=by
      change f (c+r • diskCoordinate.symm ζ)=f y
      unfold ζ
      rw [map_smul,map_sub,diskCoordinate.symm_apply_apply,diskCoordinate.symm_apply_apply,smul_smul,
        show r*(1/r)=1 by field_simp,one_smul]
      congr 1
      abel
    have hErr:=hApprox ζ hζ
    rw [←hFζ,hgζ,Real.norm_eq_abs,abs_le] at hErr
    unfold h H
    simp only [Function.comp_apply]
    rw [←ellipticPoisson_eq_re g (hF _ (sphere_subset_closedBall (planarCoordinate_sphere.mpr hy)))]
    linarith
  · have h0:F (diskCoordinate c)=0:=by simp [F]
    unfold h H
    simp only [Function.comp_apply]
    rw [h0,←ellipticPoisson_eq_re g (by simp),ellipticPoisson_center]
    congr 1
    rw [ellipticRealExit,ellipticBallExit_BCF_circle c hr]
    conv_rhs => rw [Real.circleAverage_eq_circleAverage_zero_one]
    apply Real.circleAverage_congr_sphere
    intro z hz
    change f (c+r • diskCoordinate.symm z)=f (diskCoordinate.symm ((r:ℂ)*z+diskCoordinate c))
    have he:diskCoordinate.symm ((r:ℂ)*z+diskCoordinate c)=c+r • diskCoordinate.symm z:=by
      rw [show (r:ℂ)*z=r • z from rfl,map_add,map_smul,diskCoordinate.symm_apply_apply,add_comm]
    rw [he]

theorem planarComparison_BCF_center {D:Set (Spatial 2)}{v:Spatial 2→EReal}
    (hv:planarBallComparison D v)(c:Spatial 2){r:ℝ}(hr:0<r)(hD:closedBall c r⊆D)
    (f:Spatial 2→ᵇℝ)(hF:∀y∈sphere c r,(f y:EReal)≤v y):
    ((ellipticRealExit (ball c r) f c:ℝ):EReal)≤v c:=by
  apply le_of_forall_lt
  intro a ha
  obtain ⟨ε,hε,hGap⟩:∃ε:ℝ,0<ε∧a<((ellipticRealExit (ball c r) f c-ε:ℝ):EReal):=by
    by_cases haBot:a=⊥
    · refine ⟨1,zero_lt_one,?_⟩
      rw [haBot]
      exact EReal.bot_lt_coe _
    · have haTop:a≠⊤:=ne_top_of_lt ha
      have hae:(a.toReal:EReal)=a:=EReal.coe_toReal haTop haBot
      have hlt:a.toReal<ellipticRealExit (ball c r) f c:=by
        exact EReal.coe_lt_coe_iff.mp (hae.symm ▸ ha)
      refine ⟨(ellipticRealExit (ball c r) f c-a.toReal)/2,by linarith,?_⟩
      calc
        a=(a.toReal:EReal):=hae.symm
        _ < _:=EReal.coe_lt_coe_iff.mpr (by linarith)
  obtain ⟨h,hc,hh,hMinor,hAt⟩:=planarHarmonic_disk_minorant c hr f hε
  have hBoundary:∀y∈sphere c r,(h (diskCoordinate y):EReal)≤v y:=fun y hy=>
    (EReal.coe_le_coe_iff.mpr (hMinor y hy)).trans (hF y hy)
  have hComp:=hv c r hr hD h hc hh hBoundary c (by simp [hr])
  rw [hAt] at hComp
  exact hGap.trans_le hComp

theorem planarClassical_local_mean {h:ℂ→ℝ}(c:Spatial 2){r:ℝ}(hr:0<r)
    (hH:HarmonicOnNhd h (closedBall (diskCoordinate c) r)):
    ellipticRealExit (ball c r) (h∘diskCoordinate) c=h (diskCoordinate c):=by
  have hCont:ContinuousOn (h∘diskCoordinate) (sphere c r):=
    hH.continuousOn.comp diskCoordinate.continuous.continuousOn
      (fun y hy=>sphere_subset_closedBall (planarCoordinate_sphere.mpr hy))
  obtain ⟨f,hf⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere c r) hCont
  have hFull:∀ᵐy∂harmonicMeasure (ball c r) c,y∈sphere c r:=by
    have H:=ellipticMeasure_frontier_full isOpen_ball (show c∈ball c r by simp [hr])
    rw [frontier_ball _ hr.ne'] at H
    exact ae_iff.mpr H
  rw [ellipticRealExit,integral_congr_ae (hFull.mono fun y hy=>(hf y hy).symm),
    ellipticBallExit_BCF_circle c hr f]
  calc
    _=Real.circleAverage h (diskCoordinate c) r:=by
      apply Real.circleAverage_congr_sphere
      intro z hz
      have hy:diskCoordinate.symm z∈sphere c r:=planarCoordinate_sphere.mp (by simpa [abs_of_pos hr] using hz)
      simp [hf _ hy,Function.comp_def]
    _=h (diskCoordinate c):=InnerProductSpace.HarmonicOnNhd.circleAverage_eq
      (by simpa [abs_of_pos hr] using hH)

def planarStrictSupermean (D:Set (Spatial 2))(v:Spatial 2→ℝ):Prop:=
  ∀c:Spatial 2,∀r>0,closedBall c r⊆D→ellipticRealExit (ball c r) v c<v c

def planarStrictSubmean (D:Set (Spatial 2))(v:Spatial 2→ℝ):Prop:=
  ∀c:Spatial 2,∀r>0,closedBall c r⊆D→v c<ellipticRealExit (ball c r) v c

/-- A real continuous strict supermean function satisfies classical
Laplacian-zero comparison by an interior maximum argument. -/
theorem planarStrictSupermean_comparison {D:Set (Spatial 2)}{v:Spatial 2→ℝ}
    (hv:ContinuousOn v D)(hV:planarStrictSupermean D v):
    planarBallComparison D (fun y=>(v y:EReal)):=by
  intro c r hr hD h hc hh hb x hx
  by_contra! hOut
  have hOut':v x<h (diskCoordinate x):=EReal.coe_lt_coe_iff.mp hOut
  let F(y:Spatial 2):ℝ:=h (diskCoordinate y)-v y
  have hF:ContinuousOn F (closedBall c r):=
    (hc.comp diskCoordinate.continuous.continuousOn
      (fun y hy=>planarCoordinate_closedBall.mpr hy)).sub (hv.mono hD)
  obtain ⟨z,hz,hMax⟩:∃z∈closedBall c r,IsMaxOn F (closedBall c r) z:=
    (isCompact_closedBall c r).exists_isMaxOn ⟨x,ball_subset_closedBall hx⟩ hF
  have hPos:0<F z:=(sub_pos.mpr hOut').trans_le (hMax (ball_subset_closedBall hx))
  have hzIn:z∈ball c r:=by
    by_contra hzOut
    have hzS:z∈sphere c r:=mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz)
      (le_of_not_gt (show ¬dist z c<r from by simpa [mem_ball] using hzOut)))
    exact (not_lt_of_ge (sub_nonpos.mpr (EReal.coe_le_coe_iff.mp (hb z hzS)))) hPos
  obtain ⟨s,hs,hSmall⟩:=Metric.isOpen_iff.mp isOpen_ball z hzIn
  let t:=s/2
  have ht:0<t:=half_pos hs
  have hB:closedBall z t⊆ball c r:=(closedBall_subset_ball (by unfold t;linarith)).trans hSmall
  have hHarm:HarmonicOnNhd h (closedBall (diskCoordinate z) t):=by
    intro w hw
    let y:=diskCoordinate.symm w
    have hY:y∈closedBall z t:=planarCoordinate_closedBall.mp (by simpa [y] using hw)
    exact hh w (by simpa [y] using planarCoordinate_ball.mpr (hB hY))
  have hFull:∀ᵐy∂harmonicMeasure (ball z t) z,y∈sphere z t:=by
    have H:=ellipticMeasure_frontier_full isOpen_ball (show z∈ball z t by simp [ht])
    rw [frontier_ball _ ht.ne'] at H
    exact ae_iff.mpr H
  obtain ⟨g,hg⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere z t)
    (hv.mono (sphere_subset_closedBall.trans (hB.trans (ball_subset_closedBall.trans hD))))
  obtain ⟨f,hf⟩:=ellipticContinuousOn_compact_extend (isCompact_sphere z t)
    ((hc.comp diskCoordinate.continuous.continuousOn
      (fun y hy=>planarCoordinate_closedBall.mpr (ball_subset_closedBall (hB (sphere_subset_closedBall hy))))))
  letI:IsProbabilityMeasure (harmonicMeasure (ball z t) z):=ellipticMeasure_probability_all (by norm_num) isOpen_ball isBounded_ball z
  have hA:∀ᵐy∂harmonicMeasure (ball z t) z,f y-F z≤g y:=by
    filter_upwards [hFull] with y hy
    have hMaxy:=hMax (ball_subset_closedBall (hB (sphere_subset_closedBall hy)))
    rw [hf _ hy,hg _ hy]
    change F y≤F z at hMaxy
    change h (diskCoordinate y)-F z≤v y
    unfold F at hMaxy ⊢
    linarith
  have hI:=ellipticRealExit_integrable (D:=ball z t) isOpen_ball z f.continuous.measurable f.norm_coe_le_norm
  have hJ:=ellipticRealExit_integrable (D:=ball z t) isOpen_ball z g.continuous.measurable g.norm_coe_le_norm
  have H:=integral_mono_ae (hI.sub (integrable_const (F z))) hJ hA
  change (∫y,f y-F z∂harmonicMeasure (ball z t) z)≤(∫y,g y∂harmonicMeasure (ball z t) z) at H
  rw [integral_sub hI (integrable_const _),integral_const,Measure.real,measure_univ,
    ENNReal.toReal_one,one_smul] at H
  change ellipticRealExit (ball z t) f z-F z≤ellipticRealExit (ball z t) g z at H
  have hEqF:ellipticRealExit (ball z t) f z=h (diskCoordinate z):=by
    rw [ellipticRealExit,integral_congr_ae (hFull.mono fun y hy=>hf y hy)]
    exact planarClassical_local_mean z ht hHarm
  have hEqG:ellipticRealExit (ball z t) g z=ellipticRealExit (ball z t) v z:=
    integral_congr_ae (hFull.mono fun y hy=>hg y hy)
  rw [hEqF,hEqG] at H
  have hStrict:=hV z t ht (hB.trans (ball_subset_closedBall.trans hD))
  unfold F at H
  linarith

#print axioms planarHarmonic_disk_minorant
#print axioms planarComparison_BCF_center
#print axioms planarClassical_local_mean
#print axioms planarStrictSupermean_comparison
end Caloric.Actual
