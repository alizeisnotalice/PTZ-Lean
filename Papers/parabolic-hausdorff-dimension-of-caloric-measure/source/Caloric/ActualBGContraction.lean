import Caloric.ActualBGMollifiedPDE
import Caloric.ActualBGContractGeometry
import Caloric.ActualCylinderContinuousData
import Caloric.ActualBGLowerApproximants

/-! Analytic comparison implies the genuine stopped-ball mean.
Parabolic affine contraction sends the entire closed local cylinder
strictly inside itself. After smoothing the actual exit solution,
compose with this contraction (heat-invariant) to obtain a smooth
classical test on the original cylinder, uniformly close to its
prescribed continuous datum along the parabolic boundary. No
comparison property of the original Brownian solution is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real Function
set_option maxHeartbeats 1800000

/-- The core local cylinder comparison. The uniform boundary limit
is an actual stochastic concentration theorem on the exact regular
bottom/lateral cylinder, and the smooth PDE is separately derived
from the Gaussian generator. -/
theorem bg_hypertemperature_compare_cylinder_exit {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){z:SpaceTime (n+1)}(hz:z∈Ω)
    {v:SpaceTime (n+1)→EReal}(hv:bgHypertemperature Ω v)
    (f:SpaceTime (n+1)→ᵇℝ)
    (hB:∀ e∈actualBallCylinderParabolicBoundary z.1 (bgLocalRadius Ω z)
      (timeValue z.2-(bgLocalRadius Ω z)^2) (timeValue z.2+(bgLocalRadius Ω z)^2),
      (f e:EReal)≤v e):
    (bgExitValue (bgLocalBall Ω z) f z:EReal)≤v z:=by
  let r:=bgLocalRadius Ω z
  have hr:0<r:=bgLocalRadius_pos hΩ hC hz
  let a:=timeValue z.2-r^2
  let b:=timeValue z.2+r^2
  have hab:a<b:=by unfold a b;nlinarith [sq_pos_of_pos hr]
  let D:=actualBallCylinder z.1 r a b
  have hD:IsOpen D:=actualBallCylinder_open _ _ _ _
  have hDE:D=bgLocalBall Ω z:=(bgLocalBall_eq_cylinder Ω z hr).symm
  have hDc:Dᶜ.Nonempty:=by
    refine ⟨(z.1,timeMake a),?_⟩
    intro hw
    exact (lt_irrefl a) ((actualBallCylinder_mem z.1 r a b _).mp hw).2.1
  have hTime:∀w∈D,timeValue w.2∈Ioo a b:=fun w hw=>(actualBallCylinder_mem _ _ _ _ _).mp hw |>.2
  have hzD:z∈D:=by rw [hDE];exact mem_ball_self hr
  have hSub:paraMake '' bgClosedCylinder z.1 r a b⊆Ω:=by
    rw [bgClosedCenteredCylinder_eq_ball z hr]
    exact bgLocalClosedBall_inside hΩ hC hz
  let z₀:=paraValue z
  have hPara:paraMake z₀=z:=paraMake_value _
  rw [←hDE]
  -- v(z) may be +∞. Compare every real number strictly less than
  -- the finite Brownian value, so no subtraction from infinity.
  -- It is enough to prove every finite real strict lower threshold.
  suffices Hthreshold:∀q:ℝ,q<bgExitValue D f z→(q:EReal)<v z by
    by_contra! hn
    have hne:v z≠⊤:=ne_top_of_lt hn
    by_cases hbot:v z=⊥
    · rw [hbot] at Hthreshold
      exact (not_lt_of_ge bot_le) (Hthreshold (bgExitValue D f z-1) (by linarith))
    · have hh:v z=(v z).toReal:= (EReal.coe_toReal hne hbot).symm
      have hR:(v z).toReal<bgExitValue D f z:=by rw [←EReal.coe_lt_coe_iff,←hh];exact hn
      have h:=Hthreshold (v z).toReal hR
      rw [←hh] at h
      exact (lt_irrefl _ h)
  intro q hqR
  let η:ℝ:=(bgExitValue D f z-q)/4
  have hη:0<η:=by unfold η;positivity
  obtain ⟨d,hd,hUniform⟩:=actualBallCylinderSolution_uniform_boundary z.1 hr hab f hη
  have hκ:∃κ:ℝ,0<κ∧κ<1∧r*√(1-κ^2)<d/2:=by
    have hCont:Continuous (fun κ:ℝ=>r*√(1-κ^2)):=by fun_prop
    have hNear:∀ᶠκ:ℝ in 𝓝[Set.Iio 1] 1,r*√(1-κ^2)<d/2:=by
      have hh:r*√(1-(1:ℝ)^2)<d/2:=by simp;linarith
      exact nhdsWithin_le_nhds ((hCont.continuousAt (x:=1)).tendsto.eventually_lt_const hh)
    have hPos:∀ᶠκ:ℝ in 𝓝[Set.Iio 1] 1,0<κ:=nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hWithin:∀ᶠκ:ℝ in 𝓝[Set.Iio 1] 1,κ<1:=self_mem_nhdsWithin
    obtain ⟨κ,hκ1,hκ2,hκ3⟩:∃κ:ℝ,κ<1∧0<κ∧r*√(1-κ^2)<d/2:=
      (hWithin.and (hPos.and hNear)).exists
    exact ⟨κ,hκ2,hκ1,hκ3⟩
  obtain ⟨κ,hκ0,hκ1,hκd⟩:=hκ
  let δ:ℝ:=(1-κ)*r/4
  have hδ:0<δ:=by unfold δ;positivity
  have hcontZ:ContinuousAt (bgExitValue D f) z:=by
    have h:=actualBallCylinderSolution_interior_continuous z.1 r hab f z hzD
    have he:bgExitValue D f=ᶠ[𝓝 z]actualBallCylinderSolution z.1 r a b f:=by
      filter_upwards [hD.mem_nhds hzD] with w hw
      rw [actualBallCylinderSolution,if_pos hw]
      exact bgExitValue_eq_caloric hD hab hTime hw f
    exact h.congr he.symm
  obtain ⟨s,hs,hClose⟩:=Metric.continuousAt_iff.mp hcontZ η hη
  let ε:=min (min (δ/2) (d/4)) (s/2)
  have hε:0<ε:=lt_min (lt_min (half_pos hδ) (by positivity)) (half_pos hs)
  have hεδ:ε<δ:=by
    have he:ε≤δ/2:=(min_le_left _ _).trans (min_le_left _ _)
    linarith
  let g:=bgMollifiedExit D f ε
  have hg:ContDiff ℝ 2 g:=(bgMollifiedExit_contDiff hD f hε).of_le (by norm_num)
  let H (w:OrdinaryST (n+1)):ℝ:=g (bgHeatContract z₀ κ w)-η
  have hH:ContDiff ℝ 2 H:=(hg.comp (bgHeatContract_contDiff _ _)).sub contDiff_const
  have hP:∀w∈bgCylinder z.1 r a b,physDefect H w=0:=by
    intro w hw
    have hdw:dist (paraMake w) z≤r:=by
      change paraMake w ∈ closedBall z r
      rw [←bgClosedCenteredCylinder_eq_ball z hr]
      exact ⟨w,bgCylinder_subset_closed _ _ _ _ hw,rfl⟩
    have hDist:dist (paraMake (bgHeatContract z₀ κ w)) z≤κ*r:=by
      rw [←hPara,bgHeatContract_centered_dist z₀ w hκ0.le,hPara]
      exact mul_le_mul_of_nonneg_left hdw hκ0.le
    have hBuf:ball (paraMake (bgHeatContract z₀ κ w)) (2*δ)⊆D:=by
      intro y hy
      rw [hDE]
      change dist y z<r
      have hh:=dist_triangle y (paraMake (bgHeatContract z₀ κ w)) z
      change dist y _<2*δ at hy
      have hsum:2*δ+κ*r<r:=by unfold δ;nlinarith [mul_pos (sub_pos.mpr hκ1) hr]
      exact hh.trans_lt ((add_lt_add_of_lt_of_le hy hDist).trans hsum)
    rw [show H=(fun w=>(g∘bgHeatContract z₀ κ) w+(-η)) from by ext y; simp [H,sub_eq_add_neg],
      physDefect_add_const (hg.comp (bgHeatContract_contDiff _ _)),
      bgHeatContract_defect hg]
    rw [bgMollifiedExit_classical hD hDc hab hTime f hδ hε hεδ _ hBuf,mul_zero]
  have hTemp:bgClassicalTemperature (bgCylinder z.1 r a b) H:=
    ⟨bgSmooth_C21 hH,fun w hw=>by rw [bgSmooth_lineDefect_eq hH,hP w hw]⟩
  have hHB:∀w∈bgParabolicCylinderBoundary z.1 r a b,(H w:EReal)≤v (paraMake w):=by
    intro w hw
    have hwK:=bgParabolicCylinderBoundary_subset z.1 r a b hab.le hw
    have hwDist:dist (paraMake w) z≤r:=by
      change paraMake w ∈ closedBall z r
      rw [←bgClosedCenteredCylinder_eq_ball z hr]
      exact ⟨w,hwK,rfl⟩
    have hMove:dist (paraMake (bgHeatContract z₀ κ w)) (paraMake w)<d/2:=
      (bgHeatContract_moved_dist z₀ w hκ0.le hκ1.le hr.le (by simpa only [hPara] using hwDist)).trans_lt hκd
    have hR:paraMake w∈actualBallCylinderParabolicBoundary z.1 r a b:=⟨w,hw,rfl⟩
    have hCtr:dist (paraMake (bgHeatContract z₀ κ w)) z≤κ*r:=by
      rw [←hPara,bgHeatContract_centered_dist z₀ w hκ0.le,hPara]
      exact mul_le_mul_of_nonneg_left hwDist hκ0.le
    have hE:=bgMollifiedExit_localApprox hD f hε (bgHeatContract z₀ κ w) (f (paraMake w)) hη.le
      (fun y hy=>by
        have hIn:paraMake y∈D:=by
          rw [hDE]
          change dist (paraMake y) z<r
          exact (dist_triangle _ _ _).trans_lt (by unfold δ at hεδ;linarith)
        have hNear:dist (paraMake y) (paraMake w)<d:=
          (dist_triangle _ _ _).trans_lt (by
            have hεd:ε≤d/4:=(min_le_left _ _).trans (min_le_right _ _)
            linarith)
        have hU:=hUniform (paraMake w) hR (paraMake y) hNear
        rw [actualBallCylinderSolution,if_pos hIn,←bgExitValue_eq_caloric hD hab hTime hIn,
          Real.dist_eq] at hU
        simpa [bgOrdinaryExitValue,Real.norm_eq_abs] using hU.le)
    rw [Real.norm_eq_abs,abs_le] at hE
    apply le_trans (EReal.coe_le_coe_iff.mpr (show H w≤f (paraMake w) by unfold H;linarith))
    exact hB _ hR
  have hzC:z₀∈bgCylinder z.1 r a b:=by
    refine ⟨mem_ball_self hr,?_⟩
    change a<timeValue z.2 ∧ timeValue z.2<b
    unfold a b
    constructor <;> nlinarith [sq_pos_of_pos hr]
  have hComp:=hv.2 z.1 r a b hr hab hSub H hH.continuous.continuousOn hTemp hHB z₀ hzC
  rw [hPara] at hComp
  have hApprox:=bgMollifiedExit_localApprox hD f hε z₀ (bgExitValue D f z) hη.le
    (fun y hy=>by
      have hNear:dist (paraMake y) z<s:=by rw [hPara] at hy;exact hy.trans_le ((min_le_right _ _).trans (by linarith))
      simpa [bgOrdinaryExitValue,Real.dist_eq] using (hClose hNear).le)
  rw [Real.norm_eq_abs,abs_le] at hApprox
  have hHlower:q<H z₀:=by
    unfold H
    rw [bgHeatContract_fixed]
    unfold η at *
    linarith
  exact (EReal.coe_lt_coe_iff.mpr hHlower).trans_le hComp

end Caloric.Actual
