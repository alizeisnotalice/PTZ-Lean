import Caloric.ActualBGSmallStep
import Caloric.ActualMollifiedHeatEquation
import Caloric.ActualMollifier

/-! Smooth approximants of the actual bounded exit test. This uses
true translations in ordinary space-time and the normalized actual
parabolic mollifier. The mean error is transferred by Fubini from
the genuine early-exit estimate; no temperature premise is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Convolution Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Metric Real
set_option maxHeartbeats 1800000

def bgOrdinaryExitValue {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ᵇℝ)(z:OrdinaryST n):ℝ:=
  bgExitValue Ω f (paraMake z)

def bgMollifiedExit {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ᵇℝ)(ε:ℝ)
    (z:OrdinaryST n):ℝ:=
  scalarPhysicalConvolution (bgOrdinaryExitValue Ω f) (actualMollifier n ε) z

theorem bgOrdinaryExitValue_locallyIntegrable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ):LocallyIntegrable (bgOrdinaryExitValue Ω f) volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  letI:IsFiniteMeasure ((volume:Measure (OrdinaryST n)).restrict K):=
    ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  apply Integrable.of_bound ((bgExitValue_measurable hΩ f).comp continuous_paraMake.measurable).aestronglyMeasurable ‖f‖
  exact ae_of_all _ fun z=>bgExitValue_norm_le f (paraMake z)

theorem bgMollifiedExit_contDiff {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ){ε:ℝ}(hε:0<ε):
    ContDiff ℝ (↑(⊤:ℕ∞)) (bgMollifiedExit Ω f ε):=
  (actualMollifier_compact hε).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (bgOrdinaryExitValue_locallyIntegrable hΩ f) (actualMollifier_contDiff n ε)

theorem bgMollifiedExit_average {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ᵇℝ)(ε:ℝ)
    (z:OrdinaryST n):
    bgMollifiedExit Ω f ε z=∫y,bgOrdinaryExitValue Ω f (z-y)*actualMollifier n ε y:=by
  let F (y:OrdinaryST n):ℝ:=bgOrdinaryExitValue Ω f y*actualMollifier n ε (z-y)
  change (∫y,F y)=_
  rw [←integral_sub_left_eq_self F volume z]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by simp [F]

theorem bgMollifier_integrable {n:ℕ}{ε:ℝ}(hε:0<ε):
    Integrable (actualMollifier n ε) volume:=
  (actualMollifier_contDiff _ _).continuous.integrable_of_hasCompactSupport
    (actualMollifier_compact hε)

theorem bgMollifier_weighted_integrable {n:ℕ}{ε:ℝ}(hε:0<ε)
    {g:OrdinaryST n→ℝ}(hg:Measurable g){M:ℝ}(hM:0≤M)(hBound:∀y,‖g y‖≤M):
    Integrable (fun y=>g y*actualMollifier n ε y) volume:=by
  apply ((bgMollifier_integrable (n:=n) hε).norm.const_mul M).mono'
    (hg.mul ((actualMollifier_contDiff _ _).continuous.measurable)).aestronglyMeasurable
  exact ae_of_all _ fun y=>by
    change ‖g y*actualMollifier n ε y‖≤M*‖actualMollifier n ε y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound y) (norm_nonneg _)

private theorem bgExitShift_measurable {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ)(z:OrdinaryST n):
    Measurable (fun y:OrdinaryST n=>bgOrdinaryExitValue Ω f (z-y)):=by
  have hShift:Continuous (fun y:OrdinaryST n=>z-y):=continuous_const.sub continuous_id
  exact (bgExitValue_measurable hΩ f).comp (continuous_paraMake.comp hShift).measurable

theorem bgMollifiedExit_norm_le {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ){ε:ℝ}(hε:0<ε)(z:OrdinaryST n):
    ‖bgMollifiedExit Ω f ε z‖≤‖f‖:=by
  rw [bgMollifiedExit_average]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hM:=bgMollifier_weighted_integrable hε
    (bgExitShift_measurable hΩ f z) (norm_nonneg f)
    (fun y=>bgExitValue_norm_le f (paraMake (z-y)))
  calc
    _≤∫y,‖f‖*actualMollifier n ε y:=
      integral_mono hM.norm ((bgMollifier_integrable hε).const_mul ‖f‖)
        (fun y=>by
          change ‖bgOrdinaryExitValue Ω f (z-y)*actualMollifier n ε y‖≤‖f‖*actualMollifier n ε y
          rw [norm_mul,Real.norm_of_nonneg (actualMollifier_nonneg hε y)]
          exact mul_le_mul_of_nonneg_right (bgExitValue_norm_le f (paraMake (z-y))) (actualMollifier_nonneg hε y))
    _=‖f‖:=by rw [integral_const_mul,actualMollifier_integral hε,mul_one]

theorem bgMollifiedExit_localApprox {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ){ε:ℝ}(hε:0<ε)(z:OrdinaryST n)
    (v:ℝ){η:ℝ}(hη:0≤η)
    (hNear:∀y:OrdinaryST n,dist (paraMake y) (paraMake z)<ε→
      ‖bgOrdinaryExitValue Ω f y-v‖≤η):
    ‖bgMollifiedExit Ω f ε z-v‖≤η:=by
  rw [bgMollifiedExit_average,←mul_one v,←actualMollifier_integral (n:=n) hε,
    ←integral_const_mul]
  have hI:=bgMollifier_weighted_integrable hε
    (bgExitShift_measurable hΩ f z) (norm_nonneg f)
    (fun y=>bgExitValue_norm_le f (paraMake (z-y)))
  rw [←integral_sub hI ((bgMollifier_integrable hε).const_mul v)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫y,η*actualMollifier n ε y:=
      integral_mono (hI.sub ((bgMollifier_integrable hε).const_mul v)).norm
        ((bgMollifier_integrable hε).const_mul η) (fun y=>by
          change ‖bgOrdinaryExitValue Ω f (z-y)*actualMollifier n ε y-v*actualMollifier n ε y‖≤η*actualMollifier n ε y
          rw [←sub_mul,norm_mul,Real.norm_of_nonneg (actualMollifier_nonneg hε y)]
          by_cases hy:actualMollifier n ε y=0
          · simp [hy]
          · have hR:=actualMollifier_support_radius hε hy
            have hd:dist (paraMake (z-y)) (paraMake z)<ε:=by
              rw [parabolic_dist]
              change max ‖z.1-y.1-z.1‖ (√|z.2-y.2-z.2|)<ε
              rw [show z.1-y.1-z.1= -y.1 by abel,show z.2-y.2-z.2= -y.2 by ring,norm_neg,abs_neg]
              exact max_lt hR.1 ((sqrt_abs_lt_iff hε).2 hR.2)
            exact mul_le_mul_of_nonneg_right (hNear _ hd) (actualMollifier_nonneg hε y))
    _=η:=by rw [integral_const_mul,actualMollifier_integral hε,mul_one]

/-- True clock/space translation commutation at an arbitrary shift. -/
theorem bgStep_translation {n:ℕ}(z y:OrdinaryST n)(p:SpatialPath n)(h:ℝ≥0):
    paraValue (trajectory .backward (paraMake z) p h)-y=
      paraValue (trajectory .backward (paraMake (z-y)) p h):=by
  apply Prod.ext
  · change z.1+√(2:ℝ) • p h-y.1=z.1-y.1+√(2:ℝ) • p h
    abel
  · change z.2-(h:ℝ)-y.2=z.2-y.2-(h:ℝ)
    ring

theorem bgMollifiedExit_step_commute {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (f:SpaceTime n→ᵇℝ){ε:ℝ}(hε:0<ε)(z:OrdinaryST n)(h:ℝ≥0):
    (∫p:SpatialPath n,bgMollifiedExit Ω f ε
      (paraValue (trajectory .backward (paraMake z) p h))∂wienerMeasure n)=
      ∫y,bgFreeStep (bgExitValue Ω f) (paraMake (z-y)) h*actualMollifier n ε y:=by
  let P:=wienerMeasure n
  let F (w:SpatialPath n×OrdinaryST n):ℝ:=bgOrdinaryExitValue Ω f
    (paraValue (trajectory .backward (paraMake z) w.1 h)-w.2)*actualMollifier n ε w.2
  have hF:Measurable F:=((bgExitValue_measurable hΩ f).comp
    (continuous_paraMake.measurable.comp ((continuous_paraValue.measurable.comp
      (((continuous_trajectory_joint .backward (paraMake z)).measurable.comp
        (measurable_fst.prodMk measurable_const)))).sub measurable_snd))).mul
    (((actualMollifier_contDiff _ _).continuous.measurable).comp measurable_snd)
  have hFbound (p:SpatialPath n)(y:OrdinaryST n): ‖F (p,y)‖≤‖f‖*actualMollifier n ε y:=by
    change ‖bgOrdinaryExitValue Ω f (paraValue (trajectory .backward (paraMake z) p h)-y)*actualMollifier n ε y‖≤_
    rw [norm_mul,Real.norm_of_nonneg (actualMollifier_nonneg hε y)]
    exact mul_le_mul_of_nonneg_right (bgExitValue_norm_le f
      (paraMake (paraValue (trajectory .backward (paraMake z) p h)-y)))
      (actualMollifier_nonneg hε y)
  have hI:Integrable F (P.prod volume):=by
    apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y=>Integrable.of_bound
      (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (‖f‖*actualMollifier n ε y) (ae_of_all _ fun p=>hFbound p y),?_⟩
    apply ((bgMollifier_integrable hε).const_mul ‖f‖).mono'
    · exact (hF.stronglyMeasurable.norm.integral_prod_left' (μ:=P)).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by
        have hb:=norm_integral_le_of_norm_le_const (μ:=P)
          (f:=fun p:SpatialPath n=>‖F (p,y)‖)
          (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact hFbound p y)
        have hP:P.real univ=1:=by simp [P,Measure.real,measure_univ]
        simpa only [hP,mul_one] using hb
  simp_rw [bgMollifiedExit_average]
  change (∫p,∫y,F (p,y)∂volume∂P)=_
  rw [integral_integral_swap hI]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    simp only [F,bgStep_translation,bgOrdinaryExitValue]
    rw [integral_mul_const] <;> rfl

/-- Uniform O(h³) small-step error remains after genuine averaging.
The radius condition is local, not a global regularity assumption. -/
theorem bgMollifiedExit_step_error {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)(f:SpaceTime (n+1)→ᵇℝ)
    {δ ε:ℝ}(hδ:0<δ)(hε:0<ε)(hεδ:ε<δ)(z:OrdinaryST (n+1))
    (hB:ball (paraMake z) (2*δ)⊆Ω){h:ℝ≥0}(hh:0<h)(hsmall:(h:ℝ)<δ^2):
    ‖(∫p:SpatialPath (n+1),bgMollifiedExit Ω f ε
      (paraValue (trajectory .backward (paraMake z) p h))∂wienerMeasure (n+1))-
      bgMollifiedExit Ω f ε z‖≤
    (2*‖f‖*(12*(n+1:ℝ)*(4*((n+1:ℝ)/δ)^2)^3))*(h:ℝ)^3:=by
  rw [bgMollifiedExit_step_commute hΩ f hε z h,bgMollifiedExit_average]
  let K:ℝ:=(2*‖f‖*(12*(n+1:ℝ)*(4*((n+1:ℝ)/δ)^2)^3))*(h:ℝ)^3
  let A (y:OrdinaryST (n+1)):ℝ:=bgFreeStep (bgExitValue Ω f) (paraMake (z-y)) h
  let U (y:OrdinaryST (n+1)):ℝ:=bgOrdinaryExitValue Ω f (z-y)
  let φ:=actualMollifier (n+1) ε
  have hU:Measurable U:=bgExitShift_measurable hΩ f z
  have hA:Measurable A:=by
    let G (w:OrdinaryST (n+1)×SpatialPath (n+1)):ℝ:=
      bgExitValue Ω f (trajectory .backward (paraMake (z-w.1)) w.2 h)
    have hG:Measurable G:=(bgExitValue_measurable hΩ f).comp
      ((actual_trajectory_all_continuous .backward).measurable.comp
        (((continuous_paraMake.measurable.comp (measurable_const.sub measurable_fst)).prodMk
          measurable_snd).prodMk measurable_const))
    exact (hG.stronglyMeasurable.integral_prod_right' (ν:=wienerMeasure (n+1))).measurable
  have hBA (y:OrdinaryST (n+1)):‖A y‖≤‖f‖:=by
    change ‖∫p:SpatialPath (n+1),bgExitValue Ω f (trajectory .backward (paraMake (z-y)) p h)∂wienerMeasure (n+1)‖≤‖f‖
    simpa [Measure.real,measure_univ] using
      (norm_integral_le_of_norm_le_const (μ:=wienerMeasure (n+1))
        (f:=fun p:SpatialPath (n+1)=>bgExitValue Ω f (trajectory .backward (paraMake (z-y)) p h))
        (ae_of_all _ fun p=>bgExitValue_norm_le f (trajectory .backward (paraMake (z-y)) p h)))
  have hI:=bgMollifier_weighted_integrable hε hA (norm_nonneg f) hBA
  have hJ:=bgMollifier_weighted_integrable hε hU (norm_nonneg f) (fun y=>bgExitValue_norm_le f (paraMake (z-y)))
  change ‖(∫y,A y*φ y)-(∫y,U y*φ y)‖≤K
  rw [←integral_sub hI hJ]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫y,K*φ y:=integral_mono (hI.sub hJ).norm ((bgMollifier_integrable hε).const_mul K)
      (fun y=>by
        change ‖A y*φ y-U y*φ y‖≤K*φ y
        rw [←sub_mul,norm_mul,Real.norm_of_nonneg (actualMollifier_nonneg hε y)]
        by_cases hy:φ y=0
        · have hy' : actualMollifier (n+1) ε y=0:=hy
          simp [hy,hy']
        · apply mul_le_mul_of_nonneg_right _ (actualMollifier_nonneg hε y)
          have hR:=actualMollifier_support_radius hε hy
          have hd:dist (paraMake (z-y)) (paraMake z)<ε:=by
            rw [parabolic_dist]
            change max ‖z.1-y.1-z.1‖ (√|z.2-y.2-z.2|)<ε
            rw [show z.1-y.1-z.1= -y.1 by abel,show z.2-y.2-z.2= -y.2 by ring,norm_neg,abs_neg]
            exact max_lt hR.1 ((sqrt_abs_lt_iff hε).2 hR.2)
          have hB':ball (paraMake (z-y)) δ⊆Ω:=by
            intro w hw
            apply hB
            rw [mem_ball] at hw ⊢
            exact (dist_triangle w (paraMake (z-y)) (paraMake z)).trans_lt (by linarith)
          have hz:paraMake (z-y)∈Ω:=hB' (mem_ball_self hδ)
          have he:=bgExitValue_step_error hΩ hC hab hTime hz f h
          exact he.trans (by
            unfold K
            have hhE:=bgInteriorEscape_power hΩ hδ hB' hh hsmall
            nlinarith [mul_le_mul_of_nonneg_left hhE (show 0≤2*‖f‖ by positivity)]))
    _=K:=by rw [integral_const_mul,actualMollifier_integral hε,mul_one]

end Caloric.Actual
