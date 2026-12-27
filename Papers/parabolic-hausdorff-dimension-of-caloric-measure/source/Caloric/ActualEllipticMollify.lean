import Caloric.ActualEllipticMeanTransfer
import Caloric.ActualEllipticCircleLaw
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution

/-! True positive spatial convolution of the bounded inner exit
function. Preserves centered-disk submean where the small translated
closed disks stay in the convex carrier. Uniform local approximation
at interior points and near the exterior frontier. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical Convolution
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 2500000

def ellipticBump {n:ℕ}{ε:ℝ}(hε:0<ε):ContDiffBump (0:Spatial n):=
  ⟨ε/2,ε,half_pos hε,by linarith⟩

def ellipticMollifier {n:ℕ}{ε:ℝ}(hε:0<ε):Spatial n→ℝ:=
  (ellipticBump hε).normed volume

theorem ellipticMollifier_integrable {n:ℕ}{ε:ℝ}(hε:0<ε):
    Integrable (ellipticMollifier (n:=n) hε) volume:=
  (ellipticBump hε).integrable_normed

theorem ellipticMollifier_integral {n:ℕ}{ε:ℝ}(hε:0<ε):
    (∫y:Spatial n,ellipticMollifier hε y)=1:=
  (ellipticBump hε).integral_normed

theorem ellipticMollifier_nonneg {n:ℕ}{ε:ℝ}(hε:0<ε)(y:Spatial n):
    0≤ellipticMollifier hε y:=(ellipticBump hε).nonneg_normed y

theorem ellipticMollifier_zero_outside {n:ℕ}{ε:ℝ}(hε:0<ε){y:Spatial n}
    (hy:ε≤‖y‖):ellipticMollifier hε y=0:=by
  by_contra h
  have H:y∈Function.support (ellipticMollifier hε):=h
  rw [ellipticMollifier,(ellipticBump hε).support_normed_eq] at H
  exact hy.not_gt (by simpa [ellipticBump,mem_ball,dist_zero_right] using H)

def ellipticSmooth {n:ℕ}{ε:ℝ}(hε:0<ε)(g:Spatial n→ℝ)(x:Spatial n):ℝ:=
  ∫y,g (x-y)*ellipticMollifier hε y

theorem ellipticSmooth_weighted_integrable {n:ℕ}{ε:ℝ}(hε:0<ε)
    {g:Spatial n→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M)(x:Spatial n):
    Integrable (fun y=>g (x-y)*ellipticMollifier hε y) volume:=by
  have hφ:Measurable (ellipticMollifier (n:=n) hε):=
    (ellipticBump hε).continuous_normed.measurable
  apply ((ellipticMollifier_integrable (n:=n) hε).norm.const_mul M).mono'
    ((hg.comp (continuous_const.sub continuous_id).measurable).mul hφ).aestronglyMeasurable
  exact ae_of_all _ fun y=>by
    change ‖g (x-y)*ellipticMollifier hε y‖≤M*‖ellipticMollifier hε y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (x-y)) (norm_nonneg _)

theorem ellipticSmooth_norm_le {n:ℕ}{ε:ℝ}(hε:0<ε)
    {g:Spatial n→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M)(x:Spatial n):
    ‖ellipticSmooth hε g x‖≤M:=by
  unfold ellipticSmooth
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫y:Spatial n,M*ellipticMollifier hε y:=by
      apply integral_mono (ellipticSmooth_weighted_integrable hε hg hM x).norm
        ((ellipticMollifier_integrable hε).const_mul M)
      intro y
      change ‖g (x-y)*ellipticMollifier hε y‖≤M*ellipticMollifier hε y
      rw [norm_mul,Real.norm_of_nonneg (ellipticMollifier_nonneg hε y)]
      exact mul_le_mul_of_nonneg_right (hM (x-y)) (ellipticMollifier_nonneg hε y)
    _=M:=by rw [integral_const_mul,ellipticMollifier_integral,mul_one]

theorem ellipticSmooth_continuous {n:ℕ}{ε:ℝ}(hε:0<ε)
    {g:Spatial n→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M):
    Continuous (ellipticSmooth hε g):=by
  have hLoc:LocallyIntegrable g (volume:Measure (Spatial n)):=by
    rw [locallyIntegrable_iff]
    intro K hK
    letI:IsFiniteMeasure ((volume:Measure (Spatial n)).restrict K):=
      ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
    exact Integrable.of_bound hg.aestronglyMeasurable M (ae_of_all _ hM)
  let L:ℝ→L[ℝ]ℝ→L[ℝ]ℝ:=ContinuousLinearMap.mul ℝ ℝ
  have hC:Continuous (g ⋆[L,volume] ellipticMollifier hε):=
    ((ellipticBump hε).hasCompactSupport_normed (μ:=volume)).continuous_convolution_right L
      hLoc ((ellipticBump hε).continuous_normed)
  convert hC using 1
  funext x
  unfold ellipticSmooth
  change (∫y,g (x-y)*ellipticMollifier hε y)=∫y,g y*ellipticMollifier hε (x-y)
  rw [←integral_sub_left_eq_self (fun y=>g y*ellipticMollifier hε (x-y)) volume x]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by simp

theorem ellipticSmooth_local_error {n:ℕ}{ε:ℝ}(hε:0<ε)
    {g:Spatial n→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M)
    (x:Spatial n)(a E:ℝ)(hE:0≤E)
    (hClose:∀y,‖y‖<ε→‖g (x-y)-a‖≤E):
    ‖ellipticSmooth hε g x-a‖≤E:=by
  have h1:=ellipticSmooth_weighted_integrable hε hg hM x
  have h2:Integrable (fun y:Spatial n=>a*ellipticMollifier hε y) volume:=
    (ellipticMollifier_integrable hε).const_mul _
  have he:(∫y:Spatial n,a*ellipticMollifier hε y)=a:=by
    rw [integral_const_mul,ellipticMollifier_integral,mul_one]
  rw [ellipticSmooth,←he,←integral_sub h1 h2]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _≤∫y:Spatial n,E*ellipticMollifier hε y:=by
      apply integral_mono (h1.sub h2).norm ((ellipticMollifier_integrable hε).const_mul _)
      intro y
      change ‖g (x-y)*ellipticMollifier hε y-a*ellipticMollifier hε y‖≤E*ellipticMollifier hε y
      rw [←sub_mul,norm_mul,Real.norm_of_nonneg (ellipticMollifier_nonneg hε y)]
      by_cases hy:‖y‖<ε
      · exact mul_le_mul_of_nonneg_right (hClose y hy) (ellipticMollifier_nonneg hε y)
      · rw [ellipticMollifier_zero_outside hε (le_of_not_gt hy),mul_zero,mul_zero]
    _=E:=by rw [integral_const_mul,ellipticMollifier_integral,mul_one]

/-- Fubini identity for a centered disk and spatial convolution.
The true disk measure is the affine pushforward of the actual unit
exit; shifting the center therefore commutes exactly with smoothing. -/
theorem ellipticSmooth_disk_commute {ε:ℝ}(hε:0<ε)
    {g:Spatial 2→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M)
    (c:Spatial 2){r:ℝ}(hr:0<r):
    ellipticRealExit (ball c r) (ellipticSmooth hε g) c=
      ∫v,ellipticRealExit (ball (c-v) r) g (c-v)*ellipticMollifier hε v:=by
  let P:=unitBallExit 2
  letI:IsProbabilityMeasure P:=harmonicMeasure_probability_of_bounded (by norm_num)
    isOpen_ball isBounded_ball (show (0:Spatial 2)∈ball 0 1 by simp)
  let F:Spatial 2×Spatial 2→ℝ:=fun w=>
    g (c+r • w.1-w.2)*ellipticMollifier hε w.2
  have hF:Measurable F:= (hg.comp ((continuous_const.add
    (continuous_fst.const_smul r)).sub continuous_snd).measurable).mul
    ((ellipticBump hε).continuous_normed.measurable.comp measurable_snd)
  have hBound:Integrable (fun w:Spatial 2×Spatial 2=>M*‖ellipticMollifier hε w.2‖)
      (P.prod volume):=
    (integrable_const M).mul_prod (ellipticMollifier_integrable hε).norm
  have hI:Integrable F (P.prod volume):=hBound.mono' hF.aestronglyMeasurable
    (ae_of_all _ fun w=>by
      change ‖g (c+r • w.1-w.2)*ellipticMollifier hε w.2‖≤_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hc:Measurable (ellipticSmooth hε g):=(ellipticSmooth_continuous hε hg hM).measurable
  have hm:Measurable (fun y:Spatial 2=>c+r • y):=
    (continuous_const.add (continuous_id.const_smul r)).measurable
  rw [ellipticRealExit,ellipticBallMeasure_affine (by norm_num) c hr,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  change (∫u,∫v,F (u,v)∂volume∂P)=_
  rw [←integral_prod F hI,integral_prod_symm F hI]
  apply integral_congr_ae
  exact ae_of_all _ fun v=>by
    have hmV:Measurable (fun y:Spatial 2=>c-v+r • y):=
      (continuous_const.add (continuous_id.const_smul r)).measurable
    change (∫u,F (u,v)∂P)=ellipticRealExit (ball (c-v) r) g (c-v)*ellipticMollifier hε v
    rw [show (fun u=>F (u,v))=(fun u=>g ((c-v)+r • u)*ellipticMollifier hε v) from by
      funext u;unfold F;congr 2;abel,
      integral_mul_const,ellipticRealExit,ellipticBallMeasure_affine (by norm_num) (c-v) hr,
      integral_map hmV.aemeasurable hg.aestronglyMeasurable]

theorem ellipticSmooth_disk_submean {ε:ℝ}(hε:0<ε)
    {g:Spatial 2→ℝ}(hg:Measurable g){M:ℝ}(hM:∀y,‖g y‖≤M)
    (c:Spatial 2){r:ℝ}(hr:0<r)
    (hSub:∀v,‖v‖<ε→g (c-v)≤ellipticRealExit (ball (c-v) r) g (c-v)):
    ellipticSmooth hε g c≤ellipticRealExit (ball c r) (ellipticSmooth hε g) c:=by
  rw [ellipticSmooth_disk_commute hε hg hM c hr,ellipticSmooth]
  letI:IsProbabilityMeasure (unitBallExit 2):=
    harmonicMeasure_probability_of_bounded (by norm_num) isOpen_ball isBounded_ball
      (show (0:Spatial 2)∈ball 0 1 by simp)
  have hMe:Measurable (fun v=>ellipticRealExit (ball (c-v) r) g (c-v)):=by
    have he:(fun v=>ellipticRealExit (ball (c-v) r) g (c-v))=
      (fun v=>∫u:Spatial 2,g ((c-v)+r • u)∂unitBallExit 2):=by
      funext v
      have hmV:Measurable (fun y:Spatial 2=>c-v+r • y):=
        (continuous_const.add (continuous_id.const_smul r)).measurable
      rw [ellipticRealExit,ellipticBallMeasure_affine (by norm_num) (c-v) hr,
        integral_map hmV.aemeasurable hg.aestronglyMeasurable]
    rw [he]
    exact (hg.comp (((continuous_const.sub continuous_fst).add
      (continuous_snd.const_smul r)).measurable)).stronglyMeasurable.integral_prod_right'.measurable
  have hI:Integrable (fun v=>ellipticRealExit (ball (c-v) r) g (c-v)*ellipticMollifier hε v) volume:=by
    apply ((ellipticMollifier_integrable hε).norm.const_mul M).mono'
      (hMe.mul ((ellipticBump hε).continuous_normed.measurable)).aestronglyMeasurable
    exact ae_of_all _ fun v=>by
      change ‖ellipticRealExit (ball (c-v) r) g (c-v)*ellipticMollifier hε v‖≤M*‖ellipticMollifier hε v‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ellipticRealExit_norm_le (by norm_num) isOpen_ball isBounded_ball _ hM) (norm_nonneg _)
  apply integral_mono (ellipticSmooth_weighted_integrable hε hg hM c) hI
  intro v
  change g (c-v)*ellipticMollifier hε v≤ellipticRealExit (ball (c-v) r) g (c-v)*ellipticMollifier hε v
  by_cases hv:‖v‖<ε
  · exact mul_le_mul_of_nonneg_right (hSub v hv) (ellipticMollifier_nonneg hε v)
  · rw [ellipticMollifier_zero_outside hε (le_of_not_gt hv),mul_zero,mul_zero]

#print axioms ellipticSmooth_continuous
#print axioms ellipticSmooth_local_error
#print axioms ellipticSmooth_disk_commute
#print axioms ellipticSmooth_disk_submean
end Caloric.Actual
