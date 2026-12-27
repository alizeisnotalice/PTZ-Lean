import R136.ActualBV
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 850000

def zeroDistributionOn {d:ℕ} (D:Set (BVSpace d)) (u:BVSpace d→ℝ):Prop:=
  ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    ∀ v:BVSpace d,∫ x,u x*(fderiv ℝ φ x v) ∂volume=0

def shrinkingBump (d n:ℕ):ContDiffBump (0:BVSpace d):=
  ⟨(1:ℝ)/(2*((n:ℝ)+1)),1/((n:ℝ)+1),by positivity, by
    apply div_lt_div_of_pos_left zero_lt_one (by positivity)
    have hn:0≤(n:ℝ):=by positivity
    linarith only [hn]⟩

lemma shrinkingBump_radius_tends (d:ℕ):
    Tendsto (fun n=>(shrinkingBump d n).rOut) atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

lemma shrinkingBump_ratio (d n:ℕ):(shrinkingBump d n).rOut≤2*(shrinkingBump d n).rIn := by
  dsimp[shrinkingBump]
  exact le_of_eq (by field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring)

def mollification {d:ℕ} (f:BVSpace d→ℝ) (n:ℕ):BVSpace d→ℝ:=
  f ⋆[lsmul ℝ ℝ,volume] (shrinkingBump d n).normed volume

lemma mollification_ae_tends {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume):
    ∀ᵐ x ∂volume,Tendsto (fun n=>mollification f n x) atTop (𝓝 (f x)) := by
  have h:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ:=shrinkingBump d) (K:=2) (shrinkingBump_radius_tends d)
    (Eventually.of_forall (shrinkingBump_ratio d)) hf
  filter_upwards [h] with x hx
  unfold mollification
  convert hx using 1
  funext n
  rw [← convolution_flip]
  congr 1
  ext a b
  simp [lsmul_apply,mul_comm]

lemma shifted_bump_support {d:ℕ} (φ:ContDiffBump (0:BVSpace d)) (x:BVSpace d):
    tsupport (fun y=>φ.normed volume (x-y))⊆closedBall x φ.rOut := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  change y∈Function.support (fun y=>φ.normed volume (x-y)) at hy
  have h:x-y∈Function.support (φ.normed volume):=hy
  rw [φ.support_normed_eq] at h
  change dist (x-y) 0<φ.rOut at h
  rw [dist_zero_right,←dist_eq_norm,dist_comm] at h
  exact h.le

lemma mollification_fderiv_eq_zero {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    {D:Set (BVSpace d)} (hzero:zeroDistributionOn D f) (n:ℕ) (x:BVSpace d)
    (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    HasFDerivAt (mollification f n) (0:BVSpace d→L[ℝ]ℝ) x := by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg1 x
  have hz:((f ⋆[(lsmul ℝ ℝ).precompR (BVSpace d),volume] fderiv ℝ g) x)=0 := by
    ext v
    rw [convolution_precompR_apply (lsmul ℝ ℝ) hf (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
    let ψ:BVSpace d→ℝ:=fun y=>g (x-y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hg.comp (by fun_prop)
    have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
      isClosed_closure (shifted_bump_support φ x)
    have hd(y:BVSpace d):fderiv ℝ ψ y v= -(fderiv ℝ g (x-y) v) := by
      have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
      change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
      rw [H.fderiv]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.id_apply,ContinuousLinearMap.neg_apply,zero_sub,map_neg]

    have HI:=hzero ψ hψ hψs ((shifted_bump_support φ x).trans hsub) v
    simp_rw [hd,mul_neg,integral_neg] at HI
    rw [neg_eq_zero] at HI
    simpa [convolution_def,lsmul_apply,smul_eq_mul] using HI
  rw [hz] at H
  exact H

lemma mollification_constant_innerBall {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (x:BVSpace d) {R:ℝ} (hzero:zeroDistributionOn (ball x R) f) (n:ℕ)
    {y z:BVSpace d} (hy:y∈ball x (R-(shrinkingBump d n).rOut))
    (hz:z∈ball x (R-(shrinkingBump d n).rOut)):
    mollification f n y=mollification f n z := by
  let S:=ball x (R-(shrinkingBump d n).rOut)
  have hD(w:BVSpace d) (hw:w∈S):HasFDerivAt (mollification f n) (0:BVSpace d→L[ℝ]ℝ) w:=by
    apply mollification_fderiv_eq_zero hf hzero
    intro t ht
    change dist t x<R
    have H:=dist_triangle t w x
    change dist t w≤(shrinkingBump d n).rOut at ht
    change dist w x<R-(shrinkingBump d n).rOut at hw
    linarith only [H,ht,hw]
  have hconv:Convex ℝ S:=convex_ball x _
  have H:=hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw=>(hD w hw).differentiableAt)
    (fun w hw=>by rw [(hD w hw).fderiv,norm_zero])
    hy hz
  rw [zero_mul] at H
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))).symm

/-- Actual local constancy criterion for the distributional derivative.
The proof uses compactly supported normalized smooth mollifiers, continuity
and derivative zero on inner balls, and the a.e. approximate identity limit. -/
theorem zeroDistribution_const_ball {d:ℕ} {f:BVSpace d→ℝ} (hf:LocallyIntegrable f volume)
    (x:BVSpace d) {R:ℝ} (hR:0<R) (hzero:zeroDistributionOn (ball x R) f):
    ∃ c:ℝ,f=ᵐ[volume.restrict (ball x R)] fun _=>c := by
  have ha:=mollification_ae_tends hf
  have hA:∀ᵐ y ∂volume.restrict (ball x R),
      Tendsto (fun n=>mollification f n y) atTop (𝓝 (f y)) :=
    ae_restrict_of_ae ha
  have hB:∀ᵐ y ∂volume.restrict (ball x R),y∈ball x R :=
    ae_restrict_mem measurableSet_ball
  have hN:NeBot (ae (volume.restrict (ball x R))):=by
    rw [ae_neBot]
    intro h
    have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
    exact (measure_ball_pos volume x hR).ne' H
  obtain ⟨y,hy,hyA⟩:=(hB.and hA).exists
  refine ⟨f y,?_⟩
  filter_upwards [hA,hB] with z hzA hz
  have hsmall:∀ᶠ n:ℕ in atTop,(shrinkingBump d n).rOut < min (R-dist y x) (R-dist z x):=
    (shrinkingBump_radius_tends d).eventually (Iio_mem_nhds (lt_min (by linarith [show dist y x<R from hy]) (by linarith [show dist z x<R from hz])))
  have heq:(fun n=>mollification f n z)=ᶠ[atTop]fun n=>mollification f n y:=by
    filter_upwards [hsmall] with n hn
    have h1:=hn.trans_le (min_le_left _ _)
    have h2:=hn.trans_le (min_le_right _ _)
    exact mollification_constant_innerBall hf x hzero n (by change dist z x<R-(shrinkingBump d n).rOut;linarith)
      (by change dist y x<R-(shrinkingBump d n).rOut;linarith)
  exact tendsto_nhds_unique hzA (hyA.congr' heq.symm)

end
end R136
