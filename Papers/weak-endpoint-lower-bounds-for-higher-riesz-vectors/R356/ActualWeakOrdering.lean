import R356.ActualPVLimit
import R356.ActualWeakLower
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma realTest_complex_integrable {d:ℕ} (f:WeakTest d):
    Integrable (fun y=>(f.f y:ℂ)):=by
  exact Complex.ofRealCLM.integrable_comp (f.smooth.continuous.integrable_of_hasCompactSupport f.compact)

lemma realTest_complex_smooth {d:ℕ} (f:WeakTest d):
    ContDiff ℝ 1 (fun y=>(f.f y:ℂ)):=by
  exact Complex.ofRealCLM.contDiff.comp (f.smooth.of_le (by simp))

def realTruncIntegrand {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x y:Space d):EuclideanSpace ℝ ι:=
  f y • (Ioi ε).indicator (fun _=> higherKernel k P (x-y)) ‖x-y‖

lemma realTruncIntegrand_coordinate {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x y:Space d) (i:ι):
    realTruncIntegrand k P f ε x y i =
      (truncKernelScalar k (P i) ε (x-y)*(f y:ℂ)).re:=by
  unfold realTruncIntegrand truncKernelScalar
  by_cases h:ε<‖x-y‖
  · rw [indicator_of_mem (Set.mem_Ioi.mpr h),indicator_of_mem (show x-y∈{z:Space d|ε<‖z‖} from h)]
    change f y * higherKernel k P (x-y) i = (kernelScalar k (P i) (x-y)*(f y:ℂ)).re
    rw [kernelScalar,←Complex.ofReal_mul,Complex.ofReal_re,higherKernel_apply]
    ring
  · rw [indicator_of_notMem (fun he=> h (Set.mem_Ioi.mp he)),indicator_of_notMem (show x-y∉{z:Space d|ε<‖z‖} from h)]
    simp

lemma realTruncIntegrand_integrable {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i))
    (f:WeakTest d) {ε:ℝ} (hε:0<ε) (x:Space d):
    Integrable (realTruncIntegrand k P f.f ε x):=by
  classical
  have hI (i:ι):Integrable (fun y=>(realTruncIntegrand k P f.f ε x y) i):=by
    have hC:=physicalScalarTrunc_integrable hd hk (hP i).1 (realTest_complex_smooth f).continuous (realTest_complex_integrable f) hε x
    have hRe:Integrable (fun z=>(truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ)).re):=
      Complex.reCLM.integrable_comp hC
    have hSub:=hRe.comp_sub_left x
    convert hSub using 1
    funext y
    rw [realTruncIntegrand_coordinate,show x-(x-y)=y by abel]
  have hSum:realTruncIntegrand k P f.f ε x =
      fun y=>∑ i:ι,(realTruncIntegrand k P f.f ε x y i) • EuclideanSpace.single i (1:ℝ):=by
    funext y
    apply PiLp.ext;intro i
    change _=(EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j:ι,realTruncIntegrand k P f.f ε x y j • EuclideanSpace.single j (1:ℝ))
    rw [map_sum]
    simp [EuclideanSpace.single_apply,Pi.single_apply,EuclideanSpace.proj]
  rw [hSum]
  exact integrable_finset_sum _ (fun i _=>(hI i).smul_const _)

lemma higherTrunc_coordinate {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i))
    (f:WeakTest d) {ε:ℝ} (hε:0<ε) (x:Space d) (i:ι):
    higherTrunc k P f.f ε x i= (physicalScalarTrunc k (P i) (fun y=>(f.f y:ℂ)) ε x).re:=by
  have hInt:=realTruncIntegrand_integrable hd hk hP f hε x
  change (EuclideanSpace.proj i) (∫ y,realTruncIntegrand k P f.f ε x y) =_
  rw [←(EuclideanSpace.proj (𝕜:=ℝ) i).integral_comp_comm hInt]
  change (∫ y,realTruncIntegrand k P f.f ε x y i)=_
  simp_rw [realTruncIntegrand_coordinate]
  unfold physicalScalarTrunc
  have hC:=physicalScalarTrunc_integrable hd hk (hP i).1 (realTest_complex_smooth f).continuous (realTest_complex_integrable f) hε x
  change _=Complex.reCLM (∫ z,truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ))
  rw [←Complex.reCLM.integral_comp_comm hC]
  let G:=fun z:Space d=>(truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ)).re
  change (∫ y,(truncKernelScalar k (P i) ε (x-y)*(f.f y:ℂ)).re)=∫ z,G z
  rw [←integral_sub_left_eq_self G volume x]
  simp [G]

def trueVectorPV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (WithLp.equiv 2 (ι→ℝ)).symm (fun i=>(physicalScalarPV k (P i) (fun y=>(f y:ℂ)) x).re)

theorem higherPV_tendsto {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    Tendsto (fun ε:ℝ=> higherTrunc k P f.f ε x) (𝓝[>] 0) (𝓝 (trueVectorPV k P f.f x)):=by
  let H:=fun ε:ℝ=> fun i:ι=> higherTrunc k P f.f ε x i
  let Y:=fun i:ι=>(physicalScalarPV k (P i) (fun y=>(f.f y:ℂ)) x).re
  have hCoord (i:ι):Tendsto (fun ε:ℝ=> H ε i) (𝓝[>] 0) (𝓝 (Y i)):=by
    have hPVi:=physicalScalarPV_tendsto hd hk (hP i) (realTest_complex_smooth f) (realTest_complex_integrable f) x
    have hL:=Complex.reCLM.continuous.continuousAt.tendsto.comp hPVi
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (higherTrunc_coordinate hd hk hP f hε x i).symm
  have hPi:Tendsto H (𝓝[>] 0) (𝓝 Y):=tendsto_pi_nhds.mpr hCoord
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)).symm.continuous.continuousAt.tendsto.comp hPi

lemma higherPV_eq_true {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    higherPV k P f.f x=trueVectorPV k P f.f x:=(higherPV_tendsto hd hk hP f x).limUnder_eq

theorem higherV_le_M {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    higherV k P f.f x ≤ higherM k P f.f x:=by
  rw [higherV,higherPV_eq_true hd hk hP f x]
  have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((higherPV_tendsto hd hk hP f x).norm)
  exact le_of_tendsto h (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact higherM_ge_trunc k P f.f hε x)

theorem weakNorm_mono_test {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞}
    (h:∀ (f:WeakTest d) x,S f.f x ≤ T f.f x):weakNorm S ≤ weakNorm T:=by
  unfold weakNorm
  apply iSup_mono;intro f
  apply iSup_mono;intro ell
  exact mul_le_mul_left' (measure_mono fun x hx=> hx.trans_le (h f x)) _

theorem actual_weak_ordering {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)):
    weakNorm (higherV k P) ≤ weakNorm (higherM k P) ∧
      weakNorm (higherM k P) ≤ weakNorm (higherSep k P):=
  ⟨weakNorm_mono_test (higherV_le_M hd hk hP),weakNorm_mono (higherM_le_sep k P)⟩

end
end R356.Actual
