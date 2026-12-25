import R356.ActualWeakKernel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal Pointwise Convolution
noncomputable section
set_option maxHeartbeats 2800000

/-- The actual common-radius truncated convolution, in the input-variable
form of the usual integral of K(z)f(x-z) over ‖z‖>ε. -/
def higherTrunc {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y,f y • (Set.Ioi ε).indicator (fun _=>higherKernel k P (x-y)) ‖x-y‖

def higherPV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  limUnder (𝓝[>] (0:ℝ)) (fun ε=>higherTrunc k P f ε x)

def higherV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  ENNReal.ofReal ‖higherPV k P f x‖

def higherM {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  ⨆ ε:{r:ℝ // 0<r},ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖

def higherSep {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  (∑ i:ι,(⨆ ε:{r:ℝ // 0<r},ENNReal.ofReal |(higherTrunc k P f ε.1 x) i|)^2)^(1/2:ℝ)

lemma higherM_ge_trunc {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) {ε:ℝ} (hε:0<ε) (x:Space d):
    ENNReal.ofReal ‖higherTrunc k P f ε x‖≤higherM k P f x:=
  le_iSup (fun ε:{r:ℝ // 0<r}=>ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖) ⟨ε,hε⟩

theorem higherM_le_sep {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (x:Space d):higherM k P f x≤higherSep k P f x:=by
  unfold higherM higherSep
  apply iSup_le
  intro ε
  have hE:ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖=
      (∑ i:ι,(ENNReal.ofReal |higherTrunc k P f ε.1 x i|)^2)^(1/2:ℝ):=by
    rw [EuclideanSpace.norm_eq,Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    apply sum_congr rfl;intro i _
    rw [Real.norm_eq_abs,ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hE]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply sum_le_sum
  intro i _
  exact pow_le_pow_left' (le_iSup (fun ε:{r:ℝ //0<r}=>ENNReal.ofReal |higherTrunc k P f ε.1 x i|) ε) _

/-- The actual smooth normalized L¹ tests, not an arbitrary formal list. -/
structure WeakTest (d:ℕ) where
  f:Space d→ℝ
  smooth:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f
  compact:HasCompactSupport f
  mass:∫ x,|f x|=1

def weakNorm {d:ℕ} (T:(Space d→ℝ)→Space d→ℝ≥0∞):ℝ≥0∞:=
  ⨆ f:WeakTest d,⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T f.f x}

def lowerBump (d n:ℕ):ContDiffBump (0:Space d):=
  ⟨fluxEps n/2,fluxEps n,div_pos (fluxEps_pos n) (by norm_num),by linarith [fluxEps_pos n]⟩

def bumpTest (d n:ℕ):WeakTest d where
  f:=(lowerBump d n).normed volume
  smooth:= (lowerBump d n).contDiff_normed
  compact:= (lowerBump d n).hasCompactSupport_normed
  mass:=by simp_rw [abs_of_nonneg ((lowerBump d n).nonneg_normed (μ:=volume) _)];exact (lowerBump d n).integral_normed

def ordinaryBumpConvolution {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (n:ℕ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y,(bumpTest d n).f y • higherKernel k P (x-y)

lemma ordinaryBumpConvolution_measurable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) (n:ℕ):Measurable (ordinaryBumpConvolution k P n):=by
  have h:StronglyMeasurable (fun p:Space d×Space d=>(bumpTest d n).f p.2 • higherKernel k P (p.1-p.2)):=
    ((((bumpTest d n).smooth.continuous.measurable.comp measurable_snd).smul
      ((higherKernel_measurable k hP).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable)
  exact (h.integral_prod_right').measurable

lemma ordinaryBumpConvolution_tendsto {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) {x:Space d} (hx:x≠0):
    Tendsto (fun n=>ordinaryBumpConvolution k P n x) atTop (𝓝 (higherKernel k P x)):=by
  have h:=ContDiffBump.convolution_tendsto_right (μ:=volume) (φ:=lowerBump d)
    (g:=fun _=>higherKernel k P) (k:=fun _=>x) (x₀:=x) (z₀:=higherKernel k P x)
    (show Tendsto (fun i=>(lowerBump d i).rOut) atTop (𝓝 0) from fluxEps_tendsto) (Eventually.of_forall (fun _=>(higherKernel_measurable k hP).aestronglyMeasurable))
    ((higherKernel_continuousAt k hP hx).tendsto.comp tendsto_snd) tendsto_const_nhds
  exact h

lemma bump_trunc_eq_ordinary {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {n:ℕ} {x:Space d} {ε:ℝ} (he:ε+fluxEps n<‖x‖):
    higherTrunc k P (bumpTest d n).f ε x=ordinaryBumpConvolution k P n x:=by
  unfold higherTrunc ordinaryBumpConvolution
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:y∈ball (0:Space d) (fluxEps n)
  · have hY:‖y‖<fluxEps n:=by simpa [mem_ball,dist_zero_right] using hy
    have hX:‖x‖≤‖x-y‖+‖y‖:=by
      simpa using norm_add_le (x-y) y
    have hxy:ε<‖x-y‖:=by linarith
    change (bumpTest d n).f y • (Set.Ioi ε).indicator (fun _=>higherKernel k P (x-y)) ‖x-y‖=_
    rw [indicator_of_mem (Set.mem_Ioi.mpr hxy)]
  · have hNZ:y∉Function.support (bumpTest d n).f:=by
      change y∉Function.support ((lowerBump d n).normed volume)
      rw [(lowerBump d n).support_normed_eq]
      simpa [lowerBump] using hy
    simp [Function.notMem_support.mp hNZ]

lemma bump_PV_eq_ordinary {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {n:ℕ} {x:Space d} (hx:fluxEps n<‖x‖):
    higherPV k P (bumpTest d n).f x=ordinaryBumpConvolution k P n x:=by
  unfold higherPV
  have hEv:(fun ε:ℝ=>higherTrunc k P (bumpTest d n).f ε x)=ᶠ[𝓝[>] 0]
      (fun _=>ordinaryBumpConvolution k P n x):=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx))] with ε hε
    exact bump_trunc_eq_ordinary k P (by have h:ε<‖x‖-fluxEps n:=hε;linarith)
  exact (tendsto_const_nhds.congr' hEv.symm).limUnder_eq

/-- Simultaneous true weak endpoint receiver for the three physical operators.
No global boundedness or numerical estimate is assumed. -/
theorem weak_pointmass_lower {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    (T:(Space d→ℝ)→Space d→ℝ≥0∞)
    (hT:∀ n x,fluxEps n<‖x‖→ENNReal.ofReal ‖ordinaryBumpConvolution k P n x‖≤T (bumpTest d n).f x):
    ENNReal.ofReal (R356.weakLowerBound d k*
      ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d)≤weakNorm T:=by
  let S:ℕ→Set (Space d):=fun n=>{x|fluxEps n<‖x‖ ∧ 1<‖ordinaryBumpConvolution k P n x‖}
  let A:ℕ→Set (Space d):=fun m=>⋂ n:ℕ,⋂ (_:m≤n),S n
  have hA:Monotone A:=by
    intro a b hab x h
    simp only [A,mem_iInter] at h ⊢
    exact fun n hbn=>h n (hab.trans hbn)
  have hBound:∀ n,volume (S n)≤weakNorm T:=by
    intro n
    have hSub:S n⊆{x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=by
      intro x hx
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num:0≤(1:ℝ))).mpr hx.2).trans_le (hT n x hx.1)
    calc
      _≤volume {x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=measure_mono hSub
      _=ENNReal.ofReal 1*volume {x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=by simp
      _≤_:=le_trans (le_iSup (fun ell:{ell:ℝ //0<ell}=>ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T (bumpTest d n).f x}) ⟨1,zero_lt_one⟩)
        (show (⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T (bumpTest d n).f x})≤weakNorm T from by unfold weakNorm;exact le_iSup (fun f:WeakTest d=>⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T f.f x}) (bumpTest d n))
  have hSub:{x:Space d|1<‖higherKernel k P x‖}⊆⋃ m,A m:=by
    intro x hx
    have hxNZ:x≠0:=by
      intro hx0
      subst x
      have hkD:d+k≠0:=by omega
      simp [higherKernel,zero_pow hkD] at hx
      linarith
    have hR:=fluxEps_tendsto.eventually_lt_const (norm_pos_iff.mpr hxNZ)
    have hC:∀ᶠ n:ℕ in atTop,1<‖ordinaryBumpConvolution k P n x‖:=
      (ordinaryBumpConvolution_tendsto k (fun i=>(hP i).smooth.continuous) hxNZ).norm.eventually_const_lt hx
    obtain ⟨m,hm⟩:=eventually_atTop.mp (hR.and hC)
    exact mem_iUnion.mpr ⟨m,by simp only [A,mem_iInter];intro n hn;exact hm n hn⟩
  calc
    _=volume {x:Space d|1<‖higherKernel k P x‖}:=by
      rw [higherKernel_level_measure hd hk hP (ell:=1) zero_lt_one,div_one]
    _≤volume (⋃ m,A m):=measure_mono hSub
    _=⨆ m,volume (A m):=hA.measure_iUnion
    _≤_:=iSup_le (fun m=> (measure_mono (show A m⊆S m from fun x hx=>(mem_iInter.mp (mem_iInter.mp hx m)) le_rfl)).trans (hBound m))

end
end R356.Actual
