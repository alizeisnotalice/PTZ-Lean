import R324.ActualSchwartzFourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
namespace Directional
open MeasureTheory Set Filter Complex Real R324
open scoped ENNReal NNReal Topology Classical BigOperators ContDiff FourierTransform SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V][MeasurableSpace V][BorelSpace V]

/-- A genuinely compact smooth symbol is a Schwartz map, with every
weighted derivative bounded by compactness of its actual support. -/
def smoothCompactSchwartz (f:V → ℂ)(hs:ContDiff ℝ ∞ f)(hc:HasCompactSupport f):SchwartzMap V ℂ where
  toFun:=f
  smooth':=hs
  decay':=by
    intro k n
    let G:V → ℝ:=fun x=> ‖x‖^k*‖iteratedFDeriv ℝ n f x‖
    have hG:Continuous G:=(continuous_norm.pow k).mul
      (hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
    have hBound:BddAbove (G '' tsupport f):=(hc.image hG).bddAbove
    obtain ⟨C,hC⟩:=hBound
    refine ⟨max C 0,fun x=> ?_⟩
    by_cases hx:x∈tsupport f
    · exact (hC (mem_image_of_mem G hx)).trans (le_max_left _ _)
    · have hh:x∉Function.support (iteratedFDeriv ℝ n f):=
        fun h=> hx (support_iteratedFDeriv_subset n h)
      have hzero:iteratedFDeriv ℝ n f x=0:=Function.notMem_support.mp hh
      rw [hzero,norm_zero,mul_zero]
      exact le_max_right _ _

lemma smoothCompactSchwartz_apply (f:V → ℂ)(hs:ContDiff ℝ ∞ f)(hc:HasCompactSupport f)(x:V):
    smoothCompactSchwartz f hs hc x=f x:=rfl

def schwartzNeg (V:Type*)[NormedAddCommGroup V][NormedSpace ℝ V]:V≃L[ℝ]V:=
  ContinuousLinearEquiv.neg ℝ

def schwartzInv (f:SchwartzMap V ℂ):SchwartzMap V ℂ:=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (schwartzNeg V) (actualSchwartzFourier f)
lemma schwartzInv_apply (f:SchwartzMap V ℂ)(x:V):schwartzInv f x=𝓕⁻ (f:V → ℂ) x:=by
  rw [schwartzInv,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact (Real.fourierIntegralInv_eq_fourierIntegral_neg _ _).symm
lemma schwartzInv_fourier (f:SchwartzMap V ℂ):𝓕 (schwartzInv f:V → ℂ)=f:=by
  have he:(schwartzInv f:V → ℂ)=𝓕⁻ (f:V → ℂ):=funext (schwartzInv_apply f)
  rw [he]
  exact f.continuous.fourier_inversion_inv f.integrable (schwartz_fourier_integrable f)

/-- Uniform polynomial decay of a Schwartz kernel, including at the origin. -/
theorem schwartz_one_add_decay (f:SchwartzMap V ℂ)(k:ℕ):
    ∃C:ℝ,0 < C∧∀x,‖f x‖*(1+‖x‖)^k ≤ C:=by
  obtain ⟨A,hA,hAB⟩:=f.decay 0 0
  obtain ⟨B,hB,hBD⟩:=f.decay k 0
  refine ⟨(2:ℝ)^k*(A+B),by positivity,fun x=> ?_⟩
  have h1:‖f x‖ ≤ A:=by simpa using hAB x
  have h2:‖x‖^k*‖f x‖ ≤ B:=by simpa using hBD x
  by_cases h:‖x‖ ≤ 1
  · have hP:(1+‖x‖)^k ≤ (2:ℝ)^k:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ A*(2:ℝ)^k:=mul_le_mul h1 hP (by positivity) hA.le
      _ ≤ _:=by nlinarith [pow_nonneg (by norm_num:0 ≤ (2:ℝ)) k]
  · have hP:(1+‖x‖)^k ≤ (2*‖x‖)^k:=pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ ‖f x‖*(2*‖x‖)^k:=mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _=(2:ℝ)^k*(‖x‖^k*‖f x‖):=by rw [mul_pow];ring
      _ ≤ (2:ℝ)^k*B:=mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _:=by gcongr;linarith

def dyadicBump:ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
lemma dyadicBump_one {x:ℝ}(hx:|x| ≤ 1):dyadicBump x=1:=by
  exact dyadicBump.one_of_mem_closedBall (by simpa [dyadicBump,Metric.mem_closedBall,Real.dist_eq] using hx)
lemma dyadicBump_zero {x:ℝ}(hx:2 ≤ |x|):dyadicBump x=0:=by
  exact dyadicBump.zero_of_le_dist (by simpa [dyadicBump,Real.dist_eq] using hx)

def dyadicCutoff (x:ℝ):ℂ:=(dyadicBump x:ℂ)-(dyadicBump (2*x):ℂ)
lemma dyadicCutoff_smooth:ContDiff ℝ ∞ dyadicCutoff:=by
  unfold dyadicCutoff
  have h:ContDiff ℝ ∞ (fun x:ℝ=>(dyadicBump x:ℂ)):=Complex.ofRealCLM.contDiff.comp dyadicBump.contDiff
  exact h.sub (h.comp ((contDiff_const (c:=(2:ℝ))).mul contDiff_id))
lemma dyadicCutoff_zero_small {x:ℝ}(hx:|x| ≤ 1/2):dyadicCutoff x=0:=by
  have h2:|2*x| ≤ 1:=by rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))];linarith
  have h1:|x|≤1:=by linarith
  simp [dyadicCutoff,dyadicBump_one h1,dyadicBump_one h2]
lemma dyadicCutoff_zero_large {x:ℝ}(hx:2 ≤ |x|):dyadicCutoff x=0:=by
  have h2:2 ≤ |2*x|:=by rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))];linarith
  simp [dyadicCutoff,dyadicBump_zero hx,dyadicBump_zero h2]
lemma dyadicCutoff_compact:HasCompactSupport dyadicCutoff:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
  intro x hx
  by_contra hh
  have h:2 < |x|:=lt_of_not_ge (fun H=>hh (abs_le.mp H))
  exact hx (dyadicCutoff_zero_large h.le)

/-- Smooth annular cutoff, exactly telescoping on every finite dyadic interval. -/
lemma dyadicCutoff_telescope (a:ℤ)(N:ℕ)(x:ℝ):
    (∑j∈Finset.range N,dyadicCutoff ((2:ℝ)^(a+(j:ℤ))*x))=
      (dyadicBump ((2:ℝ)^a*x):ℂ)-(dyadicBump ((2:ℝ)^(a+(N:ℤ))*x):ℂ):=by
  let g:ℕ → ℂ:=fun j=> (dyadicBump ((2:ℝ)^(a+(j:ℤ))*x):ℂ)
  have he:∀j:ℕ,dyadicCutoff ((2:ℝ)^(a+(j:ℤ))*x)=g j-g (j+1):=by
    intro j
    unfold dyadicCutoff g
    have h:2*((2:ℝ)^(a+(j:ℤ))*x)=(2:ℝ)^(a+((j+1:ℕ):ℤ))*x:=by
      rw [Nat.cast_add,Nat.cast_one,←add_assoc,zpow_add₀ (by norm_num:(2:ℝ)≠0) (a+(j:ℤ)) 1,zpow_one]
      ring
    rw [h]
  simp_rw [he]
  induction N with
  | zero => simp [g]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    unfold g
    ring

end
end Directional
