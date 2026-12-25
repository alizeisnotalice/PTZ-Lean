import R506.UniformKernel
import R506.Normalize
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate ContDiff InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d:ℕ}
local notation "V" => Spatial d
local notation "P" => Phase d

theorem truncate_eventually (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (x:V) :
    ∀ᶠ n:ℕ in atTop, truncateSchwartz f hf n x = f x := by
  obtain ⟨N,hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : truncateBump (d:=d) n x = 1 := (truncateBump n).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖x‖≤(n:ℝ)+1; exact hN.trans ((Nat.cast_le.mpr hn).trans (by linarith)))
  simp [he]

theorem truncate_norm (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (n:ℕ) (x:V) :
    ‖truncateSchwartz f hf n x‖ ≤ ‖f x‖ := by
  rw [truncateSchwartz_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ((truncateBump n).nonneg)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((truncateBump n).le_one)

theorem truncate_mass_le (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (hL:MemLp f 2 volume) (n:ℕ) :
    mass (truncateSchwartz f hf n) ≤ mass f := by
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>sq_nonneg _)) ((memLp_two_iff_integrable_sq_norm hL.1).mp hL)
  filter_upwards with x
  simpa [pow_two] using mul_self_le_mul_self (norm_nonneg _) (truncate_norm f hf n x)

private theorem norm_kernel (f:V→ℂ) (x ξ y:V) :
    ‖integrand f f x ξ y‖ = ‖f (x+(1/2:ℝ) • y)‖ * ‖f (x-(1/2:ℝ) • y)‖ := by
  simp [integrand,Complex.norm_exp]

attribute [local fun_prop] Complex.continuous_conj continuous_freqProj continuous_posProj

theorem truncate_signed_limit (f:V→ℂ) (hf:ContDiff ℝ ∞ f) (G:V→ℝ) (hg:Integrable G)
    (hB:∀ x ξ y, ‖integrand f f x ξ y‖ ≤ G y) {K:Set P} (hK:volume K ≠ ⊤) :
    Tendsto (fun n:ℕ=>signedCutoff K (truncateSchwartz f hf n)) atTop (𝓝 (signedCutoff K f)) := by
  let T (n:ℕ) := truncateSchwartz f hf n
  have htn (n:ℕ) (x ξ y:V) : ‖integrand (T n) (T n) x ξ y‖ ≤ G y := by
    apply le_trans _ (hB x ξ y)
    rw [norm_kernel,norm_kernel]
    exact mul_le_mul (truncate_norm f hf n _) (truncate_norm f hf n _) (norm_nonneg _) (norm_nonneg _)
  have hbcont (n:ℕ) (x ξ:V) : Continuous fun y=>integrand (T n) (T n) x ξ y := by
    have h := (T n).continuous
    unfold integrand; fun_prop
  have hwcont (n:ℕ) : Continuous (fun z:P=>wigner (T n) (T n) (posProj z) (freqProj z)) := by
    apply continuous_of_dominated (bound:=G)
    · intro z; exact (hbcont n _ _).aestronglyMeasurable
    · intro z; exact Eventually.of_forall (htn n _ _)
    · exact hg
    · filter_upwards with y
      have h := (T n).continuous
      change Continuous (fun z:P => integrand (T n) (T n) (posProj z) (freqProj z) y)
      unfold integrand; fun_prop
  have hwin (z:P) : Tendsto (fun n:ℕ=> wigner (T n) (T n) (posProj z) (freqProj z)) atTop
      (𝓝 (wigner f f (posProj z) (freqProj z))) := by
    apply tendsto_integral_of_dominated_convergence G
    · intro n; exact (hbcont n _ _).aestronglyMeasurable
    · exact hg
    · intro n; exact Eventually.of_forall (htn n _ _)
    · filter_upwards with y
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [truncate_eventually f hf (posProj z+(1/2:ℝ) • y),
        truncate_eventually f hf (posProj z-(1/2:ℝ) • y)] with n h1 h2
      change integrand f f _ _ _=integrand (T n) (T n) _ _ _
      simp only [integrand,T,h1,h2]
  apply tendsto_integral_of_dominated_convergence (fun _=>∫ y, G y)
  · intro n; exact (Complex.continuous_re.comp (hwcont n)).aestronglyMeasurable
  · exact integrableOn_const hK
  · intro n; filter_upwards with z
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    exact norm_integral_le_of_norm_le hg (Eventually.of_forall (htn n _ _))
  · exact Eventually.of_forall fun z=>Complex.continuous_re.continuousAt.tendsto.comp (hwin z)

/-- The only bridge from finite Gaussian combinations to the target Schwartz
space: smooth compact cutoffs plus dominated convergence for the true kernels. -/
theorem recover_schwartz {K:Set P} (hK:volume K ≠ ⊤) (f:V→ℂ) (hf:ContDiff ℝ ∞ f)
    (hL:MemLp f 2 volume) (G:V→ℝ) (hg:Integrable G)
    (hB:∀ x ξ y, ‖integrand f f x ξ y‖ ≤ G y) {a:ℝ} (ha:0≤a)
    (h:a*mass f < signedCutoff K f) :
    ∃ g:SchwartzMap V ℂ, mass g=1 ∧ a<signedCutoff K g := by
  obtain ⟨n,hn⟩ := ((truncate_signed_limit f hf G hg hB hK).eventually_const_lt h).exists
  apply normalize_schwartz (truncateSchwartz f hf n) ha
  exact (mul_le_mul_of_nonneg_left (truncate_mass_le f hf hL n) ha).trans_lt hn
end PTZ.R506
