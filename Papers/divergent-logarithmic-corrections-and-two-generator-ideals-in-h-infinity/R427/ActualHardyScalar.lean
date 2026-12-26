import R427.ActualMassLayers
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.TaylorSeries

/-! Actual scalar analytic Taylor and Hardy estimates on the normalized
AddCircle Fourier Hilbert basis, with no assumed Parseval identity. -/
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle ContinuousMap
open scoped BigOperators ENNReal
noncomputable section
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
abbrev CircleOne := AddCircle (1:ℝ)
abbrev CircleL2 := MeasureTheory.Lp ℂ 2 (@haarAddCircle 1 _)

def actualTaylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0

lemma actual_taylor_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasSum (fun n => actualTaylorCoeff f n*z^n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 2 with n
  simp [actualTaylorCoeff,smul_eq_mul]
  ring

lemma taylor_norm_radius_summable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Summable (fun n => ‖actualTaylorCoeff f n‖*r^n) := by
  obtain ⟨R,hrR,hR1⟩ := exists_between hr1
  have hR0 : 0<R := hr0.trans_lt hrR
  have hR : (R:ℂ) ∈ unitDisk := (mem_unitDisk_iff _).mpr (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0] using hR1)
  have ht := (actual_taylor_hasSum hf hR).summable.tendsto_atTop_zero.norm
  simp only [norm_zero] at ht
  have hte := ht.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hgeom : Summable (fun n => (r/R)^n) := summable_geometric_of_norm_lt_one (by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr0 hR0.le)]
    exact (div_lt_one hR0).2 hrR)
  apply Summable.of_norm_bounded_eventually _ hgeom
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hte] with n hn
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0,norm_pow] at hn
  change ‖actualTaylorCoeff f n‖*R^n≤1 at hn
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)), div_pow]
  apply (le_div_iff₀ (pow_pos hR0 _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hr0 n)]

lemma circle_fourier_pow (n : ℕ) (x : CircleOne) :
    (fourier 1 x)^n = fourier (n:ℤ) x := by
  induction n with
  | zero => simp [fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add]

def circlePoint (r : ℝ) : C(CircleOne,ℂ) :=
  (r:ℂ) • fourier 1

lemma norm_circlePoint (r : ℝ) (hr : 0≤r) (x : CircleOne) :
    ‖circlePoint r x‖=r := by
  change ‖(r:ℂ)*fourier 1 x‖=r
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  rw [show ‖fourier 1 x‖ = (1:ℝ) from Circle.norm_coe _,mul_one]

def analyticCircleTrace (f : ℂ → ℂ) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    (hf : DifferentiableOn ℂ f unitDisk) : C(CircleOne,ℂ) where
  toFun := fun x => f (circlePoint r x)
  continuous_toFun := hf.continuousOn.comp_continuous (circlePoint r).continuous
    (fun x => (mem_unitDisk_iff _).mpr (by rw [norm_circlePoint r hr0]; exact hr1))

def scaledTaylorTerm (f : ℂ → ℂ) (r : ℝ) (n : ℕ) : C(CircleOne,ℂ) :=
  (actualTaylorCoeff f n*(r:ℂ)^n) • fourier (n:ℤ)

lemma scaledTaylorTerm_summable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Summable (scaledTaylorTerm f r) := by
  apply Summable.of_norm
  simpa [scaledTaylorTerm,norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,fourier_norm] using
    taylor_norm_radius_summable hf hr0 hr1

lemma analyticCircleTrace_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    HasSum (scaledTaylorTerm f r) (analyticCircleTrace f hr0 hr1 hf) := by
  have h := (scaledTaylorTerm_summable hf hr0 hr1).hasSum
  have heq : (∑' n,scaledTaylorTerm f r n) = analyticCircleTrace f hr0 hr1 hf := by
    ext x
    have hh := (ContinuousMap.evalCLM ℂ x).hasSum h
    have hTaylor := actual_taylor_hasSum hf ((mem_unitDisk_iff (circlePoint r x)).mpr (by rw [norm_circlePoint r hr0]; exact hr1))
    have he : ∀ n, (ContinuousMap.evalCLM ℂ x) (scaledTaylorTerm f r n) =
        actualTaylorCoeff f n * (circlePoint r x)^n := by
      intro n
      change (actualTaylorCoeff f n*(r:ℂ)^n)*fourier (n:ℤ) x =
        actualTaylorCoeff f n*((r:ℂ)*fourier 1 x)^n
      rw [mul_pow,circle_fourier_pow]; ring
    have hh' := hh.congr_fun (fun n => (he n).symm)
    exact hh'.unique hTaylor
  exact heq ▸ h

def circleL2Map : C(CircleOne,ℂ) →L[ℂ] CircleL2 :=
  ContinuousMap.toLp 2 (@haarAddCircle 1 _) ℂ

def traceL2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) : CircleL2 :=
  circleL2Map (analyticCircleTrace f hr0 hr1 hf)

lemma trace_fourier_coeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (n : ℕ) :
    (fourierBasis.repr (traceL2 hf hr0 hr1)) (n:ℤ) = actualTaylorCoeff f n*(r:ℂ)^n := by
  let L : C(CircleOne,ℂ) →L[ℂ] ℂ := (innerSL ℂ ((@fourierBasis 1 _) (n:ℤ))).comp circleL2Map
  have hsum := L.hasSum (analyticCircleTrace_hasSum hf hr0 hr1)
  have he : ∀ j : ℕ, L (scaledTaylorTerm f r j) =
      if j=n then actualTaylorCoeff f j*(r:ℂ)^j else 0 := by
    intro j
    change inner ℂ ((@fourierBasis 1 _) (n:ℤ)) (circleL2Map (scaledTaylorTerm f r j)) = _
    unfold scaledTaylorTerm
    rw [map_smul]
    have hmap : circleL2Map (fourier (j:ℤ)) = ((@fourierBasis 1 _) (j:ℤ)) := by
      simp [circleL2Map,coe_fourierBasis]
    rw [hmap,inner_smul_right,(orthonormal_iff_ite.mp (@fourierBasis 1 _).orthonormal)]
    by_cases h : j=n
    · subst j; simp
    · have he' : (n:ℤ)≠(j:ℤ) := by exact_mod_cast Ne.symm h
      simp [he',h]
  have hterm : ∀ j, (if j=n then actualTaylorCoeff f n*(r:ℂ)^n else 0) =
      L (scaledTaylorTerm f r j) := by
    intro j; rw [he]; split_ifs with h <;> simp [h]
  have hh := (hasSum_ite_eq n (actualTaylorCoeff f n*(r:ℂ)^n)).congr_fun (fun j => (hterm j).symm)
  have h := hsum.unique hh
  rw [HilbertBasis.repr_apply_apply]
  exact h

lemma trace_fourier_negative {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (n : ℤ) (hn : n<0) :
    (fourierBasis.repr (traceL2 hf hr0 hr1)) n=0 := by
  let L : C(CircleOne,ℂ) →L[ℂ] ℂ := (innerSL ℂ ((@fourierBasis 1 _) n)).comp circleL2Map
  have hsum := L.hasSum (analyticCircleTrace_hasSum hf hr0 hr1)
  have he : ∀ j : ℕ, L (scaledTaylorTerm f r j)=0 := by
    intro j
    change inner ℂ ((@fourierBasis 1 _) n) (circleL2Map (scaledTaylorTerm f r j)) = _
    unfold scaledTaylorTerm
    rw [map_smul]
    have hmap : circleL2Map (fourier (j:ℤ)) = ((@fourierBasis 1 _) (j:ℤ)) := by
      simp [circleL2Map,coe_fourierBasis]
    rw [hmap,inner_smul_right,(orthonormal_iff_ite.mp (@fourierBasis 1 _).orthonormal)]
    have he' : n≠(j:ℤ) := by omega
    simp [he']
  have hh : HasSum (fun j : ℕ => L (scaledTaylorTerm f r j)) 0 :=
    (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0).congr_fun he
  rw [HilbertBasis.repr_apply_apply]
  exact hsum.unique hh

lemma circleL2Map_norm_sq (f : C(CircleOne,ℂ)) :
    ‖circleL2Map f‖^2 = ∫ x, ‖f x‖^2 ∂(@haarAddCircle 1 _) := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  change (inner ℂ (circleL2Map f) (circleL2Map f)).re = _
  unfold circleL2Map
  rw [ContinuousMap.inner_toLp]
  have hi : Integrable (fun x => f x*starRingEnd ℂ (f x)) (@haarAddCircle 1 _) :=
    (f.continuous.mul ((continuous_star.comp f.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change RCLike.re (∫ x : CircleOne, f x * (starRingEnd ℂ) (f x) ∂haarAddCircle) = _
  rw [← integral_re hi]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro x
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl

theorem actual_Hardy_prefix_Bessel {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (N : ℕ) :
    ∑ n ∈ range N, ‖actualTaylorCoeff f n‖^2*r^(2*n) ≤ ‖traceL2 hf hr0 hr1‖^2 := by
  let b := @fourierBasis 1 _
  let l := b.repr (traceL2 hf hr0 hr1)
  have hcast : Set.InjOn (fun n : ℕ => (n:ℤ)) (Finset.range N : Set ℕ) :=
    fun a _ b _ h => Int.ofNat.inj h
  have he : ∑ n ∈ range N, ‖actualTaylorCoeff f n‖^2*r^(2*n) =
      ∑ n ∈ range N, ‖l (n:ℤ)‖^2 := by
    apply sum_congr rfl
    intro j _
    change ‖actualTaylorCoeff f j‖^2*r^(2*j)=‖(fourierBasis.repr (traceL2 hf hr0 hr1)) (j:ℤ)‖^2
    rw [trace_fourier_coeff hf hr0 hr1,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_pow,
      show 2*j=j*2 by omega,pow_mul]
  have hs := (lp.memℓp l).summable (by norm_num : 0<(2:ENNReal).toReal)
  norm_num at hs
  have hn : ‖l‖^2 = ∑' i,‖l i‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ENNReal).toReal) l
  rw [he,← sum_image (f:=fun i => ‖l i‖^2) hcast]
  exact (hs.sum_le_tsum _ (fun i _ => sq_nonneg _)).trans (by rw [← hn]; simp [l])

/-- True scalar Hardy circle energy estimation from pointwise multiplication. -/
lemma traceL2_mul_bound {f g : ℂ→ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    (hg : DifferentiableOn ℂ g unitDisk) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) {A : ℝ}
    (hA : 0≤A) (hbound : ∀ z, ‖z‖=r → ‖f z‖≤A) :
    ‖traceL2 (hf.mul hg) hr0 hr1‖^2 ≤ A^2*‖traceL2 hg hr0 hr1‖^2 := by
  unfold traceL2
  rw [circleL2Map_norm_sq,circleL2Map_norm_sq,← integral_const_mul]
  apply integral_mono
    (((analyticCircleTrace (fun z=>f z*g z) hr0 hr1 (hf.mul hg)).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul ((analyticCircleTrace g hr0 hr1 hg).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  intro x
  change ‖f (circlePoint r x)*g (circlePoint r x)‖^2 ≤ A^2*‖g (circlePoint r x)‖^2
  rw [norm_mul,mul_pow]
  have hn := hbound _ (norm_circlePoint r hr0 x)
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (f (circlePoint r x))]) (sq_nonneg _)

def finiteHardyPolynomial (h : ℕ→ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (n+1), h j*z^j

lemma finiteHardyPolynomial_diff (h : ℕ→ℂ) (n : ℕ) :
    Differentiable ℂ (finiteHardyPolynomial h n) :=
  Differentiable.sum (fun j _ => (differentiable_const _).mul (differentiable_id.pow _))

lemma finiteHardyPolynomial_trace_norm (h : ℕ→ℂ) (n : ℕ) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    ‖traceL2 (finiteHardyPolynomial_diff h n).differentiableOn hr0 hr1‖^2 =
      ∑ j ∈ range (n+1), ‖h j‖^2*r^(2*j) := by
  have he : analyticCircleTrace (finiteHardyPolynomial h n) hr0 hr1
      (finiteHardyPolynomial_diff h n).differentiableOn =
      ∑ j ∈ range (n+1), (h j*(r:ℂ)^j) • fourier (j:ℤ) := by
    ext x
    change finiteHardyPolynomial h n ((r:ℂ)*fourier 1 x) = _
    simp only [finiteHardyPolynomial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_pow,circle_fourier_pow]
    apply sum_congr rfl
    intro j _; ring
  unfold traceL2
  rw [he,map_sum]
  simp only [map_smul]
  have horth : Orthonormal ℂ (fun j : ℕ => circleL2Map (fourier (j:ℤ))) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := orthonormal_iff_ite.mp (@orthonormal_fourier 1 _) (i:ℤ) (j:ℤ)
    exact_mod_cast h
  rw [norm_sq_eq_re_inner (𝕜:=ℂ), horth.inner_sum]
  simp only [Complex.re_sum, mul_comm (starRingEnd ℂ _),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [← Complex.ofReal_sum]
  change ∑ j ∈ range (n+1), ‖h j*(r:ℂ)^j‖^2 = _
  apply sum_congr rfl
  intro j _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_pow,
    show 2*j=j*2 by omega,pow_mul]

def finiteHardyEnergy (h : ℕ→ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), ‖h j‖^2

lemma finiteHardyEnergy_nonneg (h : ℕ→ℂ) (n : ℕ) : 0≤finiteHardyEnergy h n :=
  sum_nonneg (fun _ _ => sq_nonneg _)

/-- Actual finite Hardy compression of scalar analytic multiplication at every
interior radius, in terms of the genuine Taylor coefficients of the product.
The input is a finite-degree polynomial with all arbitrary complex
coefficients, not merely basis vectors. -/
theorem actual_scalar_finite_compression {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (h : ℕ→ℂ) (n : ℕ) {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {A : ℝ}
    (hA : 0≤A) (hbound : ∀ z,‖z‖=r → ‖τ z‖≤A) :
    ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h n z) j‖^2 ≤
      (A/r^n)^2*finiteHardyEnergy h n := by
  let g := finiteHardyPolynomial h n
  have hg : DifferentiableOn ℂ g unitDisk := (finiteHardyPolynomial_diff h n).differentiableOn
  have hb := actual_Hardy_prefix_Bessel (hτ.mul hg) hr0.le hr1 (n+1)
  have hm := traceL2_mul_bound hτ hg hr0.le hr1 hA hbound
  have hnorm := finiteHardyPolynomial_trace_norm h n hr0.le hr1
  have h1 : ‖traceL2 hg hr0.le hr1‖^2 ≤ finiteHardyEnergy h n := by
    rw [hnorm]
    exact sum_le_sum (fun j hj => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le))
  have h2 : ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*g z) j‖^2*r^(2*n) ≤
      ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*g z) j‖^2*r^(2*j) :=
    sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (by have := mem_range.mp hj; omega))
      (sq_nonneg _))
  rw [← sum_mul] at h2
  have h3 := h2.trans (hb.trans (hm.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg A))))
  rw [div_pow,← pow_mul,show n*2=2*n by omega,div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hr0 _)).mpr
  exact h3
theorem actual_scalar_prefix_compression {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (h : ℕ→ℂ) (n m : ℕ) {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {A : ℝ}
    (hA : 0≤A) (hbound : ∀ z,‖z‖=r → ‖τ z‖≤A) :
    ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2 ≤
      (A/r^n)^2*finiteHardyEnergy h m := by
  let g := finiteHardyPolynomial h m
  have hg : DifferentiableOn ℂ g unitDisk := (finiteHardyPolynomial_diff h m).differentiableOn
  have hb := actual_Hardy_prefix_Bessel (hτ.mul hg) hr0.le hr1 (n+1)
  have hm := traceL2_mul_bound hτ hg hr0.le hr1 hA hbound
  have hnorm := finiteHardyPolynomial_trace_norm h m hr0.le hr1
  have h1 : ‖traceL2 hg hr0.le hr1‖^2 ≤ finiteHardyEnergy h m := by
    rw [hnorm]
    exact sum_le_sum (fun j hj => mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le))
  have h2 : ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*g z) j‖^2*r^(2*n) ≤
      ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*g z) j‖^2*r^(2*j) :=
    sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (by have := mem_range.mp hj; omega))
      (sq_nonneg _))
  rw [← sum_mul] at h2
  have h3 := h2.trans (hb.trans (hm.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg A))))
  rw [div_pow,← pow_mul,show n*2=2*n by omega,div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hr0 _)).mpr
  exact h3

lemma exists_positive_radius_pow {n : ℕ} (hn : 1≤n) {u : ℝ} (hu : 0<u) (hu1 : u<1) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ r^n=u := by
  let r := u^(1/(n:ℝ))
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  refine ⟨r,Real.rpow_pos_of_pos hu _,Real.rpow_lt_one hu.le hu1 (by positivity),?_⟩
  dsimp [r]
  rw [← Real.rpow_natCast,← Real.rpow_mul hu.le,div_mul_cancel₀ _ (ne_of_gt hn0),Real.rpow_one]

lemma first_scalar_radius {s a : ℝ} (hs : 0<s) (hs1 : s≤1) (ha0 : 0≤a) (ha : a≤s) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ((a+s*u+u^2)/u)^2 ≤ 9*(a+s^2) := by
  by_cases hz : a=0
  · refine ⟨s/2,by linarith,by linarith,?_⟩
    rw [hz]
    have hh : (0+s*(s/2)+(s/2)^2)/(s/2)=1.5*s := by field_simp [ne_of_gt hs]; ring
    rw [hh]; nlinarith [sq_nonneg s]
  · let u := Real.sqrt a/2
    have hu : 0<u := div_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne ha0 (Ne.symm hz))) (by norm_num)
    have hu1 : u<1 := by
      have h := (Real.sqrt_le_one).mpr (ha.trans hs1)
      dsimp [u]; linarith
    have hh : (a+s*u+u^2)/u=5*u+s := by
      have hsq : a=4*u^2 := by dsimp [u]; nlinarith [Real.sq_sqrt ha0]
      rw [hsq]; field_simp [ne_of_gt hu]; ring
    refine ⟨u,hu,hu1,?_⟩
    rw [hh]
    have hsq : a=4*u^2 := by dsimp [u]; nlinarith [Real.sq_sqrt ha0]
    nlinarith [sq_nonneg (u-s)]

lemma second_scalar_radius {s b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : s≤b) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ((s+b*u^2+u^4)/u)^2/s ≤ 9*(b+Real.sqrt s) := by
  let v := s^(1/4:ℝ)
  let u0 := min v (Real.sqrt (s/b))
  let u := u0/2
  have hb0 : 0<b := hs.trans_le hb
  have hv0 : 0<v := Real.rpow_pos_of_pos hs _
  have hv1 : v≤1 := Real.rpow_le_one hs.le hs1 (by norm_num)
  have hu0 : 0<u0 := lt_min hv0 (Real.sqrt_pos.mpr (div_pos hs hb0))
  have hu : 0<u := div_pos hu0 (by norm_num)
  have hu1 : u<1 := by have hh : u0≤v := min_le_left _ _; dsimp [u]; linarith
  have hv2 : v^2=Real.sqrt s := by
    dsimp [v]; rw [← Real.rpow_natCast,← Real.rpow_mul hs.le,Real.sqrt_eq_rpow]; norm_num
  have hsqrt : 0<Real.sqrt s := Real.sqrt_pos.mpr hs
  have hterm : u^3/Real.sqrt s ≤ v/8 := by
    apply (div_le_iff₀ hsqrt).mpr
    have hdu : u≤v/2 := by dsimp [u,u0]; linarith [min_le_left v (Real.sqrt (s/b))]
    have h := pow_le_pow_left₀ hu.le hdu 3
    have hv3 : v^3=Real.sqrt s*v := by rw [pow_succ,hv2]
    nlinarith only [h,hv3]
  -- Use the two branches of the balancing radius, each strictly within the disk.
  have hrewrite : ((s+b*u^2+u^4)/u)^2/s =
      (Real.sqrt s/u + b*u/Real.sqrt s + u^3/Real.sqrt s)^2 := by
    have hsq := Real.sq_sqrt hs.le
    have heq : (s+b*u^2+u^4)/(u*Real.sqrt s)=
        Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s := by
      field_simp [ne_of_gt hu,ne_of_gt hsqrt]; nlinarith
    rw [← heq]
    simp only [div_pow,mul_pow,hsq,div_div]
  refine ⟨u,hu,hu1,?_⟩
  rw [hrewrite]
  have hnon : 0≤Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s := by positivity
  by_cases hbs : b≤Real.sqrt s
  · have hEq : u=v/2 := by
      dsimp [u,u0]
      rw [min_eq_left]
      rw [← Real.sqrt_sq hv0.le,hv2]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hb0]
      nlinarith [Real.sq_sqrt hs.le]
    have h1 : Real.sqrt s/u=2*v := by rw [hEq,← hv2]; field_simp [ne_of_gt hv0]; ring
    have h2 : b*u/Real.sqrt s≤v/2 := by
      rw [hEq,div_le_iff₀ hsqrt]
      nlinarith [mul_le_mul_of_nonneg_right hbs hv0.le]
    have he : Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s≤3*v := by linarith
    calc
      _ ≤ (3*v)^2 := by gcongr
      _ ≤ _ := by rw [mul_pow,hv2]; linarith
  · have hbs' := lt_of_not_ge hbs
    have hEq : u=Real.sqrt (s/b)/2 := by
      dsimp [u,u0]
      rw [min_eq_right]
      rw [← Real.sqrt_sq hv0.le,hv2]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hb0]
      nlinarith [Real.sq_sqrt hs.le]
    have hbS : 0<Real.sqrt b := Real.sqrt_pos.mpr hb0
    have h1 : Real.sqrt s/u=2*Real.sqrt b := by
      rw [hEq,Real.sqrt_div hs.le]
      field_simp [ne_of_gt hsqrt,ne_of_gt hbS] <;> ring
    have h2 : b*u/Real.sqrt s=Real.sqrt b/2 := by
      rw [hEq,Real.sqrt_div hs.le]
      field_simp [ne_of_gt hsqrt,ne_of_gt hbS]
      nlinarith [Real.sq_sqrt hb0.le]
    have hvb : v≤Real.sqrt b := by
      rw [← Real.sqrt_sq hv0.le,hv2]
      exact Real.sqrt_le_sqrt hbs'.le
    have he : Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s≤3*Real.sqrt b := by linarith
    calc
      _ ≤ (3*Real.sqrt b)^2 := by gcongr
      _ ≤ _ := by rw [mul_pow,Real.sq_sqrt hb0.le]; linarith

theorem actual_scalar_radial_prefix_bound {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    (h : ℕ→ℂ) (n m : ℕ) (hn : 1≤n) (hs : 0<cumulativeMass w n) :
    (∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2)/
        cumulativeMass w n ≤
      9*(min (cumulativeMass w (n/2)/cumulativeMass w n) (cumulativeMass w (2*n))+
        Real.sqrt (cumulativeMass w n))*finiteHardyEnergy h m := by
  let s := cumulativeMass w n
  let a := cumulativeMass w (n/2)
  let b := cumulativeMass w (2*n)
  let E := finiteHardyEnergy h m
  let Y := ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2
  have hs1 : s≤1 := (hws.sum_le_tsum _ (fun j _=>hw j)).trans htotal
  have ha0 : 0≤a := cumulativeMass_nonneg w hw _
  have ha : a≤s := cumulativeMass_mono w hw (by omega)
  have hb : s≤b := cumulativeMass_mono w hw (by omega)
  have hE : 0≤E := finiteHardyEnergy_nonneg _ _
  have test : ∀ u : ℝ, 0<u → u<1 → ∃ r : ℝ, 0<r ∧ r<1 ∧ r^n=u ∧
      Y ≤ (radialProfile w r/u)^2*E := by
    intro u hu hu1
    obtain ⟨r,hr0,hr1,hru⟩ := exists_positive_radius_pow hn hu hu1
    have hA : 0≤radialProfile w r :=
      tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hh := actual_scalar_prefix_compression hτ h n m hr0 hr1 hA (fun z hz=>by
      have hzD := (mem_unitDisk_iff z).mpr (hz ▸ hr1)
      simpa [hz] using hgate z hzD)
    rw [hru] at hh
    exact ⟨r,hr0,hr1,hru,hh⟩
  have hFirst : Y/s≤9*(a/s+s)*E := by
    obtain ⟨u,hu,hu1,hsmall⟩ := first_scalar_radius hs hs1 ha0 ha
    obtain ⟨r,hr0,hr1,hru,ht⟩ := test u hu hu1
    have hh := radialProfile_first w hw hws htotal n hr0.le hr1.le
    rw [hru] at hh
    have hA0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hC := div_le_div_of_nonneg_right hh hu.le
    have hsq : (radialProfile w r/u)^2≤((a+s*u+u^2)/u)^2 := by
      have hp : 0≤radialProfile w r/u := div_nonneg hA0 hu.le
      nlinarith
    apply (div_le_iff₀ hs).mpr
    have h' := ht.trans (mul_le_mul_of_nonneg_right (hsq.trans hsmall) hE)
    calc
      Y ≤ 9*(a+s^2)*E := h'
      _ = _ := by field_simp [ne_of_gt hs]; ring
  have hSecond : Y/s≤9*(b+Real.sqrt s)*E := by
    obtain ⟨u,hu,hu1,hsmall⟩ := second_scalar_radius hs hs1 hb
    obtain ⟨r,hr0,hr1,hru,ht⟩ := test u hu hu1
    have hh := radialProfile_second w hw hws htotal n hr0.le hr1.le
    rw [hru] at hh
    have hA0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hC := div_le_div_of_nonneg_right hh hu.le
    have hsq : (radialProfile w r/u)^2≤((s+b*u^2+u^4)/u)^2 := by
      have hp : 0≤radialProfile w r/u := div_nonneg hA0 hu.le
      nlinarith
    have hh' := (div_le_iff₀ hs).mp hsmall
    apply (div_le_iff₀ hs).mpr
    exact ht.trans (by nlinarith only [mul_le_mul_of_nonneg_right (hsq.trans hh') hE])
  have hss : s≤Real.sqrt s := by
    have h0 := Real.sqrt_nonneg s
    have hh := Real.sq_sqrt hs.le
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  change Y/s≤9*(min (a/s) b+Real.sqrt s)*E
  rcases le_total (a/s) b with h|h
  · rw [min_eq_left h]
    exact hFirst.trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  · rw [min_eq_right h]
    exact hSecond

lemma radialProfile_zero (w : ℕ→ℝ) : radialProfile w 0 = w 0 := by
  unfold radialProfile
  rw [tsum_eq_single 0]
  · simp
  · intro i hi
    have hh : 2*i≠0 := by omega
    rw [zero_pow hh,mul_zero]

lemma finiteHardyPolynomial_at_zero (h : ℕ→ℂ) (m : ℕ) :
    finiteHardyPolynomial h m 0=h 0 := by
  unfold finiteHardyPolynomial
  rw [sum_eq_single 0]
  · simp
  · intro j hj hne; simp [zero_pow hne]
  · intro hne; exact False.elim (hne (mem_range.mpr (by omega)))

lemma actualTaylorCoeff_zero (f : ℂ→ℂ) : actualTaylorCoeff f 0=f 0 := by
  simp [actualTaylorCoeff]

lemma radial_degree_zero_bound {τ : ℂ→ℂ}
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    (h : ℕ→ℂ) (m : ℕ) (hs : 0<cumulativeMass w 0) :
    ‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) 0‖^2/cumulativeMass w 0≤
      finiteHardyEnergy h m := by
  have hs0 : cumulativeMass w 0=w 0 := by simp [cumulativeMass]
  have hs' : 0<w 0 := hs0 ▸ hs
  have hs1 := (hws.sum_le_tsum {0} (fun i _=>hw i)).trans htotal
  simp only [sum_singleton] at hs1
  have ht := hgate 0 (by simp [unitDisk])
  rw [norm_zero,radialProfile_zero] at ht
  rw [actualTaylorCoeff_zero,finiteHardyPolynomial_at_zero,norm_mul,mul_pow,hs0]
  apply (div_le_iff₀ hs').mpr
  have hcoeff : ‖h 0‖^2≤finiteHardyEnergy h m :=
    single_le_sum (f:=fun j => ‖h j‖^2) (fun j _=>sq_nonneg _) (mem_range.mpr (by omega : 0<m+1))
  have hτsq : ‖τ 0‖^2≤w 0 := by nlinarith [norm_nonneg (τ 0),mul_nonneg (hw 0) (sub_nonneg.mpr hs1)]
  calc
    _ ≤ w 0*finiteHardyEnergy h m :=
      mul_le_mul hτsq hcoeff (sq_nonneg _) hs'.le
    _ = _ := by ring

/-- The genuine scalar diagonal weighted energy estimate for *all finite
polynomial inputs and all finite output prefixes*. Analytic Taylor
coefficients are not supplied as free scalar variables. This proves the
analytic Hardy estimate underlying the scalar radial theorem, with constant
289 (<400); the remaining Leech bridge is not assumed. -/
theorem actual_scalar_weighted_energy {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    (h : ℕ→ℂ) (m K : ℕ) :
    weightedPrefixEnergy (cumulativeMass w)
      (fun j => ‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2) K ≤
      289*finiteHardyEnergy h m := by
  let E := finiteHardyEnergy h m
  let y := fun j => ‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2
  let s := cumulativeMass w
  have hE : 0≤E := finiteHardyEnergy_nonneg _ _
  have hs0 : ∀ n,0≤s n := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  by_cases hzero : E=0
  · have hpoly0 : finiteHardyPolynomial h m = 0 := by
      ext z
      unfold finiteHardyPolynomial
      apply sum_eq_zero
      intro i hi
      have h1 : ‖h i‖^2 ≤ E := single_le_sum (f:=fun j => ‖h j‖^2) (fun j _=>sq_nonneg _) hi
      have hi0 : h i=0 := norm_eq_zero.mp (by rw [hzero] at h1; nlinarith [norm_nonneg (h i)])
      rw [hi0,zero_mul]
    have he : (fun z=>τ z*finiteHardyPolynomial h m z) = 0 := by rw [hpoly0]; ext z; simp
    change weightedPrefixEnergy s y K≤289*E
    have hder : ∀ j : ℕ,iteratedDeriv j (0:ℂ→ℂ)=0 := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [iteratedDeriv_succ,ih]; ext z; simp
    simp [weightedPrefixEnergy,y,he,actualTaylorCoeff,hzero,hder]
  · have hp : 0<E := lt_of_le_of_ne hE (Ne.symm hzero)
    let u := fun j => y j/E
    have h0 : 0<s 0 → u 0/s 0≤1 := by
      intro hs
      have hh := radial_degree_zero_bound w hw hws htotal hgate h m hs
      change y 0 / s 0 ≤ E at hh
      dsimp [u]
      rw [div_div, mul_comm E (s 0),← div_div]
      exact (div_le_one hp).mpr hh
    have hprefix : ∀ n,1≤n → 0<s n →
        (∑ j ∈ range (n+1),u j)/s n ≤ 9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n)) := by
      intro n hn hsn
      have hh := actual_scalar_radial_prefix_bound hτ w hw hws htotal hgate h n m hn hsn
      change (∑ j ∈ range (n+1),y j)/s n≤9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n))*E at hh
      dsimp [u]; rw [← sum_div,div_div,mul_comm E (s n),← div_div]
      exact (div_le_iff₀ hp).mpr hh
    have hh := actual_weighted_prefix_energy s u K (cumulativeMass_mono w hw) hs0 hs1
      (fun j=>div_nonneg (sq_nonneg _) hp.le) h0 hprefix
    unfold weightedPrefixEnergy at hh ⊢
    change ∑ j ∈ (range K).filter (fun n=>0<s n),y j/s j ≤ 289*E
    apply (div_le_iff₀ hp).mp
    have he : ∑ j ∈ (range K).filter (fun n=>0<s n),u j/s j =
        (∑ j ∈ (range K).filter (fun n=>0<s n),y j/s j)/E := by
      rw [sum_div]; apply sum_congr rfl; intro i hi; dsimp [u]; ring
    rwa [he] at hh

lemma actual_profile_zero_mass (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w)
    (htotal : ∑' i,w i≤1) (n : ℕ) (hs : cumulativeMass w n=0)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r≤1) :
    radialProfile w r≤r^(2*(n+1)) := by
  have hzero : ∀ i≤n,w i=0 := by
    intro i hi
    have hle : w i≤cumulativeMass w n := single_le_sum (fun j _=>hw j) (mem_range.mpr (by omega))
    rw [hs] at hle
    exact le_antisymm hle (hw i)
  have hsm := radialProfile_summable w hw hws hr0 hr1
  calc
    radialProfile w r≤ ∑' i,w i*r^(2*(n+1)) := by
      unfold radialProfile
      apply hsm.tsum_le_tsum _ (hws.mul_right _)
      intro i
      by_cases hi : i≤n
      · simp [hzero i hi]
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) (hw i)
    _ ≤ _ := by rw [tsum_mul_right]; exact mul_le_of_le_one_left (pow_nonneg hr0 _) htotal

theorem actual_scalar_zero_mass_outputs {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z ∈ unitDisk, ‖τ z‖≤radialProfile w ‖z‖)
    (h : ℕ→ℂ) (m n : ℕ) (hs : cumulativeMass w n=0) :
    actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) n=0 := by
  let E := finiteHardyEnergy h m
  let Y := ∑ j ∈ range (n+1),‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2
  have hE : 0≤E := finiteHardyEnergy_nonneg _ _
  have hY0 : 0≤Y := sum_nonneg (fun _ _=>sq_nonneg _)
  have hY : Y=0 := by
    by_contra! hh
    have hy : 0<Y := lt_of_le_of_ne hY0 (Ne.symm hh)
    let r := min (1/2:ℝ) (Y/(2*(E+1)))
    have hr0 : 0<r := lt_min (by norm_num) (div_pos hy (by positivity))
    have hr1 : r<1 := (min_le_left _ _).trans_lt (by norm_num)
    have hrY : r≤Y/(2*(E+1)) := min_le_right _ _
    have hbound : ∀ z,‖z‖=r → ‖τ z‖≤r^(2*(n+1)) := by
      intro z hz
      have hzD : z∈unitDisk := (mem_unitDisk_iff z).mpr (by rwa [hz])
      have hh := hgate z hzD
      rw [hz] at hh
      exact hh.trans (actual_profile_zero_mass w hw hws htotal n hs hr0.le hr1.le)
    have hcomp := actual_scalar_prefix_compression hτ h n m hr0 hr1 (pow_nonneg hr0.le _) hbound
    change Y ≤ (r^(2*(n+1))/r^n)^2*E at hcomp
    have he : r^(2*(n+1))/r^n=r^(n+2) := by
      rw [show 2*(n+1)=n+(n+2) by omega,pow_add,mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt hr0))]
    rw [he,← pow_mul] at hcomp
    have hpow : r^((n+2)*2)≤r := by simpa using pow_le_pow_of_le_one hr0.le hr1.le (by omega : 1≤(n+2)*2)
    have hYr : Y≤r*E := hcomp.trans (mul_le_mul_of_nonneg_right hpow hE)
    have hR := (le_div_iff₀ (show 0<2*(E+1) by positivity)).mp hrY
    nlinarith [mul_nonneg hr0.le hE]
  have hh : ‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) n‖^2≤Y :=
    single_le_sum (f:=fun j=>‖actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) j‖^2) (fun j _=>sq_nonneg _) (mem_range.mpr (by omega : n<n+1))
  exact norm_eq_zero.mp (by rw [hY] at hh; nlinarith [norm_nonneg (actualTaylorCoeff (fun z=>τ z*finiteHardyPolynomial h m z) n)])

end
end R427
