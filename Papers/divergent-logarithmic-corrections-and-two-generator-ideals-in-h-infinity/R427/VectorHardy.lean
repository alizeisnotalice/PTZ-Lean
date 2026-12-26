import R427.OperatorLeech

/-! Actual vector-valued Hardy Taylor and circle-energy bridge. -/
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle ContinuousMap
open scoped BigOperators ENNReal ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def vectorTaylorCoeff (f : ℂ→E) (n : ℕ) : E :=
  (n.factorial:ℂ)⁻¹ • iteratedDeriv n f 0

lemma vector_taylor_hasSum {f : ℂ→E} (hf : DifferentiableOn ℂ f unitDisk) {z : ℂ} (hz : z∈unitDisk) :
    HasSum (fun n=>z^n • vectorTaylorCoeff f n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 2 with n
  simp only [vectorTaylorCoeff,sub_zero,smul_smul,mul_comm]

lemma vector_taylor_norm_summable {f : ℂ→E} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    Summable (fun n=>‖vectorTaylorCoeff f n‖*r^n) := by
  obtain ⟨R,hrR,hR1⟩ := exists_between hr1
  have hR0 : 0<R := hr0.trans_lt hrR
  have hR : (R:ℂ)∈unitDisk := (mem_unitDisk_iff _).mpr (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0] using hR1)
  have ht := (vector_taylor_hasSum hf hR).summable.tendsto_atTop_zero.norm
  simp only [norm_zero] at ht
  have hte := ht.eventually_le_const (show (0:ℝ)<1 by norm_num)
  have hgeom : Summable (fun n=>(r/R)^n) := summable_geometric_of_norm_lt_one (by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr0 hR0.le)]; exact (div_lt_one hR0).2 hrR)
  apply Summable.of_norm_bounded_eventually _ hgeom
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hte] with n hn
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0] at hn
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)),div_pow]
  apply (le_div_iff₀ (pow_pos hR0 _)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg hr0 n)]

def vectorCircleTrace (f : ℂ→E) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    (hf : DifferentiableOn ℂ f unitDisk) : C(CircleOne,E) where
  toFun := fun x=>f (circlePoint r x)
  continuous_toFun := hf.continuousOn.comp_continuous (circlePoint r).continuous
    (fun x=>(mem_unitDisk_iff _).mpr (by rw [norm_circlePoint r hr0]; exact hr1))

def circleMode (n : ℕ) (a : E) : C(CircleOne,E) where
  toFun := fun x=>fourier (n:ℤ) x • a
  continuous_toFun := (fourier (n:ℤ)).continuous.smul continuous_const

def vectorCircleL2Map : C(CircleOne,E) →L[ℂ] MeasureTheory.Lp E 2 (@haarAddCircle 1 _) :=
  ContinuousMap.toLp 2 (@haarAddCircle 1 _) ℂ

lemma vector_circle_inner (f g : C(CircleOne,E)) :
    ⟪vectorCircleL2Map f,vectorCircleL2Map g⟫ =
    ∫ x,⟪f x,g x⟫ ∂(@haarAddCircle 1 _) := by
  rw [MeasureTheory.L2.inner_def]
  have hf := f.coeFn_toLp (p:=2) (𝕜:=ℂ) (@haarAddCircle 1 _)
  have hg := g.coeFn_toLp (p:=2) (𝕜:=ℂ) (@haarAddCircle 1 _)
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  change ⟪(vectorCircleL2Map f) x,(vectorCircleL2Map g) x⟫=_
  unfold vectorCircleL2Map
  rw [hx,hy]

lemma vector_circle_norm_sq (f : C(CircleOne,E)) :
    ‖vectorCircleL2Map f‖^2=∫ x,‖f x‖^2 ∂(@haarAddCircle 1 _) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ),vector_circle_inner]
  have hi : Integrable (fun x=>⟪f x,f x⟫) (@haarAddCircle 1 _) :=
    (f.continuous.inner f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_re hi]
  apply integral_congr_ae (Eventually.of_forall ?_)
  intro x
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow,RCLike.ofReal_re]

lemma mode_inner (n m : ℕ) (a b : E) :
    ⟪vectorCircleL2Map (circleMode n a),vectorCircleL2Map (circleMode m b)⟫ =
      if n=m then ⟪a,b⟫ else 0 := by
  rw [vector_circle_inner]
  have he : ∀ x : CircleOne,⟪circleMode n a x,circleMode m b x⟫=
      (fourier (m:ℤ) x*(starRingEnd ℂ) (fourier (n:ℤ) x))*⟪a,b⟫ := by
    intro x; change ⟪fourier (n:ℤ) x • a,fourier (m:ℤ) x • b⟫=_
    rw [inner_smul_left,inner_smul_right]; ring
  simp_rw [he,integral_mul_const]
  have H := orthonormal_iff_ite.mp (@fourierBasis 1 _).orthonormal (n:ℤ) (m:ℤ)
  rw [← show circleL2Map (fourier (n:ℤ)) = (@fourierBasis 1 _) (n:ℤ) by simp [circleL2Map,coe_fourierBasis],
    ← show circleL2Map (fourier (m:ℤ)) = (@fourierBasis 1 _) (m:ℤ) by simp [circleL2Map,coe_fourierBasis],
    show ⟪circleL2Map (fourier (n:ℤ)),circleL2Map (fourier (m:ℤ))⟫ =
      ∫ x, fourier (m:ℤ) x*(starRingEnd ℂ) (fourier (n:ℤ) x) ∂(@haarAddCircle 1 _) by
      exact ContinuousMap.inner_toLp _ _ _] at H
  rw [H]; split_ifs <;> simp_all

lemma finite_mode_norm_sq (a : ℕ→E) (S : Finset ℕ) :
    ‖∑ n∈S,vectorCircleL2Map (circleMode n (a n))‖^2=∑ n∈S,‖a n‖^2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  simp_rw [sum_inner,inner_sum,mode_inner]
  have he : ∀ n∈S,∑ m∈S,(if n=m then ⟪a n,a m⟫ else 0)=⟪a n,a n⟫ := by
    intro n hn
    rw [sum_eq_single n] <;> simp_all [eq_comm]
  rw [show ∑ n∈S,∑ m∈S,(if n=m then ⟪a n,a m⟫ else 0)=∑ n∈S,⟪a n,a n⟫ from sum_congr rfl he]
  simp [inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,← Complex.ofReal_pow,RCLike.ofReal_re]

def vectorScaledTerm (f : ℂ→E) (r : ℝ) (n : ℕ) : C(CircleOne,E) :=
  circleMode n ((r:ℂ)^n • vectorTaylorCoeff f n)

lemma vectorScaledTerm_hasSum {f : ℂ→E} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    HasSum (vectorScaledTerm f r) (vectorCircleTrace f hr0 hr1 hf) := by
  have hs : Summable (vectorScaledTerm f r) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (vector_taylor_norm_summable hf hr0 hr1)
    intro n
    apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _))).2
    intro x
    change ‖fourier (n:ℤ) x • ((r:ℂ)^n • vectorTaylorCoeff f n)‖≤_
    rw [norm_smul,norm_smul,show ‖fourier (n:ℤ) x‖=1 from Circle.norm_coe _,one_mul,
      norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_comm]
  have H := hs.hasSum
  have he : (∑' n,vectorScaledTerm f r n) = vectorCircleTrace f hr0 hr1 hf := by
    ext x
    have H' := (ContinuousMap.evalCLM ℂ x).hasSum H
    have T := vector_taylor_hasSum hf ((mem_unitDisk_iff (circlePoint r x)).2 (by rw [norm_circlePoint r hr0]; exact hr1))
    apply H'.unique
    refine T.congr_fun ?_
    intro n
    change fourier (n:ℤ) x • ((r:ℂ)^n • vectorTaylorCoeff f n) =
      ((r:ℂ)*fourier 1 x)^n • vectorTaylorCoeff f n
    rw [smul_smul,mul_pow,circle_fourier_pow,mul_comm]
  exact he ▸ H

/-- Full vector-valued Parseval on every interior circle, not a hypothesis. -/
theorem vector_Hardy_circle_energy {f : ℂ→E} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    HasSum (fun n=>‖vectorTaylorCoeff f n‖^2*r^(2*n))
      (‖vectorCircleL2Map (vectorCircleTrace f hr0 hr1 hf)‖^2) := by
  have H := vectorCircleL2Map.hasSum (vectorScaledTerm_hasSum hf hr0 hr1)
  have hL := H.tendsto_sum_nat.norm.pow 2
  have he : ∀ N,‖∑ n∈range N,vectorCircleL2Map (vectorScaledTerm f r n)‖^2 =
      ∑ n∈range N,‖vectorTaylorCoeff f n‖^2*r^(2*n) := by
    intro N
    rw [show ‖∑ n∈range N,vectorCircleL2Map (vectorScaledTerm f r n)‖^2 =
        ∑ n∈range N,‖(r:ℂ)^n • vectorTaylorCoeff f n‖^2 from finite_mode_norm_sq _ _]
    apply sum_congr rfl
    intro n _
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_pow,
      mul_comm,show 2*n=n*2 by omega,pow_mul]
  have hh : Tendsto (fun N=>∑ n∈range N,‖vectorTaylorCoeff f n‖^2*r^(2*n)) atTop
      (𝓝 (‖vectorCircleL2Map (vectorCircleTrace f hr0 hr1 hf)‖^2)) :=
    hL.congr (fun N=>he N)
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n=>mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _)) _).2 hh

def vectorFiniteHardyPolynomial (h : ℕ→E) (m : ℕ) (z : ℂ) : E :=
  ∑ j∈range (m+1),z^j • h j

lemma vectorFiniteHardyPolynomial_diff (h : ℕ→E) (m : ℕ) :
    Differentiable ℂ (vectorFiniteHardyPolynomial h m) :=
  Differentiable.sum (fun j _=>(differentiable_id.pow _).smul (differentiable_const _))

def vectorFiniteHardyEnergy (h : ℕ→E) (m : ℕ) : ℝ := ∑ j∈range (m+1),‖h j‖^2

lemma vectorFiniteHardyPolynomial_trace (h : ℕ→E) (m : ℕ) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    ‖vectorCircleL2Map (vectorCircleTrace (vectorFiniteHardyPolynomial h m) hr0 hr1
      (vectorFiniteHardyPolynomial_diff h m).differentiableOn)‖^2 =
      ∑ j∈range (m+1),‖h j‖^2*r^(2*j) := by
  have he : vectorCircleTrace (vectorFiniteHardyPolynomial h m) hr0 hr1
      (vectorFiniteHardyPolynomial_diff h m).differentiableOn =
        ∑ j∈range (m+1),circleMode j ((r:ℂ)^j • h j) := by
    ext x
    change vectorFiniteHardyPolynomial h m ((r:ℂ)*fourier 1 x)=_
    rw [vectorFiniteHardyPolynomial,ContinuousMap.sum_apply]
    apply sum_congr rfl
    intro j _
    change ((r:ℂ)*fourier 1 x)^j • h j=fourier (j:ℤ) x • ((r:ℂ)^j • h j)
    rw [mul_pow,circle_fourier_pow,smul_smul,mul_comm]
  rw [he,map_sum,finite_mode_norm_sq]
  apply sum_congr rfl
  intro j _
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,mul_pow,
    mul_comm,show 2*j=j*2 by omega,pow_mul]

lemma vectorFiniteHardyPolynomial_at_zero (h : ℕ→E) (m : ℕ) :
    vectorFiniteHardyPolynomial h m 0=h 0 := by
  unfold vectorFiniteHardyPolynomial
  rw [sum_eq_single 0]
  · simp
  · intro j hj hne; simp [zero_pow hne]
  · intro hh; exact False.elim (hh (mem_range.mpr (by omega)))

lemma vectorTaylorCoeff_zero (f : ℂ→E) : vectorTaylorCoeff f 0=f 0 := by simp [vectorTaylorCoeff]

section Multiplication
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem vector_prefix_compression {τ : ℂ→(E→L[ℂ] W)} (hτ : DifferentiableOn ℂ τ unitDisk)
    (h : ℕ→E) (n m : ℕ) {r : ℝ} (hr0 : 0<r) (hr1 : r<1) {A : ℝ}
    (hA : 0≤A) (hgate : ∀ z,‖z‖=r → ‖τ z‖≤A) :
    ∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2 ≤
      (A/r^n)^2*vectorFiniteHardyEnergy h m := by
  let g := vectorFiniteHardyPolynomial h m
  let f := fun z=>τ z (g z)
  have hg : DifferentiableOn ℂ g unitDisk := (vectorFiniteHardyPolynomial_diff h m).differentiableOn
  have hf : DifferentiableOn ℂ f unitDisk := fun z hz=>(hτ z hz).clm_apply (hg z hz)
  have H := vector_Hardy_circle_energy hf hr0.le hr1
  have hb := H.summable.sum_le_tsum (range (n+1)) (fun j _=>mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _))
  rw [H.tsum_eq] at hb
  have hc : ‖vectorCircleL2Map (vectorCircleTrace f hr0.le hr1 hf)‖^2 ≤
      A^2*‖vectorCircleL2Map (vectorCircleTrace g hr0.le hr1 hg)‖^2 := by
    rw [vector_circle_norm_sq,vector_circle_norm_sq,← integral_const_mul]
    apply integral_mono
      (((vectorCircleTrace f hr0.le hr1 hf).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul ((vectorCircleTrace g hr0.le hr1 hg).continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    intro x
    change ‖τ (circlePoint r x) (g (circlePoint r x))‖^2≤A^2*‖g (circlePoint r x)‖^2
    have H := (τ (circlePoint r x)).le_of_opNorm_le (hgate _ (norm_circlePoint r hr0.le x)) (g (circlePoint r x))
    rw [← mul_pow]; nlinarith [norm_nonneg (τ (circlePoint r x) (g (circlePoint r x))),
      mul_nonneg hA (norm_nonneg (g (circlePoint r x)))]
  have hnorm := vectorFiniteHardyPolynomial_trace h m hr0.le hr1
  have h1 : ‖vectorCircleL2Map (vectorCircleTrace g hr0.le hr1 hg)‖^2≤vectorFiniteHardyEnergy h m := by
    rw [hnorm]
    exact sum_le_sum (fun j _=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0.le hr1.le))
  have h2 : ∑ j∈range (n+1),‖vectorTaylorCoeff f j‖^2*r^(2*n) ≤
      ∑ j∈range (n+1),‖vectorTaylorCoeff f j‖^2*r^(2*j) :=
    sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0.le hr1.le (by have := mem_range.mp hj; omega)) (sq_nonneg _))
  rw [← sum_mul] at h2
  have h3 := h2.trans (hb.trans (hc.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg A))))
  rw [div_pow,← pow_mul,show n*2=2*n by omega,div_mul_eq_mul_div]
  exact (le_div_iff₀ (pow_pos hr0 _)).mpr h3

/-- All polynomial inputs and all finite output prefixes for an operator
multiplier of uniform norm at most one, derived by actual circle trace and
r↑1 rather than assuming a Hardy multiplier operator. -/
theorem vector_contractive_prefix_energy {τ : ℂ→(E→L[ℂ] W)}
    (hτ : DifferentiableOn ℂ τ unitDisk) (ht : ∀ z∈unitDisk,‖τ z‖≤1)
    (h : ℕ→E) (n m : ℕ) :
    ∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2 ≤
      vectorFiniteHardyEnergy h m := by
  let Y := ∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2
  let e := vectorFiniteHardyEnergy h m
  have hY : ∀ r : ℝ,0 < r → r < 1 → Y*r^(2*n)≤e := by
    intro r hr0 hr1
    have H := vector_prefix_compression hτ h n m hr0 hr1 (show (0:ℝ)≤1 by norm_num)
      (fun z hz=>ht _ ((mem_unitDisk_iff _).2 (hz ▸ hr1)))
    change Y≤(1/r^n)^2*e at H
    rw [div_pow,one_pow,← pow_mul,show n*2=2*n by omega,div_mul_eq_mul_div,one_mul] at H
    exact (le_div_iff₀ (pow_pos hr0 _)).mp H
  let r : ℕ→ℝ := fun k=>1-(1/2:ℝ)^(k+1)
  have hr : Tendsto r atTop (𝓝 1) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa [r,Function.comp_def] using tendsto_const_nhds.sub hh
  have hP : Continuous (fun x:ℝ=>Y*x^(2*n)) := by fun_prop
  have hlim := hP.continuousAt.tendsto.comp hr
  have hB := le_of_tendsto hlim (Eventually.of_forall (fun k=>hY (r k)
    (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))) (sub_lt_self _ (pow_pos (by norm_num) _))))
  simpa using hB

end Multiplication

end
end R427
