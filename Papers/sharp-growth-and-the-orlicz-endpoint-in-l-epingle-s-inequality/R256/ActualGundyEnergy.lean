import R256.ActualGundyIncrements

/-! Genuine discrete Gundy good-increment quadratic energy. Uses the
actual adapted bounded inner test and an exact pathwise energy ledger.
No quadratic-variation or continuous stochastic calculus is assumed. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

theorem actual_sq_integrable_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω→H)
    (hv : AEStronglyMeasurable v μ) {a:ℝ} (hB : ∀ᵐ x ∂μ,‖v x‖≤a) :
    Integrable (fun x=>‖v x‖^2) μ := by
  apply (integrable_const (a^2)).mono' (hv.norm.pow 2)
  filter_upwards [hB] with x hx
  change ‖‖v x‖^2‖≤a^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (v x)]

def gundyBoundedValue (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  (gundyGood μ filt f a k).indicator (μ[f|filt k])

theorem gundyBoundedValue_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt k] (gundyBoundedValue μ filt f a k) :=
  stronglyMeasurable_condExp.indicator (gundyGood_measurable μ filt f a k)

theorem gundyBoundedValue_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyBoundedValue μ filt f a k x‖≤a := by
  filter_upwards [actual_hilbert_condExp_norm_le μ (filt.le k) f hf] with x hx
  by_cases H : x∈gundyGood μ filt f a k
  · rw [gundyBoundedValue,indicator_of_mem H]
    exact hx.trans (H k le_rfl)
  · simp [gundyBoundedValue,H,ha]

theorem gundyClipped_energy_step (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    (∫ x,‖gundyClipped μ filt f a k x‖^2 ∂μ)≤
      (∫ x,‖gundyBoundedValue μ filt f a (k+1) x‖^2 ∂μ)-
      (∫ x,‖gundyBoundedValue μ filt f a k x‖^2 ∂μ)
      +a^2*(μ (gundyCross μ filt f a k)).toReal
      +2*a*(∫ x in gundyCross μ filt f a k,‖gundyDiff μ filt f k x‖ ∂μ) := by
  let A := gundyGood μ filt f a
  let D := gundyCross μ filt f a k
  let M := fun t=>μ[f|filt t]
  let d := gundyDiff μ filt f k
  let P := fun t x=>‖gundyBoundedValue μ filt f a t x‖^2
  let v := gundyBoundedValue μ filt f a k
  let z := gundyClipped μ filt f a k
  have hD : MeasurableSet D := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hpi (t:ℕ) : Integrable (P t) μ := actual_sq_integrable_bdd μ _
    ((gundyBoundedValue_stronglyMeasurable μ filt f a t).mono (filt.le t)).aestronglyMeasurable
    (gundyBoundedValue_ae_bdd μ filt f hf ha t)
  have hzi : Integrable (fun x=>‖z x‖^2) μ := actual_sq_integrable_bdd μ _
    ((gundyClipped_stronglyMeasurable μ filt f a k).mono (filt.le (k+1))).aestronglyMeasurable
    (gundyClipped_ae_bdd μ filt f hf ha k)
  have hdi : Integrable d μ := gundyDiff_integrable μ filt f k
  have hvi := (gundyBoundedValue_stronglyMeasurable μ filt f a k)
  have hvb := gundyBoundedValue_ae_bdd μ filt f hf ha k
  have hinneri := actual_inner_integrable_bdd μ v d (hvi.mono (filt.le k)).aestronglyMeasurable hdi hvb
  have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) v d hvi hdi ha hvb
  have hinner0 : (∫ x,⟪v x,d x⟫_ℝ ∂μ)=0 := by
    rw [←hinner]
    have H := gundyDiff_condExp_zero μ filt f k
    rw [←integral_zero Ω (μ:=μ) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [H] with x hx
    change μ[d|filt k] x=0 at hx
    rw [hx,inner_zero_right]
  have hpoint : ∀ᵐ x ∂μ,‖z x‖^2≤P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x-2*⟪v x,d x⟫_ℝ := by
    filter_upwards [hvb] with x hvx
    by_cases H1 : x∈A k
    · by_cases H2 : x∈A (k+1)
      · have HD : x∉D := fun h=>h.2 H2
        simp only [z,gundyClipped,show x∈gundyGood μ filt f a (k+1) from H2,indicator_of_mem,
          P,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1,
          indicator_of_notMem HD,v,indicator_of_mem]
        change ‖d x‖^2≤‖M (k+1) x‖^2-‖M k x‖^2+0-2*⟪M k x,d x⟫_ℝ
        have He : M (k+1) x=M k x+d x := by dsimp [M,d,gundyDiff]; abel
        nth_rewrite 1 [He]
        rw [norm_add_sq_real]
        linarith
      · have HD : x∈D := ⟨H1,H2⟩
        have hM : ‖M k x‖≤a := by simpa [v,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1] using hvx
        have H := (real_inner_le_norm (M k x) (d x)).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
        simp only [z,gundyClipped,indicator_of_notMem (show x∉gundyGood μ filt f a (k+1) from H2),
          P,gundyBoundedValue,show x∈gundyGood μ filt f a k from H1,indicator_of_mem HD,indicator_of_mem,
          v,indicator_of_mem,norm_zero]
        change (0:ℝ)^2≤0^2-‖M k x‖^2+(a^2+2*a*‖d x‖)-2*⟪M k x,d x⟫_ℝ
        nlinarith [norm_nonneg (M k x)]
    · have H2 : x∉A (k+1) := fun hx=>H1 (gundyGood_antitone μ filt f a (Nat.le_succ k) hx)
      have HD : x∉D := fun hx=>H1 hx.1
      simp [z,P,v,gundyClipped,gundyBoundedValue,show x∉gundyGood μ filt f a (k+1) from H2,
        show x∉gundyGood μ filt f a k from H1,HD,inner_zero_left]
  have hrighti : Integrable (fun x=>P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x-2*⟪v x,d x⟫_ℝ) μ :=
    (((hpi (k+1)).sub (hpi k)).add
      (((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD)).sub
      (hinneri.const_mul 2)
  have HH := integral_mono_ae hzi hrighti hpoint
  have hDint : Integrable (D.indicator (fun x=>a^2+2*a*‖d x‖)) μ :=
    ((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD
  rw [integral_sub (f:=fun x=>P (k+1) x-P k x+D.indicator (fun x=>a^2+2*a*‖d x‖) x)
        (g:=fun x=>2*⟪v x,d x⟫_ℝ) (((hpi (k+1)).sub (hpi k)).add (((integrable_const (a^2)).add (hdi.norm.const_mul (2*a))).indicator hD))
      (hinneri.const_mul 2),
    integral_add (f:=fun x=>P (k+1) x-P k x) ((hpi (k+1)).sub (hpi k)) hDint,
    integral_sub (hpi (k+1)) (hpi k),integral_indicator hD,integral_const_mul,hinner0,mul_zero,sub_zero,
    integral_add (μ:=μ.restrict D) (integrable_const (a^2)) (hdi.norm.const_mul (2*a)).integrableOn,
    integral_const_mul,setIntegral_const] at HH
  simpa [measureReal_def,smul_eq_mul,mul_comm,add_assoc] using HH

theorem gundyComp_corrected_energy (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    (∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤∫ x,‖gundyClipped μ filt f a k x‖^2 ∂μ := by
  let u := gundyClipped μ filt f a k
  let v := gundyComp μ filt f a k
  have hu := gundyClipped_integrable μ filt f a k
  have hv : Integrable v μ := integrable_condExp
  have hub := gundyClipped_ae_bdd μ filt f hf ha k
  have hvb := gundyComp_ae_bdd μ filt f hf ha k
  have hvm : StronglyMeasurable[filt k] v := stronglyMeasurable_condExp
  have hinneri := actual_inner_integrable_bdd μ v u (hvm.mono (filt.le k)).aestronglyMeasurable hu hvb
  have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) v u hvm hu (by positivity : 0≤2*a) hvb
  have H : (∫ x,⟪u x,v x⟫_ℝ ∂μ)=∫ x,‖v x‖^2 ∂μ := by
    calc
      _ = ∫ x,⟪v x,u x⟫_ℝ ∂μ := integral_congr_ae (Eventually.of_forall (fun x=>real_inner_comm _ _))
      _ = ∫ x,⟪v x,μ[u|filt k] x⟫_ℝ ∂μ := hinner.symm
      _ = _ := integral_congr_ae (Eventually.of_forall (fun x=>real_inner_self_eq_norm_sq _))
  have hui := actual_sq_integrable_bdd μ _ hu.aestronglyMeasurable hub
  have hvi := actual_sq_integrable_bdd μ _ hv.aestronglyMeasurable hvb
  change (∫ x,‖u x-v x‖^2 ∂μ)≤_
  simp_rw [norm_sub_sq_real]
  have hii : Integrable (fun x=>⟪u x,v x⟫_ℝ) μ := by simpa [real_inner_comm] using hinneri
  rw [integral_add (f:=fun x=>‖u x‖^2-2*⟪u x,v x⟫_ℝ) (hui.sub (hii.const_mul 2)) hvi,
    integral_sub (f:=fun x=>‖u x‖^2) (g:=fun x=>2*⟪u x,v x⟫_ℝ) hui (hii.const_mul 2),
    integral_const_mul,H]
  have hnon : 0≤∫ x,‖v x‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  nlinarith

/-- Sum of true corrected good-increment energies, with terminal
conditional norm and crossing measures paid once. -/
theorem actual_gundy_good_energy (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤6*a*∫ x,‖f x‖ ∂μ := by
  let D := gundyCross μ filt f a
  let A := gundyGood μ filt f a
  let P := fun t=>∫ x,‖gundyBoundedValue μ filt f a t x‖^2 ∂μ
  let I := ∫ x,‖f x‖ ∂μ
  let J := fun k=>∫ x in D k,‖gundyDiff μ filt f k x‖ ∂μ
  have hI : 0≤I := integral_nonneg (fun _=>norm_nonneg _)
  have hD (k:ℕ) : MeasurableSet (D k) := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  let U := ⋃ k:Fin N,D k.val
  have hd : Pairwise (Function.onFun Disjoint (fun k:Fin N=>D k.val)) :=
    fun i j h=>gundyCross_pairwiseDisjoint μ filt f a (fun H=>h (Fin.ext H))
  have hUb : U⊆(A N)ᶜ := iUnion_subset (fun k=>gundyCross_subset_bad μ filt f a k.isLt)
  have hdmeas : a*(∑ k ∈ Finset.range N,(μ (D k)).toReal)≤I := by
    rw [←Fin.sum_univ_eq_sum_range (fun k=>(μ (D k)).toReal) N,
      ←ENNReal.toReal_sum (fun k _=>measure_ne_top μ _),←tsum_fintype,←measure_iUnion hd (fun k=>hD k.val)]
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hUb)) ha.le).trans
      (gundyBad_real_measure μ filt f hf ha N)
  have hJ := gundyCross_jump_budget μ filt f hf ha N
  change (∑ k ∈ Finset.range N,J k)≤2*I at hJ
  have hP (t:ℕ) : P t≤a*I := by
    have hpi := actual_sq_integrable_bdd μ _
      ((gundyBoundedValue_stronglyMeasurable μ filt f a t).mono (filt.le t)).aestronglyMeasurable
      (gundyBoundedValue_ae_bdd μ filt f hf ha.le t)
    have hv := gundyBoundedValue_ae_bdd μ filt f hf ha.le t
    have H := actual_hilbert_condExp_norm_le μ (filt.le t) f hf
    have H0 := condExp_nonneg (μ:=μ) (m:=filt t) (Eventually.of_forall (fun x=>norm_nonneg (f x)))
    have hpoint : ∀ᵐ x ∂μ,‖gundyBoundedValue μ filt f a t x‖^2≤a*μ[fun x=>‖f x‖|filt t] x := by
      filter_upwards [hv,H,H0] with x hx hy hz
      by_cases h : x∈A t
      · change x∈gundyGood μ filt f a t at h
        rw [gundyBoundedValue,indicator_of_mem h] at hx ⊢
        rw [pow_two]; exact mul_le_mul hx hy (norm_nonneg _) ha.le
      · change x∉gundyGood μ filt f a t at h
        rw [gundyBoundedValue,indicator_of_notMem h,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
        exact mul_nonneg ha.le hz
    have H' := integral_mono_ae hpi (integrable_condExp.const_mul a) hpoint
    rw [integral_const_mul,integral_condExp (filt.le t)] at H'
    exact H'
  have hP0 : 0≤P 0 := integral_nonneg (fun _=>sq_nonneg _)
  have htelAux (q:ℕ) : (∑ k ∈ Finset.range q,(P (k+1)-P k))=P q-P 0 := by
    induction q with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  have htel := htelAux N
  have hstep (k:ℕ) : (∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ)≤
      P (k+1)-P k + a^2*(μ (D k)).toReal + 2*a*J k :=
    (gundyComp_corrected_energy μ filt f hf ha.le k).trans (gundyClipped_energy_step μ filt f hf ha.le k)
  calc
    _ ≤ ∑ k ∈ Finset.range N,(P (k+1)-P k+a^2*(μ (D k)).toReal+2*a*J k) := Finset.sum_le_sum (fun k _=>hstep k)
    _ = P N-P 0 + a^2*(∑ k ∈ Finset.range N,(μ (D k)).toReal)+2*a*(∑ k ∈ Finset.range N,J k) := by
      simp_rw [Finset.sum_add_distrib]
      rw [htel,←Finset.mul_sum,←Finset.mul_sum]
    _ ≤ a*I+a*(a*(∑ k ∈ Finset.range N,(μ (D k)).toReal))+2*a*(∑ k ∈ Finset.range N,J k) := by
      rw [←mul_assoc a a,←pow_two]
      linarith [hP N]
    _ ≤ _ := by
      rw [show 6*a*(∫ x,‖f x‖ ∂μ)=a*I+a*I+2*a*(2*I) by dsimp [I]; ring]
      exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hdmeas ha.le) _) (mul_le_mul_of_nonneg_left hJ (by positivity))

end
end R256.Actual
