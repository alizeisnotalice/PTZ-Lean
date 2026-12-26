import R256.ActualConditionalInner

/-! Genuine Gundy corrected good increments on the original
conditionally expected martingale. All bounds are actual integrals. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyDiff (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) : Ω→H :=
  fun x=>μ[f|filt (k+1)] x-μ[f|filt k] x

def gundyClipped (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  (gundyGood μ filt f a (k+1)).indicator (gundyDiff μ filt f k)

def gundyComp (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  μ[gundyClipped μ filt f a k|filt k]

def gundyGoodInc (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) : Ω→H :=
  fun x=>gundyClipped μ filt f a k x-gundyComp μ filt f a k x

theorem gundyDiff_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) :
    Integrable (gundyDiff μ filt f k) μ := integrable_condExp.sub integrable_condExp

theorem gundyDiff_condExp_zero (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0) (f : Ω→H) (k:ℕ) :
    μ[gundyDiff μ filt f k|filt k]=ᵐ[μ] 0 := by
  unfold gundyDiff
  refine (condExp_sub integrable_condExp integrable_condExp _).trans ?_
  filter_upwards [condExp_condExp_of_le (μ:=μ) (f:=f) (filt.mono (Nat.le_succ k)) (filt.le (k+1)),
    condExp_condExp_of_le (μ:=μ) (f:=f) (le_rfl : filt k≤filt k) (filt.le k)] with x hx hy
  simp [hx,hy]

theorem gundyClipped_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    Integrable (gundyClipped μ filt f a k) μ := (gundyDiff_integrable μ filt f k).indicator
      ((filt.le (k+1)) _ (gundyGood_measurable μ filt f a (k+1)))

theorem gundyClipped_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt (k+1)] (gundyClipped μ filt f a k) := by
  exact (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (filt.mono (Nat.le_succ k)))).indicator
    (gundyGood_measurable μ filt f a (k+1))

theorem gundyClipped_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyClipped μ filt f a k x‖≤2*a := by
  filter_upwards [actual_hilbert_condExp_norm_le μ (filt.le (k+1)) f hf,
    actual_hilbert_condExp_norm_le μ (filt.le k) f hf] with x h1 h2
  by_cases hx : x∈gundyGood μ filt f a (k+1)
  · rw [gundyClipped,indicator_of_mem hx]
    exact (norm_sub_le _ _).trans (by linarith [h1.trans (hx (k+1) le_rfl),h2.trans (hx k (Nat.le_succ k))])
  · rw [gundyClipped,indicator_of_notMem hx,norm_zero]
    positivity

theorem gundyComp_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyComp μ filt f a k x‖≤2*a := by
  have hi := gundyClipped_integrable μ filt f a k
  have h1 := actual_hilbert_condExp_norm_le μ (filt.le k) _ hi
  have h2 := condExp_mono (m:=filt k) hi.norm (integrable_const (2*a)) (gundyClipped_ae_bdd μ filt f hf ha k)
  rw [condExp_const (filt.le k)] at h2
  filter_upwards [h1,h2] with x hx hy using hx.trans hy

theorem gundyGoodInc_condExp_zero (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    μ[gundyGoodInc μ filt f a k|filt k]=ᵐ[μ] 0 := by
  unfold gundyGoodInc gundyComp
  refine (condExp_sub (gundyClipped_integrable μ filt f a k) integrable_condExp _).trans ?_
  filter_upwards [condExp_condExp_of_le (μ:=μ) (f:=gundyClipped μ filt f a k) (le_rfl : filt k≤filt k) (filt.le k)] with x hx
  simp [hx]

theorem gundyGoodInc_integrable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (k:ℕ) :
    Integrable (gundyGoodInc μ filt f a k) μ :=
  (gundyClipped_integrable μ filt f a k).sub integrable_condExp

theorem gundyGoodInc_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    StronglyMeasurable[filt (k+1)] (gundyGoodInc μ filt f a k) :=
  (gundyClipped_stronglyMeasurable μ filt f a k).sub (stronglyMeasurable_condExp.mono (filt.mono (Nat.le_succ k)))

theorem gundyGoodInc_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (k:ℕ) :
    ∀ᵐ x ∂μ,‖gundyGoodInc μ filt f a k x‖≤4*a := by
  filter_upwards [gundyClipped_ae_bdd μ filt f hf ha k,gundyComp_ae_bdd μ filt f hf ha k] with x hx hy
  exact (norm_sub_le _ _).trans (by linarith)

theorem gundyComp_eq_neg_cross (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (k:ℕ) :
    gundyComp μ filt f a k=ᵐ[μ]
      fun x=>-(μ[(gundyCross μ filt f a k).indicator (gundyDiff μ filt f k)|filt k] x) := by
  let A := gundyGood μ filt f a
  let d := gundyDiff μ filt f k
  let b := A k
  let D := gundyCross μ filt f a k
  have hD : MeasurableSet D := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hsum : b.indicator d=gundyClipped μ filt f a k+D.indicator d := by
    funext x
    by_cases h1 : x∈b
    · by_cases h2 : x∈A (k+1)
      · have hD' : x∉D := fun hx=>hx.2 h2
        simp [gundyClipped,h1,h2,hD',b,A,d]
      · have hD' : x∈D := ⟨h1,h2⟩
        simp [gundyClipped,h1,h2,hD',b,A,d]
    · have h2 : x∉A (k+1) := fun hx=>h1 (gundyGood_antitone μ filt f a (Nat.le_succ k) hx)
      have hD' : x∉D := fun hx=>h1 hx.1
      simp [gundyClipped,h1,h2,hD',b,A,d]
  have H := condExp_indicator (μ:=μ) (gundyDiff_integrable μ filt f k) (gundyGood_measurable μ filt f a k)
  change μ[b.indicator d|filt k]=ᵐ[μ] b.indicator μ[d|filt k] at H
  rw [hsum] at H
  have H' := condExp_add (gundyClipped_integrable μ filt f a k) ((gundyDiff_integrable μ filt f k).indicator hD) (filt k)
  filter_upwards [H.symm.trans H',gundyDiff_condExp_zero μ filt f k] with x hx hy
  change μ[d|filt k] x=0 at hy
  have hzero : b.indicator μ[d|filt k] x=0 := by by_cases hb : x∈b <;> simp [hb,hy]
  rw [hzero] at hx
  change 0=gundyComp μ filt f a k x+μ[D.indicator d|filt k] x at hx
  exact eq_neg_of_add_eq_zero_left hx.symm

theorem gundyComp_L1_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x,‖gundyComp μ filt f a k x‖ ∂μ)≤2*∫ x,‖f x‖ ∂μ := by
  have H (k:ℕ) : (∫ x,‖gundyComp μ filt f a k x‖ ∂μ)≤
      ∫ x in gundyCross μ filt f a k,‖gundyDiff μ filt f k x‖ ∂μ := by
    let D := gundyCross μ filt f a k
    let d := gundyDiff μ filt f k
    have hD := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
    have hi := (gundyDiff_integrable μ filt f k).indicator hD
    have h1 := actual_hilbert_condExp_norm_le μ (filt.le k) _ hi
    have h2 := gundyComp_eq_neg_cross μ filt f a k
    calc
      _ = ∫ x,‖μ[D.indicator d|filt k] x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [h2] with x hx
        rw [hx,norm_neg]
      _ ≤ ∫ x,μ[fun x=>‖D.indicator d x‖|filt k] x ∂μ := integral_mono_ae integrable_condExp.norm integrable_condExp h1
      _ = _ := by
        rw [integral_condExp (filt.le k)]
        simp_rw [norm_indicator_eq_indicator_norm]
        rw [integral_indicator hD]
  exact (Finset.sum_le_sum (fun k _=>H k)).trans (gundyCross_jump_budget μ filt f hf ha N)

end
end R256.Actual
