import R256.ActualLuxPathTriangle

/-! Direct Hilbert Gundy stopping sets for arbitrary integrable terminal
input and finite horizon. Before a true crossing the conditional norm
is bounded; the crossing layers are disjoint and are measured at the
actual crossed filtration level. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyGood (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) : Set Ω :=
  {x|∀ j≤k,μ[fun x=>‖f x‖|filt j] x≤a}

def gundyCross (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) : Set Ω :=
  gundyGood μ filt f a k\gundyGood μ filt f a (k+1)

theorem gundyGood_measurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) :
    MeasurableSet[filt k] (gundyGood μ filt f a k) := by
  have he : gundyGood μ filt f a k=⋂ j:Fin (k+1),{x|μ[fun x=>‖f x‖|filt j.val] x≤a} := by
    ext x
    simp only [gundyGood,mem_setOf_eq,mem_iInter]
    exact ⟨fun h j=>h j.val (Nat.le_of_lt_succ j.isLt),fun h j hj=>h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  rw [he]
  letI : MeasurableSpace Ω := filt k
  exact MeasurableSet.iInter (fun j=>measurableSet_le
    ((stronglyMeasurable_condExp (μ:=μ) (m:=filt j.val) (f:=fun x=>‖f x‖)).mono
      (filt.mono (Nat.le_of_lt_succ j.isLt))).measurable measurable_const)

theorem gundyGood_antitone (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) :
    Antitone (gundyGood μ filt f a) :=
  fun i j hij x hx n hn=>hx n (hn.trans hij)

theorem gundyCross_measurable (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) (k : ℕ) :
    MeasurableSet[filt (k+1)] (gundyCross μ filt f a k) :=
  ((filt.mono (Nat.le_succ k)) _ (gundyGood_measurable μ filt f a k)).diff
      (gundyGood_measurable μ filt f a (k+1))

theorem gundyCross_pairwiseDisjoint (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ) :
    Pairwise (Function.onFun Disjoint (gundyCross μ filt f a)) := by
  intro i j hij
  rw [Function.onFun,Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with H|H
  · exact hi.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt H) hj.1)
  · exact hj.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt H) hi.1)

theorem gundyCross_subset_bad (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a : ℝ)
    {N k : ℕ} (hk : k<N) :
    gundyCross μ filt f a k⊆(gundyGood μ filt f a N)ᶜ := by
  intro x hx hb
  exact hx.2 (gundyGood_antitone μ filt f a (Nat.succ_le_of_lt hk) hb)

theorem gundyBad_weak (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    μ (gundyGood μ filt f a N)ᶜ≤ENNReal.ofReal ((∫ x,‖f x‖ ∂μ)/a) := by
  have he : (gundyGood μ filt f a N)ᶜ={x|∃ j≤N,a<μ[fun x=>‖f x‖|filt j] x} := by
    ext x
    simp [gundyGood,not_forall,not_le]
  rw [he]
  exact actual_doob_condExp_weak μ filt _ hf.norm (fun _=>norm_nonneg _) N ha

theorem gundyBad_real_measure (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    a*(μ (gundyGood μ filt f a N)ᶜ).toReal≤∫ x,‖f x‖ ∂μ := by
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gundyBad_weak μ filt f hf ha N)
  have hI : 0≤∫ x,‖f x‖ ∂μ := integral_nonneg (fun _=>norm_nonneg _)
  rw [ENNReal.toReal_ofReal (div_nonneg hI ha.le)] at H
  rw [mul_comm]
  exact (le_div_iff₀ ha).1 H

/-- All genuine first-crossing increments, summed over the disjoint
actual crossing layers, have L1 budget at most twice the terminal mass. -/
theorem gundyCross_jump_budget (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0<a) (N:ℕ) :
    (∑ k ∈ Finset.range N,∫ x in gundyCross μ filt f a k,
        ‖μ[f|filt (k+1)] x-μ[f|filt k] x‖ ∂μ)≤2*∫ x,‖f x‖ ∂μ := by
  let A := gundyGood μ filt f a
  let D := gundyCross μ filt f a
  let F := fun n=>μ[fun x=>‖f x‖|filt n]
  let M := fun n=>μ[f|filt n]
  have hD (k:ℕ) : MeasurableSet (D k) := (filt.le (k+1)) _ (gundyCross_measurable μ filt f a k)
  have hM (k:ℕ) := actual_hilbert_condExp_norm_le (E:=H) μ (filt.le k) f hf
  have hI (k:ℕ) : Integrable (M k) μ := integrable_condExp
  have hFi (k:ℕ) : Integrable (F k) μ := integrable_condExp
  have hb (k:ℕ) : (∫ x in D k,‖M (k+1) x-M k x‖ ∂μ)≤
      (∫ x in D k,‖f x‖ ∂μ)+a*(μ (D k)).toReal := by
    have hdom : ∀ᵐ x ∂μ.restrict (D k),‖M (k+1) x-M k x‖≤F (k+1) x+a := by
      filter_upwards [ae_restrict_of_ae (hM (k+1)),ae_restrict_of_ae (hM k),ae_restrict_mem (μ:=μ) (hD k)]
        with x h1 h2 hx
      exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans (hx.1 k le_rfl)))
    calc
      _ ≤ ∫ x in D k,F (k+1) x+a ∂μ :=
        integral_mono_ae ((hI (k+1)).sub (hI k)).norm.integrableOn ((hFi (k+1)).add (integrable_const a)).integrableOn hdom
      _ = _ := by
        rw [integral_add (hFi (k+1)).integrableOn integrableOn_const,
          setIntegral_condExp (filt.le (k+1)) hf.norm (gundyCross_measurable μ filt f a k),setIntegral_const]
        simp [measureReal_def,smul_eq_mul,mul_comm,D]
  let U := ⋃ k : Fin N,D k.val
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun k=>hD k.val)
  have hd : Pairwise (Function.onFun Disjoint (fun k:Fin N=>D k.val)) :=
    fun i j h=>gundyCross_pairwiseDisjoint μ filt f a (fun H=>h (Fin.ext H))
  have hUb : U⊆(A N)ᶜ := iUnion_subset (fun k=>gundyCross_subset_bad μ filt f a k.isLt)
  have hs1 : (∑ k ∈ Finset.range N,∫ x in D k,‖f x‖ ∂μ)≤∫ x,‖f x‖ ∂μ := by
    rw [←Fin.sum_univ_eq_sum_range (fun k=>∫ x in D k,‖f x‖ ∂μ) N]
    rw [←tsum_fintype,←integral_iUnion (fun k:Fin N=>hD k.val) hd hf.norm.integrableOn,show (⋃ k:Fin N,D k.val)=U from rfl]
    exact setIntegral_le_integral hf.norm (Eventually.of_forall (fun x=>norm_nonneg _))
  have hs2 : (∑ k ∈ Finset.range N,a*(μ (D k)).toReal)≤∫ x,‖f x‖ ∂μ := by
    rw [←Finset.mul_sum,←Fin.sum_univ_eq_sum_range (fun k=>(μ (D k)).toReal) N,
      ←ENNReal.toReal_sum (fun k _=>measure_ne_top μ _),←tsum_fintype,←measure_iUnion hd (fun k=>hD k.val)]
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hUb)) ha.le).trans
      (gundyBad_real_measure μ filt f hf ha N)
  calc
    _ ≤ ∑ k ∈ Finset.range N,((∫ x in D k,‖f x‖ ∂μ)+a*(μ (D k)).toReal) := Finset.sum_le_sum (fun k _=>hb k)
    _ ≤ _ := by rw [Finset.sum_add_distrib,two_mul]; exact add_le_add hs1 hs2

end
end R256.Actual
