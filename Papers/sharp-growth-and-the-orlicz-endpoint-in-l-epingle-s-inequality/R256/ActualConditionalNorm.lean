import R256.ActualLocalSparseWeak
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Genuine conditional-expectation norm comparison for separable real
Hilbert-valued Bochner integrable inputs, and the actual zero-persistence
rule. The scalar inequalities are taken simultaneously on countably many
directions, then extended by closedness, not by a sample-dependent
exceptional set. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} {m m0 : MeasurableSpace Ω}
variable {H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']

theorem actual_condExp_clm (μ : @Measure Ω m0) [IsFiniteMeasure μ] (hm : m ≤ m0)
    (f : Ω→H) (hf : Integrable f μ) (L : H→L[ℝ] H') :
    (fun ω=>L (μ[f|m] ω))=ᵐ[μ] μ[fun ω=>L (f ω)|m] := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hf)
  · intro s hs hfin
    exact (L.integrable_comp integrable_condExp).integrableOn
  · intro s hs hfin
    rw [L.integral_comp_comm integrable_condExp.integrableOn,
      L.integral_comp_comm hf.integrableOn,setIntegral_condExp hm hf hs]
  · exact (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable

theorem actual_hilbert_condExp_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (hm : m ≤ m0)
    (f : Ω→E) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ,‖μ[f|m] ω‖≤μ[fun ω=>‖f ω‖|m] ω := by
  let u := denseSeq E
  have hdir (k : ℕ) : ∀ᵐ ω ∂μ,⟪u k,μ[f|m] ω⟫_ℝ≤‖u k‖*μ[fun ω=>‖f ω‖|m] ω := by
    let L : E →L[ℝ] ℝ := innerSL ℝ (u k)
    have h1 := actual_condExp_clm μ hm f hf L
    have h2 := condExp_mono (m:=m) (L.integrable_comp hf)
      (hf.norm.const_mul ‖u k‖) (Eventually.of_forall (fun ω=>real_inner_le_norm (u k) (f ω)))
    have h3 := condExp_smul (μ:=μ) ‖u k‖ (fun ω=>‖f ω‖) m
    filter_upwards [h1,h2,h3] with ω H1 H2 H3
    exact H1.trans_le (H2.trans_eq H3)
  filter_upwards [ae_all_iff.mpr hdir,condExp_nonneg (μ:=μ) (m:=m) (Eventually.of_forall (fun ω=>norm_nonneg (f ω)))] with ω hω hpos
  have hh : ∀ v:E,⟪v,μ[f|m] ω⟫_ℝ≤‖v‖*μ[fun ω=>‖f ω‖|m] ω := by
    intro v
    refine (denseRange_denseSeq E).induction_on (p:=fun v=>⟪v,μ[f|m] ω⟫_ℝ≤‖v‖*μ[fun ω=>‖f ω‖|m] ω) v ?_ ?_
    · exact isClosed_le (continuous_inner.comp (continuous_id.prodMk continuous_const))
        (continuous_norm.mul continuous_const)
    · exact hω
  have H0 := hh (μ[f|m] ω)
  rw [real_inner_self_eq_norm_sq] at H0
  by_cases h : ‖μ[f|m] ω‖=0
  · rwa [h]
  · exact le_of_not_gt (fun H1=>by nlinarith [mul_lt_mul_of_pos_left H1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))])

/-- On the true zero event of the conditional norm, every subsequent
conditional norm vanishes almost everywhere. -/
theorem actual_condExp_norm_zero_future (μ : @Measure Ω m0) [IsFiniteMeasure μ]
    (filt : Filtration ℕ m0) (f : Ω→H) (hf : Integrable f μ) (s n : ℕ) (hsn : s≤n) :
    ∀ᵐ ω ∂μ,μ[fun ω=>‖f ω‖|filt s] ω=0→μ[fun ω=>‖f ω‖|filt n] ω=0 := by
  let F := fun k=>μ[fun ω=>‖f ω‖|filt k]
  let D := {ω|F s ω=0}
  have hD : MeasurableSet[filt s] D := stronglyMeasurable_condExp.measurable (measurableSet_singleton (0:ℝ))
  have hDm : MeasurableSet D := (filt.le s) _ hD
  have hInt : (∫ x in D,‖f x‖ ∂μ)=0 := by
    rw [←setIntegral_condExp (filt.le s) hf.norm hD]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact hx
  have hzero : (fun ω=>‖f ω‖)=ᵐ[μ.restrict D] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun ω=>norm_nonneg (f ω))) hf.norm.integrableOn).mp hInt
  have hE := condExp_ae_eq_restrict_zero ((filt.mono hsn) _ hD) hzero
  exact (ae_restrict_iff' hDm).1 hE

/-- W2/W5 on the actual conditional-expectation process: all the
norm/zero-persistence hypotheses of the deterministic proof are derived,
not supplied. -/
theorem actual_sparseDomination_condExp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→E) (hf : Integrable f μ) {K : ℝ} (hK : 1≤K) (N : ℕ) :
    ∀ᵐ ω ∂μ,discreteIntervalLux orliczPsi (fun n=>μ[f|filt n] ω) 0 N≤
      ENNReal.ofReal ((2*K+1)*sparseNodeMass (fun n=>μ[f|filt n] ω)
      (fun n=>μ[fun x=>‖f x‖|filt n] ω) K N) := by
  have hnn (n : ℕ) : ∀ᵐ ω ∂μ,0≤μ[fun x=>‖f x‖|filt n] ω :=
    condExp_nonneg (Eventually.of_forall (fun x=>norm_nonneg (f x)))
  have hnorm (n : ℕ) := actual_hilbert_condExp_norm_le μ (filt.le n) f hf
  have hz (s n : ℕ) : ∀ᵐ ω ∂μ,s≤n→μ[fun x=>‖f x‖|filt s] ω=0→
      μ[fun x=>‖f x‖|filt n] ω=0 := by
    by_cases H : s≤n
    · exact (actual_condExp_norm_zero_future μ filt f hf s n H).mono (fun _ h _=>h)
    · exact Eventually.of_forall (fun _ h=>False.elim (H h))
  filter_upwards [ae_all_iff.mpr hnn,ae_all_iff.mpr hnorm,ae_all_iff.mpr (fun s=>ae_all_iff.mpr (hz s))] with ω hn hm hzero
  exact actual_sparseDomination_path _ _ hn hm hK N (fun s _ h j hj=>hzero s j hj.1 h)

/-- W3/W4 for the actual generated single-path family. The only
variation input is the true whole-class unweighted weak inequality.
All stopped-sigma measures, stopping times and local bands are actual. -/
theorem actual_sparseGood_condExp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : @Measure Ω m0) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→E) (hf : Integrable f μ) {C K : ℝ} (hC : 0≤C) (hK : 0<K)
    (hKC : 4*(C+1)≤K) (N j : ℕ)
    (hweak : ∀ g : Ω→E,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (D : Set Ω)
    (hD : MeasurableSet[(sparseStop_isStoppingTime filt (fun n=>μ[f|filt n])
      (fun n=>μ[fun x=>‖f x‖|filt n])
      (fun _=>stronglyMeasurable_condExp.measurable) (fun _=>stronglyMeasurable_condExp.measurable)
      K N j).measurableSpace] D) :
    (1/2:ℝ≥0∞)*μ (D∩sparseActive (fun n=>μ[f|filt n]) (fun n=>μ[fun x=>‖f x‖|filt n]) K N j)≤
      μ (D∩sparseGood (fun n=>μ[f|filt n]) (fun n=>μ[fun x=>‖f x‖|filt n]) K N j) := by
  rw [show (1/2:ℝ≥0∞)=1-(1/2) by norm_num]
  apply sparse_good_conditional_budget μ filt _ _
    (fun _=>stronglyMeasurable_condExp.measurable) (fun _=>stronglyMeasurable_condExp.measurable)
    K N j (1/2) (by norm_num) _ D hD
  intro s hs A hA
  apply (actual_sparse_local_weak μ filt f hf _ _ (fun _=>EventuallyEq.rfl) (fun _=>EventuallyEq.rfl)
    hC hK hweak N s A hA stronglyMeasurable_condExp.measurable).trans
  apply mul_le_mul_right'
  rw [show (1/2:ℝ≥0∞)=ENNReal.ofReal (1/2) by rw [ENNReal.ofReal_div_of_pos (by norm_num : 0<(2:ℝ))]; norm_num]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hK).2 (by linarith))

end
end R256.Actual
