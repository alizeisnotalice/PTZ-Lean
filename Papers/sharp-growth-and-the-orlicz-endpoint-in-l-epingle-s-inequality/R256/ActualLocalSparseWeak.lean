import R256.ActualSparseConditional
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Actual deterministic-start sparse crossing budget from the genuine
unweighted weak variation theorem and Doob. An adapted dyadic restriction
avoids a variable Hilbert-valued conditional-expectation multiplier:
on each bin we restrict the actual terminal input by its indicator. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators ProbabilityTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

variable {Ω : Type*} [MeasurableSpace Ω]

theorem actual_doob_condExp_weak (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Filtration ℕ ‹_›) (g : Ω→ℝ) (hg : Integrable g μ) (hn : ∀ x,0≤g x)
    (N : ℕ) {v : ℝ} (hv : 0<v) :
    μ {ω | ∃ n≤N,v<μ[g|f n] ω}≤ENNReal.ofReal ((∫ x,g x ∂μ)/v) := by
  let G := fun n ω=>max (μ[g|f n] ω) 0
  have hG n : G n=ᵐ[μ] μ[g|f n] := by
    filter_upwards [condExp_nonneg (μ:=μ) (m:=f n) (Eventually.of_forall hn)] with ω hω
    exact max_eq_left hω
  have hGi (n : ℕ) : Integrable (G n) μ := integrable_condExp.congr (hG n).symm
  have hSub : Submartingale G f μ := by
    refine ⟨fun n=>?_,fun i j hij=>?_,hGi⟩
    · letI : MeasurableSpace Ω := f n
      exact (stronglyMeasurable_condExp.measurable.max measurable_const).stronglyMeasurable
    · exact ((hG i).trans ((condExp_congr_ae (μ:=μ) (m:=f i) (hG j)).trans
        (condExp_condExp_of_le (f.mono hij) (f.le j))).symm).le
  let v' : ℝ≥0 := ⟨v,hv.le⟩
  let B := {ω | v≤(Finset.range (N+1)).sup' Finset.nonempty_range_succ (fun n=>G n ω)}
  have hmax : (v':ℝ≥0∞)*μ B≤ENNReal.ofReal (∫ x in B,G N x ∂μ) :=
    maximal_ineq hSub (fun n ω=>le_max_right _ _) (ε:=v') N
  have hE : μ {ω | ∃ n≤N,v<μ[g|f n] ω}≤μ B := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hG] with ω hw he
    obtain ⟨n,hn,hv'⟩ := he
    change v≤(Finset.range (N+1)).sup' Finset.nonempty_range_succ (fun n=>G n ω)
    have HH : v≤G n ω := by rw [hw n]; exact hv'.le
    exact HH.trans (Finset.le_sup' (fun k=>G k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  have hInt : (∫ x in B,G N x ∂μ)≤∫ x,g x ∂μ := by
    calc
      _ ≤ ∫ x,G N x ∂μ := setIntegral_le_integral (hGi N) (Eventually.of_forall (fun _=>le_max_right _ _))
      _ = ∫ x,μ[g|f N] x ∂μ := integral_congr_ae (hG N)
      _ = _ := integral_condExp (f.le N)
  rw [ENNReal.ofReal_div_of_pos hv]
  apply hE.trans
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hv))) (Or.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm,show ENNReal.ofReal v=(v':ℝ≥0∞) by change ENNReal.ofReal (v':ℝ)=(v':ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal]
  exact hmax.trans (ENNReal.ofReal_le_ofReal hInt)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem discreteIntervalLux_congr_on (Φ : ℝ→ℝ) (m m' : ℕ→H) {a b : ℕ}
    (h : ∀ t∈Icc a b,m t=m' t) : discreteIntervalLux Φ m a b=discreteIntervalLux Φ m' a b := by
  unfold discreteIntervalLux
  congr with n
  congr with π
  split_ifs with hπ
  · have he (i : Fin (n+1)) : m (π i)=m' (π i) := h _ (hπ.2 i)
    simp [luxPartition,modular,increment,he]
  · rfl

theorem discreteIntervalLux_le_all (Φ : ℝ→ℝ) (m : ℕ→H) (a b : ℕ) :
    discreteIntervalLux Φ m a b≤variationLux Φ m := by
  rw [actual_variationLux_eq_iSup_interval]
  exact le_iSup_of_le b (discreteIntervalLux_mono _ _ (fun t ht=>⟨Nat.zero_le _,ht.2⟩))

/-- Genuine local crossing bound on one positive bin for the actual
conditional expectations. The weak1 estimate is an ordinary premise
on the entire class of true conditional-expectation martingales; it is
not asserted to have been derived from stochastic calculus here. -/
theorem actual_sparse_local_bin {mspace : MeasurableSpace Ω} (μ : @Measure Ω mspace) [IsFiniteMeasure μ]
    (filt : Filtration ℕ mspace) (f : Ω→H) (hf : Integrable f μ)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hm : ∀ n,m n=ᵐ[μ] μ[f|filt n]) (hF : ∀ n,F n=ᵐ[μ] μ[fun ω=>‖f ω‖|filt n])
    {C K b : ℝ} (hC : 0≤C) (hK : 0<K) (hb : 0<b)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (N s : ℕ) (D : Set Ω) (hD : MeasurableSet[filt s] D)
    (hband : ∀ ω∈D,b<F s ω ∧ F s ω≤2*b) :
    μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤
      ENNReal.ofReal (2*(C+1)/K)*μ D := by
  classical
  let g := D.indicator f
  have hDg : MeasurableSet D := (filt.le s) _ hD
  have hg : Integrable g μ := hf.indicator hDg
  have hnorm : (fun ω=>‖g ω‖)=D.indicator (fun ω=>‖f ω‖) := funext (norm_indicator_eq_indicator_norm f)
  have hFsi : Integrable (F s) μ := integrable_condExp.congr (hF s).symm
  have hmass : (∫ x,‖g x‖ ∂μ)≤2*b*(μ D).toReal := by
    rw [hnorm,integral_indicator hDg,←setIntegral_condExp (filt.le s) hf.norm hD]
    have hEq : (∫ x in D, μ[fun ω=>‖f ω‖|filt s] x ∂μ)=∫ x in D,F s x ∂μ :=
      setIntegral_congr_ae hDg (by filter_upwards [(hF s).symm] with ω hω _ using hω)
    rw [hEq]
    calc
      _ ≤ ∫ x in D,(2*b:ℝ) ∂μ := setIntegral_mono_on hFsi.integrableOn integrableOn_const hDg (fun ω hω=>(hband ω hω).2)
      _ = _ := by simp [setIntegral_const,measureReal_def,mul_comm]
  have hMeq (n : ℕ) : ∀ᵐ ω ∂μ,s≤n→ω∈D→μ[g|filt n] ω=m n ω := by
    by_cases hn : s≤n
    · filter_upwards [condExp_indicator (μ:=μ) hf ((filt.mono hn) _ hD),hm n] with ω hω hmo _ hw
      change μ[g|filt n] ω=m n ω
      simpa [g,hw,←hmo] using hω
    · exact Eventually.of_forall (fun _ H=>False.elim (hn H))
  have hFeq (n : ℕ) : ∀ᵐ ω ∂μ,s≤n→ω∈D→μ[fun x=>‖g x‖|filt n] ω=F n ω := by
    by_cases hn : s≤n
    · have H : μ[fun x=>‖g x‖|filt n]=ᵐ[μ] μ[D.indicator (fun x=>‖f x‖)|filt n] := condExp_congr_ae (Eventually.of_forall (fun x=>congrFun hnorm x))
      filter_upwards [H,condExp_indicator (μ:=μ) hf.norm ((filt.mono hn) _ hD),hF n] with ω h1 h2 h3 _ hw
      exact h1.trans (by simpa [hw,←h3] using h2)
    · exact Eventually.of_forall (fun _ H=>False.elim (hn H))
  let E := D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N}
  let V := {ω | ENNReal.ofReal (K*b)<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}
  let G := {ω | ∃ n≤N,K*b<μ[fun x=>‖g x‖|filt n] ω}
  have hinc : μ E≤μ (V∪G) := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr hMeq,ae_all_iff.mpr hFeq] with ω hmo hfo hω
    have hωD := hω.1
    obtain ⟨n,hn,hs,hnN,hcross⟩ := (sparseNext_le_iff (N:=N) (r:=N) le_rfl).1 hω.2
    have hthreshold : K*b<K*F s ω := mul_lt_mul_of_pos_left (hband ω hωD).1 hK
    rcases hcross.2 with hvar|hmax
    · left
      change ENNReal.ofReal (K*b)<variationLux orliczPsi (fun n=>μ[g|filt n] ω)
      have hvar' : discreteIntervalLux orliczPsi (fun t=>m t ω) s n=
          discreteIntervalLux orliczPsi (fun t=>μ[g|filt t] ω) s n :=
        discreteIntervalLux_congr_on _ _ _ (fun t ht=>(hmo t ht.1 hωD).symm)
      exact ((ENNReal.ofReal_lt_ofReal_iff ((mul_pos hK hb).trans hthreshold)).2 hthreshold).trans
        ((hvar.trans_le (hvar' ▸ discreteIntervalLux_le_all _ _ s n)))
    · right
      exact ⟨n,hn, (hthreshold.trans hmax).trans_eq (hfo n hs.le hωD).symm⟩
  have hV : μ V≤ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/(K*b)) := hweak g hg (K*b) (by positivity)
  have hG : μ G≤ENNReal.ofReal ((∫ x,‖g x‖ ∂μ)/(K*b)) := actual_doob_condExp_weak μ filt _ hg.norm (fun _=>norm_nonneg _) N (by positivity)
  have hV' : μ V≤ENNReal.ofReal (2*C/K)*μ D := hV.trans (by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ D),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C*(2*b*(μ D).toReal)/(K*b) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hC) (by positivity)
      _ = _ := by field_simp; ring)
  have hG' : μ G≤ENNReal.ofReal (2/K)*μ D := hG.trans (by
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ D),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2*b*(μ D).toReal)/(K*b) := div_le_div_of_nonneg_right hmass (by positivity)
      _ = _ := by field_simp; ring)
  calc
    _ ≤ μ (V∪G) := hinc
    _ ≤ μ V+μ G := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2*C/K)*μ D+ENNReal.ofReal (2/K)*μ D := add_le_add hV' hG'
    _ = _ := by rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

/-- The full adapted local crossing budget, by disjoint actual dyadic
bins of the initial conditional expected norm. This works for arbitrary
adapted measurable versions of the genuine conditional expectations. -/
theorem actual_sparse_local_weak {mspace : MeasurableSpace Ω} (μ : @Measure Ω mspace) [IsFiniteMeasure μ]
    (filt : Filtration ℕ mspace) (f : Ω→H) (hf : Integrable f μ)
    (m : ℕ→Ω→H) (F : ℕ→Ω→ℝ)
    (hm : ∀ n,m n=ᵐ[μ] μ[f|filt n]) (hF : ∀ n,F n=ᵐ[μ] μ[fun ω=>‖f ω‖|filt n])
    {C K : ℝ} (hC : 0≤C) (hK : 0<K)
    (hweak : ∀ g : Ω→H,Integrable g μ→∀ v>0,
      μ {ω | ENNReal.ofReal v<variationLux orliczPsi (fun n=>μ[g|filt n] ω)}≤
        ENNReal.ofReal (C*(∫ x,‖g x‖ ∂μ)/v))
    (N s : ℕ) (D : Set Ω) (hD : MeasurableSet[filt s] D)
    (hFm : Measurable[filt s] (F s)) :
    μ (D∩{ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N})≤
      ENNReal.ofReal (2*(C+1)/K)*μ D := by
  let A := {ω | sparseNext (fun t=>m t ω) (fun t=>F t ω) K N s≤N}
  let D' := fun k : ℤ=>D∩(F s) ⁻¹' Ioc ((2:ℝ)^k) ((2:ℝ)^(k+1))
  have hD' (k : ℤ) : MeasurableSet[filt s] (D' k) := hD.inter (hFm measurableSet_Ioc)
  have hdisj : Pairwise (Function.onFun Disjoint D') := by
    intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    intro ω hi hj
    have hi' := hi.2
    have hj' := hj.2
    rcases lt_or_gt_of_ne hij with h|h
    · have hh : i+1 ≤ j := by omega
      have hp : (2:ℝ)^(i+1)≤(2:ℝ)^j := (zpow_right_strictMono₀ (by norm_num : 1<(2:ℝ))).monotone hh
      exact (not_lt_of_ge (hi'.2.trans hp)) hj'.1
    · have hh : j+1 ≤ i := by omega
      have hp : (2:ℝ)^(j+1)≤(2:ℝ)^i := (zpow_right_strictMono₀ (by norm_num : 1<(2:ℝ))).monotone hh
      exact (not_lt_of_ge (hj'.2.trans hp)) hi'.1
  have hEq : D∩A=⋃ k : ℤ,D' k∩A := by
    ext ω
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨n,hn,hs,hnN,hcross⟩ := (sparseNext_le_iff (N:=N) (r:=N) le_rfl).1 h2
      obtain ⟨k,hk⟩ := exists_mem_Ioc_zpow hcross.1 (by norm_num : 1<(2:ℝ))
      exact mem_iUnion.2 ⟨k,⟨h1,hk⟩,h2⟩
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.1 h
      exact ⟨hk.1.1,hk.2⟩
  have hbound (k : ℤ) : μ (D' k∩A)≤ENNReal.ofReal (2*(C+1)/K)*μ (D' k) := by
    apply actual_sparse_local_bin μ filt f hf m F hm hF hC hK (zpow_pos (by norm_num : 0<(2:ℝ)) k) hweak N s _ (hD' k)
    intro ω hω
    have h := hω.2
    change (2:ℝ)^k<F s ω ∧ F s ω≤(2:ℝ)^(k+1) at h
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_comm] at h
    exact h
  rw [hEq]
  calc
    _ ≤ ∑' k,μ (D' k∩A) := measure_iUnion_le _
    _ ≤ ∑' k,ENNReal.ofReal (2*(C+1)/K)*μ (D' k) := ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (2*(C+1)/K)*μ (⋃ k,D' k) := by
      rw [ENNReal.tsum_mul_left,measure_iUnion hdisj (fun k=>(filt.le s) _ (hD' k))]
    _ ≤ _ := mul_le_mul_left' (measure_mono (iUnion_subset (fun k=>inter_subset_left))) _

end
end R256.Actual
