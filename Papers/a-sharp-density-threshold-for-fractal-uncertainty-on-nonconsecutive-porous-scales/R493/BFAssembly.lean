import R493.BFCapLS
import R493.BFConstants
import R493.BFAmplifierStatement
import R493.BFWeightedReceiver
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma bufferedSet_mono_radius {d : ℕ} (S : Set (DVec d)) {a b : ℝ} (hab : a ≤ b) :
    bufferedSet S a ⊆ bufferedSet S b := fun x hx=>⟨hx.1,hx.2.trans hab⟩

lemma FreqSupport_mono {d : ℕ} {f : ActualL2 d} {U V : Set (DVec d)}
    (hUV : U ⊆ V) (hf : FreqSupport f U) : FreqSupport f V := by
  filter_upwards [hf] with x hx
  exact fun h=>hx (fun hU=>h (hUV hU))

lemma regionNorm_finset_union_le {d : ℕ} {ι : Type*} (T : Finset ι) (U : ι→Set (DVec d))
    (hU : ∀ i,MeasurableSet (U i)) (f : ActualL2 d) :
    regionNorm (⋃ i ∈ T,U i) f≤∑ i ∈ T,regionNorm (U i) f := by
  induction T using Finset.induction_on with
  | empty => simp [regionNorm,regionEnergy]
  | @insert i T hi ih =>
    have heq : (⋃ j ∈ insert i T,U j)=U i∪(⋃ j ∈ T,U j) := by
      ext x
      simp only [Set.mem_iUnion,Finset.mem_insert,exists_prop,Set.mem_union]
      constructor
      · rintro ⟨j,hj,hx⟩
        rcases hj with rfl|hj
        · exact Or.inl hx
        · exact Or.inr ⟨j,hj,hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨i,Or.inl rfl,hx⟩
        · exact ⟨j,Or.inr hj,hx⟩
    rw [heq,Finset.sum_insert hi]
    have hmeas : MeasurableSet (⋃ j ∈ T,U j) :=
      MeasurableSet.biUnion T.finite_toSet.countable fun j _=>hU j
    exact (regionNorm_union_le (U i) _ (hU i) hmeas f).trans (add_le_add_left ih _)

/-- BF single-scale analytic theorem follows from the actual amplifier
alone. The complete logvinenko–Sereda and cap-sampling chain is already
proved in the imported modules, so no additional analytic premise. -/
theorem bfLocal_from_amplifier (d : ℕ) (ν cA : ℝ) (hd : 1 ≤ d) (hν : 0 < ν) (hν' : ν < 1/4)
    (hA : 0 < cA) (hAmp : BFAmplifier d cA) :
    ∃ c C H delta : ℝ,0 < c ∧ 0 < C ∧ 0 < H ∧ 0 < delta ∧ delta < 1/16 ∧ BFLocalEstimate d ν c C H delta := by
  let Cν := slabConstant ν
  have hCν : 0 < Cν := slabConstant_pos ν hν
  let delta := bfDelta ν cA Cν
  let gain := bfGain ν cA Cν
  have hδdata := bfDelta_properties ν cA Cν hν hA hCν
  have hδ : 0 < delta := hδdata.1
  have hδ' : delta < 1/16 := hδdata.2.1
  have hgain : 0 < gain := hδdata.2.2.1
  let b := ν*Real.log 4/8
  have hb : 0 ≤ b := by
    have hlog := Real.log_pos (show 1 < (4:ℝ) by norm_num)
    dsimp [b]; positivity
  obtain ⟨T,hTunit,hTnet⟩ := cap_direction_net d delta hδ
  obtain ⟨H0,Cf,cf,hH0,hCf,hcf,hAgg⟩ := bfAggregate_constants Cν gain b T.card hCν hgain hb
  let H := max H0 (16/ν)
  have hH : 0 < H := hH0.trans_le (le_max_left _ _)
  refine ⟨cf,Cf,H,delta,hcf,hCf,hH,hδ,hδ',?_⟩
  intro S ℓ r hℓ hP hr hPor g hg y
  let P := r*ℓ
  have hℓpos : 0 < ℓ := (by positivity : 0 < 4/ν).trans_le hℓ
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hP0 : H0 ≤ P := (le_max_left _ _).trans hP
  have hP1 : 16/ν≤P := (le_max_right _ _).trans hP
  let n := bfOrder ν P
  have hn : 0 < n := (bfOrder_bounds ν P hν hPpos hP1).1
  have hnWidth : 1+(n:ℝ)/((1/2+2*delta)*r) ≤ ν*ℓ/2 :=
    bfOrder_freq_width ν r ℓ delta hν hr hδ hℓ
  have hgainExp := bfExponent_gain ν cA Cν P hν hA hCν hPpos hP1
  have hpow : (4:ℝ)^n≤Real.exp (b*P) := bfOrder_exp_upper ν P hν hPpos
  let core := Metric.ball y r
  let ann := Metric.ball y ((1+delta/2)*r) \ core
  let inside (e : DVec d) := capInner y e r delta
  have hper : ∀ e ∈ T, regionNorm (inside e) g ≤
      2*Real.exp (Cν-gain*P)*(Real.exp (b*P)*regionNorm core g+‖g‖) := by
    intro e he
    obtain ⟨w,hOut,hIn,hAll,hBroad⟩ := hAmp y e r delta n hr hδ hδ' hn
    let A := Real.exp (cA*(n:ℝ)*Real.sqrt delta)/2
    have hAp : 0 < A := by dsimp [A]; positivity
    have hBroad' := hBroad S 1 g (by norm_num) hg
    have hFreq := FreqSupport_mono (bufferedSet_mono_radius S hnWidth) hBroad'
    have hcap := capWeighted_receiver S ν ℓ hν hν' hℓpos hPor y e (hTunit e he) r delta hr hδ hδ' g w A
      ((4:ℝ)^n) hAp (by positivity) hIn hOut hAll hFreq
    change A*regionNorm (inside e) g ≤ Real.exp (Cν*(1+delta*r*ℓ))*((4:ℝ)^n*regionNorm core g+‖g‖) at hcap
    have hdivide : regionNorm (inside e) g≤
        (Real.exp (Cν*(1+delta*P))*((4:ℝ)^n*regionNorm core g+‖g‖))/A := by
      apply (le_div_iff₀ hAp).2
      convert hcap using 1 <;> dsimp [P] <;> ring
    have hexp : Real.exp (Cν*(1+delta*P))/A=
        2*Real.exp (Cν*(1+delta*P)-cA*(n:ℝ)*Real.sqrt delta) := by
      dsimp [A]
      rw [Real.exp_sub]
      ring
    calc
      _ ≤ _ := hdivide
      _ = (Real.exp (Cν*(1+delta*P))/A)*((4:ℝ)^n*regionNorm core g+‖g‖) := by ring
      _ ≤ _ := by
        rw [hexp]
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          exact hgainExp
        · exact add_le_add_right (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) _
        · exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (norm_nonneg _)
        · positivity
  have hann : ann ⊆ ⋃ e ∈ T,inside e := capInner_cover delta hδ T hTunit hTnet r hr y
  have hcover : Metric.ball y ((1+delta/2)*r) ⊆ core∪(⋃ e ∈ T,inside e) := by
    intro x hx
    by_cases h : x ∈ core
    · exact Or.inl h
    · exact Or.inr (hann ⟨hx,h⟩)
  have hMeas : MeasurableSet (⋃ e ∈ T,inside e) :=
    MeasurableSet.biUnion T.finite_toSet.countable (fun e _=>capInner_measurable y e r delta)
  have hsum := regionNorm_finset_union_le T inside (fun e=>capInner_measurable y e r delta) g
  have hZ : regionNorm (Metric.ball y ((1+delta/2)*r)) g ≤
      regionNorm core g+2*(T.card:ℝ)*Real.exp (Cν-gain*P)*(Real.exp (b*P)*regionNorm core g+‖g‖) := by
    calc
      _ ≤ regionNorm (core∪(⋃ e ∈ T,inside e)) g := regionNorm_mono hcover g
      _ ≤ regionNorm core g+regionNorm (⋃ e ∈ T,inside e) g :=
        regionNorm_union_le core _ Metric.isOpen_ball.measurableSet hMeas g
      _ ≤ regionNorm core g+∑ e ∈ T,regionNorm (inside e) g := add_le_add_left hsum _
      _ ≤ regionNorm core g+∑ _e ∈ T,2*Real.exp (Cν-gain*P)*(Real.exp (b*P)*regionNorm core g+‖g‖) :=
        add_le_add_left (Finset.sum_le_sum hper) _
      _ = _ := by simp; ring
  have hh := hAgg P hP0 (regionNorm core g) ‖g‖ _ (Real.sqrt_nonneg _) (norm_nonneg _) hZ
  simpa [P,core,mul_assoc] using hh

/-- Full original R493 sufficient bound, once the independently derived
actual BF amplifier is supplied. No separate BF assumption remains. -/
theorem paper_R493_upper_from_amplifier
    (hAmp : ∀ d : ℕ,1 ≤ d→∃ cA : ℝ,0 < cA ∧ BFAmplifier d cA) :
    PaperR493Upper := by
  apply paper_R493_upper_from_BF
  intro d hd ν hν hν'
  obtain ⟨cA,hcA,hA⟩ := hAmp d hd
  exact bfLocal_from_amplifier d ν cA hd hν hν' hcA hA

end
end R493
