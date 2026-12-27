import Caloric.ActualPairSteadyScalar

/-! True labelled steady release series; coordinate right gathers the unit
incoming side and both labelled physical first-attempt returns. The left
coordinate has no unit source. Reflection of the centered pair identifies
stay and cross kernels. Total release weight is exactly the scalar series,
not a pointwise majorant that loses a factor of two. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function

lemma pairStay_measurable : Measurable (fun p:ℝ×ℝ=>pairStay p.1 p.2) := pairStay_joint_measurable
lemma pairCross_measurable : Measurable (fun p:ℝ×ℝ=>pairCross p.1 p.2) := pairCross_joint_measurable

def pairLabelAttempt (toLeft fromLeft:Bool) (h r:ℝ) : ℝ≥0∞ :=
  if toLeft=fromLeft then pairStay h r else pairCross h r

def pairLabelReturn (a:Bool→ℤ→ℝ→ℝ≥0∞) (ω:RenewalSample) (side:Bool) (j:ℤ) (t:ℝ) : ℝ≥0∞ :=
  ∑' k:ℕ,∫⁻ h in Ioo (0:ℝ) 1,
    pairLabelAttempt side false h (pairEarlierAge ω j k t)*a false (j-(k+1:ℕ)) h+
    pairLabelAttempt side true h (pairEarlierAge ω j k t)*a true (j-(k+1:ℕ)) h

def pairLabelStage (ω:RenewalSample) : ℕ→Bool→ℤ→ℝ→ℝ≥0∞
  | 0=>fun side _ _=>if side=false then 1 else 0
  | n+1=>fun side j t=>(if side=false then 1 else 0)+pairLabelReturn (pairLabelStage ω n) ω side j t

def pairLabelSteady (ω:RenewalSample) (side:Bool) (j:ℤ) (t:ℝ) : ℝ≥0∞ :=
  ⨆ n:ℕ,pairLabelStage ω n side j t

lemma pairLabelAttempt_measurable (i j:Bool) : Measurable (fun p:ℝ×ℝ=>pairLabelAttempt i j p.1 p.2) := by
  by_cases h:i=j
  · simp only [pairLabelAttempt,if_pos h];exact pairStay_measurable
  · simp only [pairLabelAttempt,if_neg h];exact pairCross_measurable

lemma pairLabelStage_measurable (n:ℕ) : ∀ i:Bool,∀ j:ℤ,
    Measurable (fun p:RenewalSample×ℝ=>pairLabelStage p.1 n i j p.2) := by
  induction n with
  | zero => intro i j;exact measurable_const
  | succ n ih =>
    intro i j
    change Measurable ((fun _:RenewalSample×ℝ=>((if i=false then 1 else 0):ℝ≥0∞))+
      (fun p=>pairLabelReturn (pairLabelStage p.1 n) p.1 i j p.2))
    apply measurable_const.add
    unfold pairLabelReturn
    apply Measurable.tsum
    intro k
    let F (p:(RenewalSample×ℝ)×ℝ) := (p.2,pairEarlierAge p.1.1 j k p.1.2)
    let G (p:(RenewalSample×ℝ)×ℝ) := (p.1.1,p.2)
    have hA : Measurable (fun p:(RenewalSample×ℝ)×ℝ=>pairEarlierAge p.1.1 j k p.1.2) := by
      unfold pairEarlierAge
      exact (((palmOnset_measurable j).comp (measurable_fst.comp measurable_fst)).sub
        ((palmOnset_measurable _).comp (measurable_fst.comp measurable_fst))).sub
        (measurable_snd.comp measurable_fst)
    have hF:Measurable F := measurable_snd.prodMk hA
    have hG:Measurable G := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact ((((pairLabelAttempt_measurable i false).comp hF).mul ((ih false _).comp hG)).add
      (((pairLabelAttempt_measurable i true).comp hF).mul ((ih true _).comp hG))).lintegral_prod_right'

theorem pairLabelSteady_measurable (i:Bool) (j:ℤ) :
    Measurable (fun p:RenewalSample×ℝ=>pairLabelSteady p.1 i j p.2) :=
  Measurable.iSup (fun n=>pairLabelStage_measurable n i j)

lemma pairLabelStage_mono_step (ω:RenewalSample) (n:ℕ) :
    ∀ i j t,pairLabelStage ω n i j t≤pairLabelStage ω (n+1) i j t := by
  induction n with
  | zero => intro i j t;exact le_self_add
  | succ n ih =>
    intro i j t
    change _+pairLabelReturn (pairLabelStage ω n) ω i j t≤_+pairLabelReturn (pairLabelStage ω (n+1)) ω i j t
    apply add_le_add le_rfl
    apply ENNReal.tsum_le_tsum
    intro k
    apply lintegral_mono
    intro h
    exact add_le_add (mul_le_mul_right (ih false _ h) _) (mul_le_mul_right (ih true _ h) _)

lemma pairLabelReturn_total (a:Bool→ℤ→ℝ→ℝ≥0∞) (ω:RenewalSample)
    (ha:∀ i j,Measurable (a i j)) (j:ℤ) (t:ℝ) :
    pairLabelReturn a ω false j t+pairLabelReturn a ω true j t=
      pairScalarReturn (fun j h=>a false j h+a true j h) ω j t := by
  unfold pairLabelReturn pairScalarReturn
  rw [←ENNReal.tsum_add]
  apply tsum_congr
  intro k
  let r := pairEarlierAge ω j k t
  have h1 : Measurable (fun h=>pairLabelAttempt false false h r*a false (j-(k+1:ℕ)) h+
      pairLabelAttempt false true h r*a true (j-(k+1:ℕ)) h) :=
    (((pairLabelAttempt_measurable false false).comp (measurable_id.prodMk measurable_const)).mul (ha false _)).add
      (((pairLabelAttempt_measurable false true).comp (measurable_id.prodMk measurable_const)).mul (ha true _))
  rw [←lintegral_add_left h1]
  apply lintegral_congr
  intro h
  simp [pairLabelAttempt,pairTotalAttempt]
  ring

theorem pairLabelStage_total (ω:RenewalSample) (n:ℕ) :
    ∀ j t,pairLabelStage ω n false j t+pairLabelStage ω n true j t=pairScalarStage ω n j t := by
  induction n with
  | zero => intro j t;norm_num [pairLabelStage,pairScalarStage]
  | succ n ih =>
    intro j t
    change 1+pairLabelReturn (pairLabelStage ω n) ω false j t+
      (0+pairLabelReturn (pairLabelStage ω n) ω true j t)=1+pairScalarReturn (pairScalarStage ω n) ω j t
    simp only [zero_add]
    have hMeas (i:Bool) (j:ℤ):Measurable (pairLabelStage ω n i j) :=
      (pairLabelStage_measurable n i j).comp (measurable_const.prodMk measurable_id)
    rw [add_assoc,pairLabelReturn_total _ _ hMeas]
    simp_rw [ih]

lemma pairLabelSteady_total (ω:RenewalSample) (j:ℤ) (t:ℝ) :
    pairLabelSteady ω false j t+pairLabelSteady ω true j t=pairScalarSteady ω j t := by
  have hM (i:Bool):Monotone (fun n=>pairLabelStage ω n i j t) := by
    exact monotone_nat_of_le_succ fun n=>pairLabelStage_mono_step ω n i j t
  unfold pairLabelSteady pairScalarSteady
  rw [ENNReal.iSup_add_iSup_of_monotone (hM false) (hM true)]
  simp_rw [pairLabelStage_total]

theorem actual_pair_label_sum_cap (ω:RenewalSample) (j:ℤ) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) :
    1≤pairLabelSteady ω false j t+pairLabelSteady ω true j t∧
      pairLabelSteady ω false j t+pairLabelSteady ω true j t≤ENNReal.ofReal pairCap := by
  rw [pairLabelSteady_total]
  exact pairScalarSteady_cap ω j ht

end Caloric.Actual
