import Caloric.ActualRenewalEtaBound
import Caloric.ActualRenewalOnsets

/-! Actual scalar total release weight on every two-sided renewal window.
At a closed pair the physical Gaussian/interval/ray attempt is the one
constructed above. A return into a strictly later open window is the
same density in the residual coordinate, with unit Jacobian. Centering
the pair by translation does not change any physical duration. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory ProbabilityTheory Real

def pairLeftPoint : ℝ := -pairWidth/2
def pairRightPoint : ℝ := pairWidth/2
lemma pair_points_order : pairLeftPoint<pairRightPoint := by norm_num [pairLeftPoint,pairRightPoint,pairWidth]
lemma pair_points_distance : pairRightPoint-pairLeftPoint=pairWidth := by unfold pairRightPoint pairLeftPoint;ring
lemma pair_left_neg_right : -pairRightPoint=pairLeftPoint := by unfold pairRightPoint pairLeftPoint;ring
lemma pair_right_neg_left : -pairLeftPoint=pairRightPoint := by unfold pairRightPoint pairLeftPoint;ring

def pairStay (h:ℝ) (r:ℝ) : ℝ≥0∞ :=
  releaseRightDensityLeb pairLeftPoint pairRightPoint pairRightPoint h.toNNReal r

def pairCross (h:ℝ) (r:ℝ) : ℝ≥0∞ :=
  releaseLeftDensityLeb pairLeftPoint pairRightPoint pairRightPoint h.toNNReal r

def pairTotalAttempt (h r:ℝ) : ℝ≥0∞ := pairStay h r+pairCross h r

theorem pair_left_start_stay (h r:ℝ) :
    releaseLeftDensityLeb pairLeftPoint pairRightPoint pairLeftPoint h.toNNReal r=pairStay h r := by
  rw [releaseLeftDensityLeb_reflect,pair_left_neg_right,pair_right_neg_left]
  rfl

theorem pair_left_start_cross (h r:ℝ) :
    releaseRightDensityLeb pairLeftPoint pairRightPoint pairLeftPoint h.toNNReal r=pairCross h r := by
  unfold pairCross
  rw [releaseLeftDensityLeb_reflect,pair_left_neg_right,pair_right_neg_left]

lemma pairStay_joint_measurable : Measurable (fun p:ℝ×ℝ=>pairStay p.1 p.2) := by
  let F (p:ℝ×ℝ) : ℝ×ℝ≥0×ℝ := (pairRightPoint,p.1.toNNReal,p.2)
  have hF : Measurable F := measurable_const.prodMk ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  change Measurable ((fun q:ℝ×ℝ≥0×ℝ=>releaseRightDensityLeb pairLeftPoint pairRightPoint q.1 q.2.1 q.2.2) ∘ F)
  exact (releaseRightDensityLeb_measurable pairLeftPoint pairRightPoint).comp hF

lemma pairCross_joint_measurable : Measurable (fun p:ℝ×ℝ=>pairCross p.1 p.2) := by
  let F (p:ℝ×ℝ) : ℝ×ℝ≥0×ℝ := (pairRightPoint,p.1.toNNReal,p.2)
  have hF : Measurable F := measurable_const.prodMk ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
  change Measurable ((fun q:ℝ×ℝ≥0×ℝ=>releaseLeftDensityLeb pairLeftPoint pairRightPoint q.1 q.2.1 q.2.2) ∘ F)
  exact (releaseLeftDensityLeb_measurable pairLeftPoint pairRightPoint).comp hF

lemma pairTotalAttempt_measurable : Measurable (fun p:ℝ×ℝ=>pairTotalAttempt p.1 p.2) := by
  change Measurable ((fun p:ℝ×ℝ=>pairStay p.1 p.2)+(fun p:ℝ×ℝ=>pairCross p.1 p.2))
  exact pairStay_joint_measurable.add pairCross_joint_measurable

lemma pairTotalAttempt_partial_measurable (r:ℝ):Measurable (fun h:ℝ=>pairTotalAttempt h r) := by
  let F(h:ℝ):ℝ×ℝ:=(h,r)
  have hF:Measurable F:=measurable_id.prodMk measurable_const
  change Measurable ((fun p:ℝ×ℝ=>pairTotalAttempt p.1 p.2)∘F)
  exact pairTotalAttempt_measurable.comp hF

def pairEarlierAge (ω:RenewalSample) (j:ℤ) (k:ℕ) (t:ℝ) : ℝ :=
  palmOnset ω j-palmOnset ω (j-(k+1:ℕ))-t

lemma pairEarlierAge_lower (ω:RenewalSample) (j:ℤ) (k:ℕ) {t:ℝ} (ht:t<1) :
    olderWindowDistance k≤pairEarlierAge ω j k t := by
  have hj : j-((k+1:ℕ):ℤ)<j := by omega
  have h := palmOnset_gap ω hj
  push_cast at h
  unfold olderWindowDistance pairEarlierAge pairSpacing
  push_cast
  linarith

lemma pair_earlier_row_bound (ω:RenewalSample) (j:ℤ) (k:ℕ) {t:ℝ} (ht:t<1) :
    (∫⁻ h in Ioo (0:ℝ) 1,pairTotalAttempt h (pairEarlierAge ω j k t))≤
      ENNReal.ofReal (olderWindowFluxIntegral k) := by
  unfold pairTotalAttempt pairStay pairCross
  have h := actual_earlier_window_integral_bound pair_points_order
    (x:=pairRightPoint) ⟨pair_points_order.le,le_rfl⟩ (k:=k+1) (by omega)
    (pairEarlierAge_lower ω j k ht)
  rw [pair_points_distance] at h
  refine le_trans ?_ h
  apply le_of_eq
  apply lintegral_congr
  intro h
  exact add_comm _ _

/-- The exact scalar operator adding actual older returns to a given
release residual, summed over all physically earlier window indices. -/
def pairScalarReturn (a:ℤ→ℝ→ℝ≥0∞) (ω:RenewalSample) (j:ℤ) (t:ℝ) : ℝ≥0∞ :=
  ∑' k:ℕ,∫⁻ h in Ioo (0:ℝ) 1,
    pairTotalAttempt h (pairEarlierAge ω j k t)*a (j-(k+1:ℕ)) h

def pairScalarStage (ω:RenewalSample) : ℕ→ℤ→ℝ→ℝ≥0∞
  | 0 => fun _ _=>1
  | n+1 => fun j t=>1+pairScalarReturn (pairScalarStage ω n) ω j t

def pairScalarSteady (ω:RenewalSample) (j:ℤ) (t:ℝ) : ℝ≥0∞ :=
  ⨆ n:ℕ,pairScalarStage ω n j t

lemma pairScalarStage_mono_step (ω:RenewalSample) (n:ℕ) :
    ∀ j t,pairScalarStage ω n j t≤pairScalarStage ω (n+1) j t := by
  induction n with
  | zero => intro j t;exact le_self_add
  | succ n ih =>
    intro j t
    change 1+pairScalarReturn (pairScalarStage ω n) ω j t≤1+pairScalarReturn (pairScalarStage ω (n+1)) ω j t
    apply add_le_add le_rfl
    apply ENNReal.tsum_le_tsum
    intro k
    apply lintegral_mono
    intro h
    exact mul_le_mul_right (ih (j-(k+1:ℕ)) h) _

lemma pairScalarStage_measurable (n:ℕ) : ∀ j:ℤ,
    Measurable (fun p:RenewalSample×ℝ=>pairScalarStage p.1 n j p.2) := by
  induction n with
  | zero => intro j;exact measurable_const
  | succ n ih =>
    intro j
    change Measurable ((fun _:RenewalSample×ℝ=>(1:ℝ≥0∞)) + (fun p=>pairScalarReturn (pairScalarStage p.1 n) p.1 j p.2))
    apply measurable_const.add
    unfold pairScalarReturn
    apply Measurable.tsum
    intro k
    let F (p:(RenewalSample×ℝ)×ℝ) :=
      pairTotalAttempt p.2 (pairEarlierAge p.1.1 j k p.1.2)*pairScalarStage p.1.1 n (j-(k+1:ℕ)) p.2
    have hA : Measurable (fun p:(RenewalSample×ℝ)×ℝ=>pairEarlierAge p.1.1 j k p.1.2) := by
      unfold pairEarlierAge
      exact (((palmOnset_measurable j).comp (measurable_fst.comp measurable_fst)).sub
        ((palmOnset_measurable _).comp (measurable_fst.comp measurable_fst))).sub
        (measurable_snd.comp measurable_fst)
    have hF:Measurable F := ((pairTotalAttempt_measurable).comp (measurable_snd.prodMk hA)).mul
      ((ih _).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hF.lintegral_prod_right'

theorem pairScalarSteady_measurable (j:ℤ) :
    Measurable (fun p:RenewalSample×ℝ=>pairScalarSteady p.1 j p.2) :=
  Measurable.iSup (fun n=>pairScalarStage_measurable n j)

lemma pairScalarStage_cap (ω:RenewalSample) (n:ℕ) :
    ∀ j t,t∈Ioo (0:ℝ) 1→pairScalarStage ω n j t≤ENNReal.ofReal pairCap := by
  induction n with
  | zero =>
    intro j t ht
    change 1≤ENNReal.ofReal pairCap
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pairCap_ge_one actual_pairEta_cap_scalar.1)
  | succ n ih =>
    intro j t ht
    change 1+pairScalarReturn (pairScalarStage ω n) ω j t≤ENNReal.ofReal pairCap
    apply (add_le_add le_rfl _).trans actual_pairCap_ENNReal_budget
    unfold pairScalarReturn
    calc
      _≤∑' k:ℕ,ENNReal.ofReal (olderWindowFluxIntegral k)*ENNReal.ofReal pairCap := by
        apply ENNReal.tsum_le_tsum
        intro k
        calc
          _≤∫⁻ h in Ioo (0:ℝ) 1,pairTotalAttempt h (pairEarlierAge ω j k t)*ENNReal.ofReal pairCap := by
            apply setLIntegral_mono' measurableSet_Ioo
            intro h hh
            exact mul_le_mul_right (ih _ h hh) _
          _=(∫⁻ h in Ioo (0:ℝ) 1,pairTotalAttempt h (pairEarlierAge ω j k t))*ENNReal.ofReal pairCap := by
            exact lintegral_mul_const _ (pairTotalAttempt_partial_measurable _)
          _≤_ := mul_le_mul_left (pair_earlier_row_bound ω j k ht.2) _
      _≤_ := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left actual_renewal_eta_sum_bound _

theorem pairScalarSteady_cap (ω:RenewalSample) (j:ℤ) {t:ℝ} (ht:t∈Ioo (0:ℝ) 1) :
    1≤pairScalarSteady ω j t ∧ pairScalarSteady ω j t≤ENNReal.ofReal pairCap := by
  constructor
  · exact le_iSup (fun n=>pairScalarStage ω n j t) 0
  · exact iSup_le fun n=>pairScalarStage_cap ω n j t ht

end Caloric.Actual
