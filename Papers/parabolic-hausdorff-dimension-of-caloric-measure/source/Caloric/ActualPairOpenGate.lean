import Caloric.ActualPairAttemptReceiver
import Caloric.ActualPairOutput
import Mathlib.MeasureTheory.Group.LIntegral

/-! Literal decomposition of the open-return gate into all actual
future windows. Each new residual coordinate is an affine reflection
of the first-attempt duration, preserving Lebesgue measure exactly. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

theorem lintegral_reflected_unit_interval (d:ℝ) {F:ℝ→ℝ≥0∞} (hF:Measurable F) :
    (∫⁻r in Ioo (d-1) d,F r)=(∫⁻h in Ioo (0:ℝ) 1,F (d-h)) := by
  let G (x:ℝ):=d-x
  have hP : MeasurePreserving G volume volume := by
    have h := (measurePreserving_add_left (volume:Measure ℝ) d).comp
      (Measure.measurePreserving_neg (volume:Measure ℝ))
    convert h using 1
    funext x
    simp [G,sub_eq_add_neg]
  have hSet : G⁻¹' Ioo (d-1) d=Ioo 0 1 := by
    ext x
    change d-1<d-x∧d-x<d ↔ 0<x∧x<1
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  calc
    _=∫⁻r,F r∂(Measure.map G (volume:Measure ℝ)).restrict (Ioo (d-1) d) := by rw [hP.map_eq]
    _=∫⁻r,F r∂Measure.map G ((volume:Measure ℝ).restrict (Ioo 0 1)) := by
      rw [Measure.restrict_map hP.measurable measurableSet_Ioo,hSet]
    _=_ := lintegral_map hF hP.measurable

def pairOpenAge (w:RenewalPhase) (i j:ℤ) : Set ℝ :=
  Ioo (renewalOnset w j-renewalOnset w i-1) (renewalOnset w j-renewalOnset w i)

lemma pairOpenAge_measurable (w:RenewalPhase) (i j:ℤ) : MeasurableSet (pairOpenAge w i j) := measurableSet_Ioo

lemma pairOpenAge_gate (w:RenewalPhase) (i:ℤ) :
    {r|pairAttemptGate true w i r}=⋃j:ℤ,pairOpenAge w i j := by
  ext r
  unfold pairAttemptGate renewalActualOpenAt clockOpenWindows pairOpenAge
  simp only [if_pos rfl,if_true,mem_setOf_eq,mem_iUnion,mem_Ioo]
  constructor
  · rintro ⟨j,h1,h2⟩
    exact ⟨j,by linarith,by linarith⟩
  · rintro ⟨j,h1,h2⟩
    exact ⟨j,by linarith,by linarith⟩

lemma pairOpenAge_disjoint (w:RenewalPhase) (i:ℤ) :
    Pairwise (Disjoint on pairOpenAge w i) := by
  intro j k hjk
  change Disjoint (pairOpenAge w i j) (pairOpenAge w i k)
  rw [Set.disjoint_left]
  intro r hj hk
  change renewalOnset w j-renewalOnset w i-1<r ∧ r<renewalOnset w j-renewalOnset w i at hj
  change renewalOnset w k-renewalOnset w i-1<r ∧ r<renewalOnset w k-renewalOnset w i at hk
  rcases lt_or_gt_of_ne hjk with h|h
  · have hGap := palmOnset_gap w.1 h
    have hC : (1:ℝ)≤(k:ℝ)-j := by exact_mod_cast (show (1:ℤ)≤k-j by omega)
    unfold renewalOnset at hj hk
    linarith [hj.2,hk.1]
  · have hGap := palmOnset_gap w.1 h
    have hC : (1:ℝ)≤(j:ℝ)-k := by exact_mod_cast (show (1:ℤ)≤j-k by omega)
    unfold renewalOnset at hj hk
    linarith [hk.2,hj.1]

lemma pairAge_open_reflection (w:RenewalPhase) (i j:ℤ) (side:Bool) (t:ℝ) :
    pairAgeState w i side (renewalOnset w j-renewalOnset w i-t)=pairOpenState w j side t := by
  apply Prod.ext
  · unfold pairAgeState pairOpenState
    ring
  · rfl

lemma pairAttempt_lintegral (live:Bool) (w:RenewalPhase) (i:ℤ) (origin dest:Bool) (h:ℝ)
    {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairAttemptTransport live w i origin h dest)=
      ∫⁻r in {r|pairAttemptGate live w i r},pairLabelAttempt dest origin h r*g (pairAgeState w i dest r) := by
  unfold pairAttemptTransport
  rw [lintegral_map hg (pairAgeState_measurable w i dest),restrict_withDensity (pairAttemptGate_measurable live w i)]
  exact lintegral_withDensity_eq_lintegral_mul _
    ((pairLabelAttempt_measurable dest origin).comp (measurable_const.prodMk measurable_id))
    (hg.comp (pairAgeState_measurable w i dest))

theorem actual_pair_openAttempt_integral (w:RenewalPhase) (i:ℤ) (origin dest:Bool) (h:ℝ)
    {g:RenewalReleaseState→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,g s∂pairAttemptTransport true w i origin h dest)=
      ∑'j:ℤ,∫⁻t in Ioo (0:ℝ) 1,
        pairLabelAttempt dest origin h (palmOnset w.1 j-palmOnset w.1 i-t)*g (pairOpenState w j dest t) := by
  rw [pairAttempt_lintegral true w i origin dest h hg,pairOpenAge_gate w i,
    lintegral_iUnion (pairOpenAge_measurable w i) (pairOpenAge_disjoint w i)]
  apply tsum_congr
  intro j
  let F (r:ℝ):=pairLabelAttempt dest origin h r*g (pairAgeState w i dest r)
  have hF:Measurable F := ((pairLabelAttempt_measurable dest origin).comp
    (measurable_const.prodMk measurable_id)).mul (hg.comp (pairAgeState_measurable w i dest))
  unfold pairOpenAge
  change (∫⁻r in Ioo (renewalOnset w j-renewalOnset w i-1) (renewalOnset w j-renewalOnset w i),F r)=_
  rw [lintegral_reflected_unit_interval _ hF]
  apply lintegral_congr
  intro t
  unfold F
  rw [pairAge_open_reflection]
  have he : renewalOnset w j-renewalOnset w i-t=palmOnset w.1 j-palmOnset w.1 i-t := by
    unfold renewalOnset;ring
  rw [he]

lemma pairLabelAttempt_nonpos (origin dest:Bool) (h:ℝ) {r:ℝ} (hr:r≤0) :
    pairLabelAttempt dest origin h r=0 := by
  unfold pairLabelAttempt
  split_ifs
  · exact pairStay_zero_nonpos h hr
  · exact pairCross_zero_nonpos h hr

lemma older_openAge_term_zero (w:RenewalPhase) (i j:ℤ) (hij : j ≤ i) (origin dest:Bool) (h:ℝ)
    {g:RenewalReleaseState→ℝ≥0∞} :
    (∫⁻ t in Ioo (0:ℝ) 1,pairLabelAttempt dest origin h (palmOnset w.1 j-palmOnset w.1 i-t)*
      g (pairOpenState w j dest t))=0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  have he : palmOnset w.1 j≤palmOnset w.1 i := (palmOnset_strictMono w.1).monotone hij
  rw [pairLabelAttempt_nonpos origin dest h (by linarith [ht.1]),zero_mul] <;> rfl

end Caloric.Actual
