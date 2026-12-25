import R466.ActualFiniteSignedTests
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

def hardyAtomicMeasure {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Measure (Fin d→ℂ):=
  Measure.sum (fun i=>ENNReal.ofReal (hardyWeight (z i)) • Measure.dirac (z i))

theorem hardy_atomic_measure_apply_measurable {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ)
    (A:Set (Fin d→ℂ)) (hA:MeasurableSet A):
    hardyAtomicMeasure z A=∑' i,if z i∈A then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  rw [hardyAtomicMeasure,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [Measure.smul_apply,Measure.dirac_apply' _ hA,smul_eq_mul]
  by_cases hi:z i∈A <;> simp [hi]

/-- Genuine atomic measure identity on every set, even if its ambient tent
definition has not been separately proved Borel. The common support is countable. -/
theorem hardy_atomic_measure_apply {ι:Type u} [Countable ι] {d:ℕ} (z:ι→Fin d→ℂ)
    (A:Set (Fin d→ℂ)):
    hardyAtomicMeasure z A=∑' i,if z i∈A then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  let R:Set (Fin d→ℂ):=range z
  have hR:R.Countable:=countable_range z
  have hnull:hardyAtomicMeasure z Rᶜ=0:=by
    rw [hardy_atomic_measure_apply_measurable z _ hR.measurableSet.compl]
    simp [R]
  have hAR:MeasurableSet (A∩R):=(hR.mono inter_subset_right).measurableSet
  have H:hardyAtomicMeasure z A=hardyAtomicMeasure z (A∩R):=by
    apply le_antisymm
    · have hs:A⊆(A∩R)∪Rᶜ:=by intro x hx;by_cases h:x∈R <;> simp [hx,h]
      exact (measure_mono hs).trans ((measure_union_le _ _).trans_eq (by rw [hnull,add_zero]))
    · exact measure_mono inter_subset_left
  rw [H,hardy_atomic_measure_apply_measurable z _ hAR]
  simp [R]

/-- Actual Version 5 S(U). The full-circle arc permits every disk point
including zero; a proper positive-length arc permits only nonzero points
with its true angular and height conditions. -/
def actualTentSet {d:ℕ} (U:Set (Fin d→Torus1)):Set (Fin d→ℂ):=
  {w|w∈polydisc d 1∧∃ I:Fin d→CircleArc,arcRectangle I⊆U∧∀ j,
    (I j).carrier=univ ∨
      (w j≠0 ∧ volume.real (I j).carrier<1 ∧ ∃ a:Torus1,
        w j=(↑‖w j‖:ℂ)*circlePoint a∧a∈(I j).carrier∧1-‖w j‖≤volume.real (I j).carrier)}

theorem actualCircleAngle_unique (w:ℂ) (hw:w≠0) (a b:Torus1)
    (ha:w=(↑‖w‖:ℂ)*circlePoint a) (hb:w=(↑‖w‖:ℂ)*circlePoint b):a=b:=by
  have he:circlePoint a=circlePoint b:=mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)) (ha.symm.trans hb)
  have H:=circle_chord a b
  rw [he,sub_self,norm_zero] at H
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

theorem actualTentSet_implies_nodeInTent {d:ℕ} (U:Set (Fin d→Torus1)) (w:Fin d→ℂ)
    (θ:Fin d→Torus1) (hθ:∀ j,w j=(↑‖w j‖:ℂ)*circlePoint (θ j))
    (hw:w∈actualTentSet U):nodeInTent U w θ:=by
  rcases hw with ⟨hdisc,I,hI,hT⟩
  refine ⟨I,hI,?_⟩
  intro j
  rcases hT j with hfull|⟨hNZ,hproper,a,ha,haI,hheight⟩
  · rw [hfull]
    refine ⟨mem_univ _,?_⟩
    rw [Measure.real,AddCircle.measure_univ,ENNReal.toReal_ofReal (by norm_num)]
    linarith [norm_nonneg (w j)]
  · have he:a=θ j:=actualCircleAngle_unique _ hNZ _ _ ha (hθ j)
    exact ⟨by rwa [←he],hheight⟩

theorem hardy_atomic_measure_tent_le {ι:Type u} [Countable ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (U:Set (Fin d→Torus1)):
    hardyAtomicMeasure z (actualTentSet U)≤
      ∑' i,if nodeInTent U (z i) (θ i) then ENNReal.ofReal (hardyWeight (z i)) else 0:=by
  rw [hardy_atomic_measure_apply]
  apply ENNReal.tsum_le_tsum
  intro i
  split
  · rw [if_pos (actualTentSet_implies_nodeInTent U (z i) (θ i) (hθ i) ‹_›)]
  · exact zero_le _

/-- The exact three main conclusions: actual open-set atomic measure estimate,
all positive analytic exponents (including quasi-Banach H^s), and all harmonic
s>1. Uniform C across analytic s is stronger than the paper's quantifier. -/
def HardyCarlesonConclusions {ι:Type u} {d:ℕ} (z:ι→Fin d→ℂ):Prop:=
  (∃ C:ℝ≥0∞,C≠∞∧∀ U:Set (Fin d→Torus1),IsOpen U→
    hardyAtomicMeasure z (actualTentSet U)≤C*torusMeasure d U) ∧
  (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f) ∧
  (∀ s:ℝ,1<s→∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,PolydiscHarmonic f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f)

theorem hardy_carleson_conclusions_from_packing {ι:Type u} [Countable ι] {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞) (hP:P≠∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i))):
    HardyCarlesonConclusions z:=by
  let K:ℝ≥0∞:=P*(((ENNReal.ofReal (2+2*(2:ℝ)^N))*4^2)^d)^2*(32:ℝ≥0∞)^d
  have hK:K≠∞:=by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (by norm_num))))))
      (ENNReal.pow_ne_top (by norm_num))
  let C:ℝ≥0∞:=P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (ENNReal.pow_ne_top (by norm_num))
  refine ⟨⟨K,hK,?_⟩,⟨C,hC,?_⟩,?_⟩
  · intro U hU
    exact (hardy_atomic_measure_tent_le z θ hθ U).trans (all_open_tent_mass N z (fun i j=>hz i j) θ P hPack U hU.measurableSet)
  · exact fun s hs f hf=>hardy_analytic_embedding_from_packing z hz θ hθ N P hPack s hs f hf
  · intro s hs
    let D:ℝ≥0∞:=P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
      (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d
    have hD:D≠∞:=by
      unfold D
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
        (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))) ?_
      apply ENNReal.pow_ne_top
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
    exact ⟨D,hD,fun f hf=>hardy_harmonic_embedding_from_packing z hz θ hθ N P hPack s hs f hf⟩

/-- Version 5 Theorem 1.1, with all original conclusions in one theorem,
on every finite/countable actual node sequence; ordinary analyticity and the
standard local mean-value definition of separate harmonicity are used. -/
theorem R466_theorem_1_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hSI:SimplyInterpolating (p:=p) z):
    HardyCarlesonConclusions z∧UniversallyInterpolating (p:=p) z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  exact ⟨hardy_carleson_conclusions_from_packing z hz θ hθ N (ENNReal.ofReal P) ENNReal.ofReal_ne_top hPack,
    (hardySI_analytic_and_universal hd hp z hz hSI).2⟩

/-- Version 5 Proposition 5.1: either finite signed infimum-cost premise,
with constants independent of J, implies all embeddings and the open-set
condition, but not surjectivity of the infinite trace. -/
theorem R466_proposition_5_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hinj:Function.Injective z)
    (hTests:FiniteSignFractionCondition (p:=p) z∨FiniteSignMomentCondition (p:=p) z):
    HardyCarlesonConclusions z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardy_receiver_packing_from_finite_tests hd hp z hz hinj θ hθ hTests
  exact hardy_carleson_conclusions_from_packing z hz θ hθ N (ENNReal.ofReal P) ENNReal.ofReal_ne_top hPack

end
end R466
