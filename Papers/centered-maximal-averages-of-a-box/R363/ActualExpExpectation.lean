import R363.ActualMixture
import R363.ActualPrimitiveCalc
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

def maskedSum {d:ℕ} (J:Finset (Fin d)) (y:Fin d→ℝ):ℝ:=∑ i:Fin d,maskLoss J y i
lemma maskedSum_continuous {d:ℕ} (J:Finset (Fin d)):Continuous (maskedSum J):=by
  unfold maskedSum maskLoss
  apply continuous_finset_sum
  intro i _
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

def expExpectation {d:ℕ} (J:Finset (Fin d)) (g:ℝ→ℝ) (u:ℝ):ℝ:=
  ∫ y,g (u+maskedSum J y) ∂independentExp d

def testPrimitive (g:ℝ→ℝ) (u:ℝ):ℝ:=∫ x in (0:ℝ)..u,g x

lemma testPrimitive_cont {g:ℝ→ℝ} (hg:Continuous g):Continuous (testPrimitive g):=
  intervalIntegral.continuous_primitive (fun a b=>hg.intervalIntegrable a b) 0
lemma testPrimitive_hasDerivAt {g:ℝ→ℝ} (hg:Continuous g) (u:ℝ):HasDerivAt (testPrimitive g) (g u) u:=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 u)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma testPrimitive_bounded {g:ℝ→ℝ} (hg:Continuous g) (hc:HasCompactSupport g):
    ∀ u,‖testPrimitive g u‖≤∫ x,‖g x‖:=by
  intro u
  have hI:Integrable g:=hg.integrable_of_hasCompactSupport hc
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hI.norm (Eventually.of_forall fun _=>norm_nonneg _))

lemma expExpectation_integrable {d:ℕ} (J:Finset (Fin d)) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ u,‖g u‖≤M) (u:ℝ):
    Integrable (fun y=>g (u+maskedSum J y)) (independentExp d):=by
  letI:=independentExp_prob d
  apply boundedMeasurable_integrable ((hg.comp (continuous_const.add (maskedSum_continuous J))).measurable) ((norm_nonneg _).trans (hM 0))
  intro x;exact hM _

lemma expExpectation_continuous {d:ℕ} (J:Finset (Fin d)) {g:ℝ→ℝ} (hg:Continuous g)
    {M:ℝ} (hM:∀ u,‖g u‖≤M):Continuous (expExpectation J g):=by
  letI:=independentExp_prob d
  unfold expExpectation
  apply continuous_of_dominated (bound:=fun _=>M)
  · intro u
    exact (hg.comp (continuous_const.add (maskedSum_continuous J))).aestronglyMeasurable
  · intro u
    exact Eventually.of_forall fun _=>hM _
  · exact integrable_const M
  · exact Eventually.of_forall fun _=>hg.comp (continuous_id.add continuous_const)

lemma expExpectation_hasDerivAt {d:ℕ} (J:Finset (Fin d)) {g:ℝ→ℝ} (hg:Continuous g)
    (hc:HasCompactSupport g) (u:ℝ):HasDerivAt (expExpectation J (testPrimitive g)) (expExpectation J g u) u:=by
  letI:=independentExp_prob d
  obtain ⟨M,hM⟩:=hg.bounded_above_of_compact_support hc
  have hG:=testPrimitive_cont hg
  have hGb:=testPrimitive_bounded hg hc
  unfold expExpectation
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=independentExp d)
    (F:=fun u y=>testPrimitive g (u+maskedSum J y)) (F':=fun u y=>g (u+maskedSum J y)) (x₀:=u)
    (bound:=fun _=>M) (ε:=1) (by norm_num)
    (Eventually.of_forall fun v=>(hG.comp (continuous_const.add (maskedSum_continuous J))).aestronglyMeasurable)
    (expExpectation_integrable J hG hGb u)
    ((hg.comp (continuous_const.add (maskedSum_continuous J))).aestronglyMeasurable)
    (Eventually.of_forall fun y v _=>hM _)
    (integrable_const M)
    (Eventually.of_forall fun y v _=>by
      simpa only [mul_one] using (testPrimitive_hasDerivAt hg (v+maskedSum J y)).comp v ((hasDerivAt_id v).add_const (maskedSum J y)))
  exact H.2

lemma expExpectation_primitive {d:ℕ} (J:Finset (Fin d)) {g:ℝ→ℝ} (hg:Continuous g)
    (hc:HasCompactSupport g):Primitive (expExpectation J (testPrimitive g)) (expExpectation J g):=by
  obtain ⟨M,hM⟩:=hg.bounded_above_of_compact_support hc
  exact Primitive.of_cont_deriv (expExpectation_continuous J hg hM) (expExpectation_hasDerivAt J hg hc)

end
end R363
