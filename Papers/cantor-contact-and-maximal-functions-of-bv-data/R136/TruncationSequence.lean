import R136.ActualTruncation
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma test_action_indicator_same {d:ℕ} (f φ:BVSpace d→ℝ) (v:BVSpace d)
    {D:Set (BVSpace d)} (hs:tsupport φ⊆D):
    (∫ x,(D.indicator f) x*fderiv ℝ φ x v)=(∫ x,f x*fderiv ℝ φ x v) :=by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change D.indicator f x*fderiv ℝ φ x v=f x*fderiv ℝ φ x v
  by_cases hx:x∈D
  · simp [hx]
  · rw [indicator_of_notMem hx,fderiv_of_notMem_tsupport ℝ (fun ht=>hx (hs ht))]
    simp

lemma hardMin_integrable_indicator {d:ℕ} {u:BVSpace d→ℝ} {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (hDt:volume D<⊤) (hu:IntegrableOn u D volume) (l:ℝ):
    Integrable (D.indicator (fun x=>min (u x) l)) volume:=by
  rw [integrable_indicator_iff hD]
  letI:IsFiniteMeasure (volume.restrict D):=⟨by simpa using hDt⟩
  have H:Integrable (fun x=>|u x|+|min 0 l|) (volume.restrict D):=hu.norm.add (integrable_const _)
  apply H.mono' ((hardMin_lipschitz l).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  calc
    ‖min (u x) l‖=|(min (u x) l-min 0 l)+min 0 l|:=by rw [Real.norm_eq_abs,sub_add_cancel]
    _ ≤ |min (u x) l-min 0 l|+|min 0 l|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_right (lipOne_abs_sub (hardMin_lipschitz l) (u x) 0) |min 0 l|

lemma hardMin_indicator_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hDt:volume D<⊤)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0)) (l:ℝ):
    Tendsto (fun n=>∫ x,‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  have heq:(fun x=>‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖)=
      D.indicator (fun x=>‖min (us n x) l-min (u x) l‖) :=by
    funext x;by_cases hx:x∈D <;> simp [hx]
  rw [heq,integral_indicator hD]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm
  apply Eventually.of_forall
  intro x
  exact lipOne_abs_sub (hardMin_lipschitz l) (us n x) (u x)

/-- Actual truncation stability from the manuscript §2, without assuming a
truncation inequality. Inputs are globally locally integrable with genuine
finite global distribution gradients; the convergence is only local on D. -/
theorem truncation_under_local_L1_convergence {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (x:BVSpace d) {R:ℝ} (hR:0<R)
    (husloc:∀ n,LocallyIntegrable (us n) volume) (G:∀ n,PolarGradient univ (us n))
    (hu:IntegrableOn u (ball x R) volume) (hus:∀ n,IntegrableOn (us n) (ball x R) volume)
    (hT:Tendsto (fun n=>∫ y in ball x R,‖us n y-u y‖) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (l:ℝ)
    (hgood:∀ᶠ n:ℕ in atTop,∀ y∈A n,∃ L:ℝ,l  ≤  L ∧ strongApproxValue (us n) y L)
    (hbad:Tendsto (fun n=>(G n).mass (ball x R\A n)) atTop (𝓝 0)):
    ∃ c:ℝ,(fun y=>min (u y) l)=ᵐ[volume.restrict (ball x R)]fun _=>c :=by
  let D:=ball x R
  let f:=D.indicator (fun y=>min (u y) l)
  let fs:=fun n=>D.indicator (fun y=>min (us n y) l)
  have fI:Integrable f volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top hu l
  have fsI(n:ℕ):Integrable (fs n) volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top (hus n) l
  have fT:Tendsto (fun n=>∫ y,‖fs n y-f y‖) atTop (𝓝 0):=
    hardMin_indicator_L1_tendsto measurableSet_ball measure_ball_lt_top hu hus hT l
  have hz:zeroDistributionOn D f:=by
    intro φ hφ hK hs v
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
    have hB':∀ y,|φ y|  ≤  B:=fun y=>by simpa [Real.norm_eq_abs] using hB y
    have Hleft:=distribution_test_continuous_L1 fI fsI fT φ hφ hK v
    have Hzero:Tendsto (fun n=>ENNReal.ofReal |∫ y,fs n y*fderiv ℝ φ y v|) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h:=fun n=>ENNReal.ofReal ‖v‖*(ENNReal.ofReal B*(G n).mass (D\A n))) _ (Eventually.of_forall fun _=>zero_le _) _
      · have H:=(ENNReal.continuous_const_mul (a:=ENNReal.ofReal B) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hbad
        simpa using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
      · filter_upwards [hgood] with n hn
        change ENNReal.ofReal |∫ y,D.indicator (fun y=>min (us n y) l) y*fderiv ℝ φ y v|  ≤  _
        rw [test_action_indicator_same _ _ _ hs]
        exact hardMin_action_bound (husloc n) (G n) measurableSet_ball (hA n) hn φ hφ hK hs hB' v
    have H:=tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hleft.abs) Hzero
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp H) (abs_nonneg _))
  obtain ⟨c,hc⟩:=zeroDistribution_const_ball fI.locallyIntegrable x hR hz
  refine ⟨c,?_⟩
  filter_upwards [hc,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=x) (ε:=R))] with y hcy hy
  simpa [f,D,hy] using hcy

end
end R136
