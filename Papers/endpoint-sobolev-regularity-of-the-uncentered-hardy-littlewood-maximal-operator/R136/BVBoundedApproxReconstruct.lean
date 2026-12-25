import R136.BVDenseSuperlevels
import R136.BVApproxValueOrder
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma local_abs_sub_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (L:ℝ):
    LocallyIntegrable (fun y=>|u y-L|) volume:=by
  simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp ((hu.sub (locallyIntegrable_const L)).locallyIntegrableOn univ).norm

lemma realBallMean_nonnegative {d:ℕ} {u:BVSpace d→ℝ} (hu:∀y,0≤u y) (x:BVSpace d) (r:ℝ):
    0≤realBallMean u x r:=mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hu)

lemma strong_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):
    Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal=
      realBallMean (fun y=>|u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr,ENNReal.toReal_ofReal (realBallMean_nonnegative (fun _=>abs_nonneg _) x r)]
  have HT: Tendsto (fun r=>(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  exact HT.congr' H

lemma strong_of_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0)):
    strongApproxValue u x L:=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)=
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr).symm
  have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact HT.congr' H

lemma realBallMean_affine_bound {d:ℕ} {a b z:BVSpace d→ℝ}
    (ha:LocallyIntegrable a volume) (hb:LocallyIntegrable b volume) (hz:LocallyIntegrable z volume)
    (c M:ℝ) (h:∀y,z y≤c+M*(a y+b y)) (x:BVSpace d) {r:ℝ} (hr:0<r):
    realBallMean z x r≤c+M*(realBallMean a x r+realBallMean b x r):=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hIa:Integrable a μ:=localIntegrable_ball ha x r
  have hIb:Integrable b μ:=localIntegrable_ball hb x r
  have hIz:Integrable z μ:=localIntegrable_ball hz x r
  have H:∫ y,z y ∂μ ≤ ∫ y,c+M*(a y+b y) ∂μ:=
    integral_mono hIz ((integrable_const _).add ((hIa.add hIb).const_mul _)) h
  unfold realBallMean
  change V⁻¹*(∫ y,z y ∂μ)≤c+M*(V⁻¹*(∫ y,a y ∂μ)+V⁻¹*(∫ y,b y ∂μ))
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hV.le)).trans_eq ?_
  change V⁻¹*(∫ y,c+M*(a+b) y ∂μ)=_
  rw [integral_add (integrable_const _) ((hIa.add hIb).const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,
    integral_const_mul]
  change V⁻¹*(V*c+M*(∫ y,a y+b y ∂μ))=_
  rw [integral_add hIa hIb]
  change V⁻¹*(V*c+M*((∫ y,a y ∂μ)+(∫ y,b y ∂μ)))=_
  field_simp [hV.ne']
  ring

/-- Countably dense superlevel strong density zero/one reconstructs a finite
strong approximate value for every bounded, locally integrable real function. -/
theorem strong_approx_of_dense_bounded_levels {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {M:ℝ} (hM:0≤M) (hb:∀y,|u y|≤M) (x:BVSpace d)
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    (hLevel:∀ i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
      strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hbelow(i:ι) (hi:t i< -M):t i∈S:=by
    refine ⟨i,rfl,?_⟩
    have H:superlevelIndicator u (t i)=fun _=>1:=by
      funext y
      unfold superlevelIndicator
      rw [if_pos (hi.trans_le (abs_le.mp (hb y)).1)]
    rw [H]
    exact strongApproxValue_const x 1
  have hS:S.Nonempty:=by
    obtain ⟨i,hi1,hi2⟩:=hDense (-M-2) (-M-1) (by linarith)
    exact ⟨t i,hbelow i (hi2.trans (by linarith))⟩
  have hUpper:∀s∈S,s≤M:=by
    rintro s ⟨i,his,hi⟩
    by_contra hn
    have H:superlevelIndicator u (t i)=fun _=>0:=by
      funext y
      unfold superlevelIndicator
      rw [if_neg (not_lt_of_ge ((abs_le.mp (hb y)).2.trans (by linarith)))]
    rw [H] at hi
    have HC:=strongApproxValue_order (locallyIntegrable_const (0:ℝ)) (fun _=>le_rfl)
      hi (strongApproxValue_const x 0)
    norm_num at HC
  have hSM:BddAbove S:=⟨M,hUpper⟩
  let L:=sSup S
  have hLM:L≤M:=csSup_le hS hUpper
  have hLM':-M≤L:=by
    by_contra hn
    have hlt:L< -M:=lt_of_not_ge hn
    obtain ⟨i,hi1,hi2⟩:=hDense L (-M) hlt
    exact (not_lt_of_ge (le_csSup hSM (hbelow i hi2))) hi1
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun r=>ha.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb'
    let ε:ℝ:=b/2
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsL⟩:=exists_lt_of_lt_csSup hS (sub_lt_self L hε)
    obtain ⟨i,his,hI⟩:=hs
    obtain ⟨j,hjL,hj⟩:=hDense L (L+ε) (lt_add_of_pos_right L hε)
    have hJ:strongApproxValue (superlevelIndicator u (t j)) x 0:=by
      rcases hLevel j with h|h
      · exact h
      · exact (not_lt_of_ge (le_csSup hSM (show t j∈S from ⟨j,rfl,h⟩)) hjL).elim
    let e1:=fun y=>|superlevelIndicator u (t i) y-1|
    let e2:=fun y=>|superlevelIndicator u (t j) y-0|
    have h1:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t i)) hI
    have h2:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t j)) hJ
    have hBox(y:BVSpace d):|u y-L|≤ε+2*M*(e1 y+e2 y):=by
      by_cases hi:t i<u y
      · by_cases hj':t j<u y
        · have H1:0≤e1 y:=abs_nonneg _
          have H2:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          have H3:|u y-L|≤2*M:=by
            rw [abs_le]
            constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
          rw [H2]
          nlinarith [mul_nonneg hM H1]
        · have H1:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          exact H1.trans (le_add_of_nonneg_right (by unfold e1 e2;positivity))
      · have H1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        have H2:0≤e2 y:=abs_nonneg _
        have H3:|u y-L|≤2*M:=by
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
        rw [H1]
        nlinarith [mul_nonneg hM H2]
    have HT:Tendsto (fun r=>ε+2*M*(realBallMean e1 x r+realBallMean e2 x r)) (𝓝[>] (0:ℝ)) (𝓝 ε):=by
      simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x:=ε)).add
        ((tendsto_const_nhds (x:=2*M)).mul (h1.add h2))
    filter_upwards [HT.eventually (Iio_mem_nhds (show ε<b by unfold ε;linarith)),self_mem_nhdsWithin] with r hr hr0
    exact (realBallMean_affine_bound (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 1)
      (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 0) (local_abs_sub_integrable hu L)
      ε (2*M) hBox x hr0).trans_lt hr

end
end R136
