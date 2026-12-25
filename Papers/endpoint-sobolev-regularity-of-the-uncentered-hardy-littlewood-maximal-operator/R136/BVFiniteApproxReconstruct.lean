import R136.BVInfiniteApproxNull
import R136.BVMeanOscillationDiffuse
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma strong_indicator_one_of_le {d:ℕ} {f g:BVSpace d→ℝ} {x:BVSpace d}
    (hfg:∀ y,f y≤g y) (hf:∀ y,f y≤1) (hg:∀ y,g y≤1)
    (h:strongApproxValue f x 1):strongApproxValue g x 1:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le _)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_right'
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |g y-1|≤ENNReal.ofReal |f y-1|
  rw [abs_of_nonpos (sub_nonpos.mpr (hg y)),abs_of_nonpos (sub_nonpos.mpr (hf y))]
  exact ENNReal.ofReal_le_ofReal (by linarith [hfg y])

lemma superlevel_bounds {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (y:BVSpace d):
    0≤superlevelIndicator u t y ∧ superlevelIndicator u t y≤1:=by
  unfold superlevelIndicator
  split_ifs <;> norm_num

lemma superlevel_mono {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (hst:s≤t) (y:BVSpace d):
    superlevelIndicator u t y≤superlevelIndicator u s y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  exact (h2 (hst.trans_lt h1)).elim

lemma superlevel_complement_strong_one {d:ℕ} {u:BVSpace d→ℝ} {t:ℝ} {x:BVSpace d}
    (h:strongApproxValue (superlevelIndicator u t) x 0):
    strongApproxValue (fun y=>1-superlevelIndicator u t y) x 1:=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [show 1-superlevelIndicator u t y-1= -superlevelIndicator u t y by ring,abs_neg,_root_.sub_zero]

lemma superlevel_neg_dominates_complement {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (h:s< -t) (y:BVSpace d):
    1-superlevelIndicator u s y≤superlevelIndicator (fun z=> -u z) t y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  change ¬t < -u y at h2
  linarith

lemma realBallMean_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0<r) (c:ℝ):
    realBallMean (fun _=>c) x r=c:=by
  unfold realBallMean
  rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,←mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume x hr).ne',measure_ball_lt_top.ne⟩),one_mul]

lemma realBallMean_scaled_sum {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hg:LocallyIntegrable g volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ):
    realBallMean (fun y=>C*(f y+g y)) x r=C*(realBallMean f x r+realBallMean g x r):=by
  unfold realBallMean
  rw [integral_const_mul,integral_add (localIntegrable_ball hf x r) (localIntegrable_ball hg x r)]
  ring

/-- Dense threshold limits, exclusion of the two extended infinite values,
and actual mean oscillation vanishing reconstruct a finite strong value for
an arbitrary (not necessarily bounded) locally integrable function. -/
theorem strong_approx_of_dense_finite_levels {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (x:BVSpace d)
    (hPlus:x∉approxPlusInfinity u) (hMinus:x∉approxPlusInfinity (fun y=> -u y))
    (hOsc:Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0))
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    (hLevel:∀i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hS:S.Nonempty:=by
    by_contra hn
    apply hMinus
    intro a
    obtain ⟨i,hi1,hi2⟩:=hDense (-a-1) (-a) (by linarith)
    have Hi:strongApproxValue (superlevelIndicator u (t i)) x 0:=by
      rcases hLevel i with h|h
      · exact h
      · exact (hn ⟨t i,i,rfl,h⟩).elim
    exact strong_indicator_one_of_le (superlevel_neg_dominates_complement u hi2)
      (fun y=>sub_le_self _ (superlevel_bounds u (t i) y).1)
      (fun y=>(superlevel_bounds (fun z=> -u z) a y).2) (superlevel_complement_strong_one Hi)
  have hSM:BddAbove S:=by
    by_contra hn
    apply hPlus
    intro a
    obtain ⟨b,hb,hba⟩:=not_bddAbove_iff.mp hn a
    obtain ⟨i,his,hI⟩:=hb
    exact strong_indicator_one_of_le (superlevel_mono u (show a≤t i by linarith))
      (fun y=>(superlevel_bounds u (t i) y).2) (fun y=>(superlevel_bounds u a y).2) hI
  let L:=sSup S
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb
    let ε:ℝ:=b/8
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
    have he1:LocallyIntegrable e1 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have he2:LocallyIntegrable e2 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have Hb:Tendsto (fun r=>realBallMean e1 x r+realBallMean e2 x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa only [add_zero] using h1.add h2
    filter_upwards [Hb.eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2)),
      hOsc.eventually (Iio_mem_nhds hε),self_mem_nhdsWithin] with r hrBad hrOsc hr
    let p:=realBallMean u x r
    let P:=|p-L|
    let a:=fun y=>|u y-p|
    let e:=fun y=>P*(e1 y+e2 y)
    have ha:LocallyIntegrable a volume:=local_abs_sub_integrable hu p
    have he:LocallyIntegrable e volume:=(he1.add he2).smul P
    have hbox(y:BVSpace d):P≤ ε+1*(a y+e y):=by
      have hP:0≤P:=abs_nonneg _
      by_cases hi:t i<u y
      · by_cases hj':t j<u y
        · have Hb1:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          unfold e
          rw [Hb1,one_mul]
          nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t i) y-1)),show 0≤a y from abs_nonneg _]
        · have HH:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          have Ht:P≤a y+|u y-L|:=by
            unfold P a
            calc
              |p-L|=|(p-u y)+(u y-L)|:=congrArg abs (by ring)
              _≤|p-u y|+|u y-L|:=abs_add_le _ _
              _=|u y-p|+|u y-L|:=by rw [abs_sub_comm p]
          have he0:0≤e y:=by unfold e e1 e2;positivity
          linarith
      · have Hb1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        unfold e
        rw [Hb1,one_mul]
        nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t j) y-0)),show 0≤a y from abs_nonneg _]
    have Hmean:=realBallMean_affine_bound ha he (locallyIntegrable_const P) ε 1 hbox x hr
    rw [realBallMean_const x hr,one_mul] at Hmean
    change P≤ε+(ballMeanOscillation u x r+realBallMean (fun y=>P*(e1 y+e2 y)) x r) at Hmean
    rw [realBallMean_scaled_sum he1 he2 x r P] at Hmean
    have hPbound:P<b/2:=by
      have Hbad:0≤P*(1/2-(realBallMean e1 x r+realBallMean e2 x r)):=mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hrBad.le)
      unfold ε at hrOsc Hmean
      nlinarith
    have Htri(y:BVSpace d):|u y-L|≤P+1*(a y+0):=by
      unfold a P
      calc
        |u y-L|=|(u y-p)+(p-L)|:=congrArg abs (by ring)
        _≤|u y-p|+|p-L|:=abs_add_le _ _
        _=_:=by ring
    have Hmean2:=realBallMean_affine_bound ha (locallyIntegrable_const 0) (local_abs_sub_integrable hu L) P 1 Htri x hr
    rw [realBallMean_const x hr 0,add_zero,one_mul] at Hmean2
    unfold ε at hrOsc
    exact Hmean2.trans_lt (by change P+ballMeanOscillation u x r<b;linarith)

end
end R136
