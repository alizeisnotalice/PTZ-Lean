import R17.ActualMaxContactZero
import R17.ActualTailBandContact
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma offset_admissible {α r:ℝ}(hα:0≤α)(hr:0<r){z:X d}(hz:‖z‖≤1):
    ‖(α*r) • z‖≤α*r:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα hr.le)]
  simpa using mul_le_mul_of_nonneg_left hz (mul_nonneg hα hr.le)

lemma offset_unit_repr {α r:ℝ}(hα:0<α)(hr:0<r){v:X d}(hv:‖v‖≤α*r):
    ∃z:X d,‖z‖≤1 ∧ (α*r) • z=v:=by
  have hP:=mul_pos hα hr
  refine ⟨(α*r)⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hP]
    exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hP.le)).trans_eq (inv_mul_cancel₀ hP.ne')
  · rw [smul_smul,mul_inv_cancel₀ hP.ne',one_smul]

lemma actual_sample_le_max {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    {α r:ℝ}(hα:0≤α)(hr:0<r)(x z:X d)(hz:‖z‖≤1)
    (hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    ballAvg g (x+(α*r) • z) r≤actualMaxReal α g x:=by
  have H:=posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) hr
    (show dist (x+(α*r) • z) x≤α*r from by rw [dist_eq_norm,add_sub_cancel_left];exact offset_admissible hα hr hz)
  rw [posBallAvg_real hg hN _ hr] at H
  have h0:0≤ballAvg g (x+(α*r) • z) r:=div_nonneg (integral_nonneg hN) ENNReal.toReal_nonneg
  simpa only [actualMaxReal,ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono hFin H

theorem strict_actual_maximizing_pair {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤g y)(hF:WeakGradient g F)
    {α:ℝ}(hα:0<α)(x:X d)(hL:strongApproxValue g x (g x))
    (hStrict:g x<actualMaxReal α g x):
    ∃r:ℝ,0<r ∧∃z:X d,‖z‖≤1 ∧
      ballAvg g (x+(α*r) • z) r=actualMaxReal α g x:=by
  let U:=actualMaxReal α g x
  have hU:0<U:=(hN x).trans_lt hStrict
  have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=(strong_input_max_finite hα.le hm hg hN hL).1
  have hStrict':ENNReal.ofReal (g x)<posMax α (fun y=>ENNReal.ofReal (g y)) x:=
    (ENNReal.ofReal_lt_iff_lt_toReal (hN x) hFin).mpr hStrict
  obtain ⟨k,hk⟩:=strict_contact_large_radius hα.le hm hg hN hL hStrict'
  let t:=R136.dyadicRadius k
  have ht:0<t:=R136.dyadicRadius_pos k
  let ω:ℝ:=(volume (ball (0:X d) 1)).toReal
  have hω:0<ω:=unitVolume_real_pos d
  let M:ℝ:=∫y,g y
  have hM:0≤M:=integral_nonneg hN
  let R:=max (max t 1) (M/(ω*(U/2))+1)
  have htR:t≤R:=(le_max_left _ _).trans (le_max_left _ _)
  have hR1:1≤R:=(le_max_right _ _).trans (le_max_left _ _)
  have hRpos:0<R:=ht.trans_le htR
  have hRtail:M/(ω*(U/2))<R:=lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hTail(s:ℝ)(hs:R<s)(v:X d):ballAvg g (x+v) s<U/2:=by
    have hs':0<s:=hRpos.trans hs
    have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
    have hpow:s≤s^d:=by
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
      rw [pow_succ']
      exact le_mul_of_one_le_right hs'.le (one_le_pow₀ (hR1.trans hs.le))
    have hB:=actual_ballAvg_input_L1_bound hg hN (x+v) hs'
    refine hB.trans_lt ?_
    change M/(ω*s^d)<U/2
    apply (div_lt_iff₀ (mul_pos hω (pow_pos hs' _))).mpr
    have h:= (div_lt_iff₀ (mul_pos hω (half_pos hU))).mp (hRtail.trans hs)
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hω.le (half_pos hU).le)]
  let K:Set (ℝ×X d):=Icc t R ×ˢ closedBall 0 1
  have hK:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKn:K.Nonempty:=⟨(t,0),⟨⟨le_rfl,htR⟩,by simp⟩⟩
  let f:ℝ×X d→ℝ:=fun p=>ballAvg g (x+(α*p.1) • p.2) p.1
  have hC:ContinuousOn f K:=by
    intro p hp
    have hpR:0<p.1:=ht.trans_le hp.1.1
    have hc:Continuous (fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1)):=(continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_snd)).prodMk continuous_fst
    have HF:ContinuousAt (fun z:X d×ℝ=>ballAvg g z.1 z.2) (x+(α*p.1) • p.2,p.1):=(actual_ballAvg_joint_derivative hg hF _ hpR).continuousAt
    change ContinuousWithinAt ((fun z:X d×ℝ=>ballAvg g z.1 z.2) ∘ (fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1))) K p
    exact (ContinuousAt.comp_of_eq (f:=fun p:ℝ×X d=>(x+(α*p.1) • p.2,p.1)) (x:=p) HF hc.continuousAt rfl).continuousWithinAt
  obtain ⟨p,hp,hpMax⟩:=hK.exists_isMaxOn hKn hC
  have hpr:0<p.1:=ht.trans_le hp.1.1
  have hpz:‖p.2‖≤1:=by simpa using hp.2
  have hLmax:largeMax α t g x≤ max (f p) (U/2):=by
    unfold largeMax
    apply csSup_le (largeMax_nonempty hα.le ht g x)
    rintro _ ⟨s,v,hs,hv,rfl⟩
    have hs':0<s:=ht.trans_le hs
    by_cases hsr:s≤R
    · obtain ⟨z,hz,he⟩:=offset_unit_repr hα hs' hv
      have hP:(s,z)∈K:=⟨⟨hs,hsr⟩,by simpa using hz⟩
      have H:=hpMax hP
      change ballAvg g (x+(α*s) • z) s≤f p at H
      rw [he] at H
      exact H.trans (le_max_left _ _)
    · exact (hTail s (lt_of_not_ge hsr) v).le.trans (le_max_right _ _)
  have hUP:U≤f p:=(le_max_iff.mp (show U≤ max (f p) (U/2) from hk.trans_le hLmax)).resolve_right (by linarith)
  refine ⟨p.1,hpr,p.2,hpz,le_antisymm ?_ hUP⟩
  exact actual_sample_le_max hg hN hα.le hpr x p.2 hpz hFin

end
end R17
