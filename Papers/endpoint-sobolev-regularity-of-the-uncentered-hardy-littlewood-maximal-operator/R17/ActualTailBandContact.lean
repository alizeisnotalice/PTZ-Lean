import R17.OptimalRadiusTailPoint
import R17.ActualSmallCubeLocal
import R17.BVContactMassAC
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- A genuine maximizing small ball is still available in the signed
small-radius supremum. Equality holds at any finite maximal point,
with the exact same radius and center, no limiting selection. -/
lemma actual_max_smallBand_contact {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤g x)
    {α t r:ℝ}(hα:0≤α)(ht:0<t)(hr:0<r)(hrt:r≤t)(x z:X d)(hz:‖z‖≤1)
    (hFin:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)
    (hMax:ballAvg g (x+(α*r) • z) r=actualMaxReal α g x):
    signedBand (Ioc 0 t) α g x=actualMaxReal α g x:=by
  have hF:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤:=by
    simpa only [abs_of_nonneg (hN _)] using hFin
  have habs:=signedBand_abs_le_max hg (fun r hr=>hr.1) (show (Ioc (0:ℝ) t).Nonempty from ⟨t,ht,le_rfl⟩) hα x hF
  have hAbsEq:maxReal α (fun y=>|g y|) x=actualMaxReal α g x:=by
    unfold maxReal actualMaxReal
    simp only [abs_of_nonneg (hN _)]
  rw [hAbsEq] at habs
  apply le_antisymm ((le_abs_self _).trans habs)
  let p:ℝ×X d:=(r,-(α • z))
  have hp:p∈bandParam (Ioc 0 t) α:=by
    refine ⟨⟨hr,hrt⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖-(α • z)‖≤α
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hz hα).trans_eq (mul_one _)
  have hB:BddAbove (bandValue g x '' bandParam (Ioc 0 t) α):=by
    refine ⟨actualMaxReal α g x,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    have H:=signed_bandValue_abs_le_posMax hg (fun r hr=>hr.1) x hq hF
    rw [hAbsEq] at H
    exact (le_abs_self _).trans H
  have he:bandValue g x p=actualMaxReal α g x:=by
    unfold bandValue p
    rw [unitAvg_eq_ballAvg _ _ hr]
    -- rewrite exactly the chosen ball
    change ballAvg g (x-r • -(α • z)) r=actualMaxReal α g x
    rw [show x-r • -(α • z)=x+(α*r) • z by rw [smul_neg,sub_neg_eq_add,smul_smul,mul_comm]]
    exact hMax
  unfold signedBand
  rw [←he]
  exact le_csSup hB ⟨p,hp,rfl⟩

lemma actual_ballAvg_input_L1_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤g x)
    (c:X d){r:ℝ}(hr:0<r):
    ballAvg g c r≤(∫x,g x)/((volume (ball (0:X d) 1)).toReal*r^d):=by
  unfold ballAvg
  rw [volume_ball_scale c hr,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _),mul_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact setIntegral_le_integral hg (Eventually.of_forall hN)

/-- Intermediary a.e. data supplied by the actual maximizing-sample
derivative theorem. It records a real maximizing ball and its
differential, not the desired tail inequality. -/
def ActualTailMaximizerData (α:ℝ)(g:X d→ℝ)(H:X d→X d):Prop:=
  ∀ᵐ x ∂(volume:Measure (X d)),
    H x=0 ∨ ∃r:ℝ,0<r ∧∃z:X d,‖z‖≤1 ∧
      (ballAvg g (x+(α*r) • z) r=actualMaxReal α g x) ∧
      (∀s:ℝ,0<s→∀w:X d,‖w‖≤1→ballAvg g (x+(α*s) • w) s≤ballAvg g (x+(α*r) • z) r) ∧
      ∃q:ℝ,HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (avgDifferential (H x) q) (x+(α*r) • z,r)

lemma actual_tail_large_pair_bound {g:X d→ℝ}(hg:Integrable g volume)(hN:∀x,0≤g x)
    {a α r t:ℝ}(ha:0<a)(hα:a≤α)(ht:0<t)(hr:t≤r)
    (x z p:X d)(hB:‖p‖≤(d:ℝ)/(α*r)*ballAvg g (x+(α*r) • z) r):
    ‖p‖≤((d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/t^(d+1):=by
  have hα':0<α:=ha.trans_le hα
  have hr':0<r:=ht.trans_le hr
  have hω:=unitVolume_real_pos d
  have hI:0≤∫x,g x:=integral_nonneg hN
  refine hB.trans ?_
  calc
    _≤(d:ℝ)/(α*r)*((∫x,g x)/((volume (ball (0:X d) 1)).toReal*r^d)):=
      mul_le_mul_of_nonneg_left (actual_ballAvg_input_L1_bound hg hN _ hr') (by positivity)
    _=((d:ℝ)/(α*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/r^(d+1):=by
      rw [pow_succ]
      field_simp [hω.ne',hα'.ne',hr'.ne']
      <;> ring <;> simp
    _≤((d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal))*(∫x,g x)/t^(d+1):=by
      have H:(d:ℝ)/(α*(volume (ball (0:X d) 1)).toReal)≤(d:ℝ)/(a*(volume (ball (0:X d) 1)).toReal):=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hω) (mul_le_mul_of_nonneg_right hα hω.le)
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H hI) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht.le hr _))

end
end R17
