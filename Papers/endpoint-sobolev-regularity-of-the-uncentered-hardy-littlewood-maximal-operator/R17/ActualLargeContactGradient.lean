import R17.ActualMaxContactZero
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ}[Nonempty (Fin d)]

lemma large_contact_gradient {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hN:∀y,0≤g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),∀ k:ℕ,
      actualMaxReal α g x=largeMax α (R136.dyadicRadius k) g x →
      DifferentiableAt ℝ (largeMax α (R136.dyadicRadius k) g) x ∧
      H x=gradient (largeMax α (R136.dyadicRadius k) g) x:=by
  let G:=densityPolar volume F hmF hF.1 hF.2
  apply ae_all_iff.mpr
  intro k
  let t:=R136.dyadicRadius k
  let L:=largeMax α t g
  have ht:0<t:=R136.dyadicRadius_pos _
  have hL:=largeMax_lipschitz ht hα.le hg G
  have hOne(m:ℕ):∀ᵐx∂(volume:Measure (X d)),x∈ball (0:X d) ((m:ℝ)+1)→
      actualMaxReal α g x=L x→H x=gradient L x:=by
    obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
      (isCompact_closedBall (0:X d) ((m:ℝ)+1)) isOpen_univ (subset_univ _)
    obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
    let B:ℝ:=(∫y,|g y|)/(volume (ball (0:X d) t)).toReal
    have hB:0≤B:=by positivity
    let w:=fun x=>φ x*L x
    have hw:=lipschitz_product_bounded hC hL zero_le_one hB
      (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2)
      (largeMax_uniform_bound ht hα.le hg hN)
    have hwK:HasCompactSupport w:=hK.mul_right
    have hwW:=weakGradient_compact_lipschitz hw hwK
    let A:Set (X d):={x|actualMaxReal α g x=L x} ∩ ball 0 ((m:ℝ)+1)
    have hA:MeasurableSet A:=(measurableSet_eq_fun (actualMaxReal_measurable hα.le g) hL.continuous.measurable).inter measurableSet_ball
    have he(x:X d)(hx:x∈ball (0:X d) ((m:ℝ)+1)):w x=L x:=by
      unfold w
      rw [hOne x (ball_subset_closedBall hx),one_mul]
    have HC:=weakGradient_eq_on_contact hUloc (hw.continuous.integrable_of_hasCompactSupport hwK).locallyIntegrable
      hH hwW hmH (show Measurable (gradient w) from (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ w)) hA
      (ae_restrict_of_forall_mem hA fun x hx=>hx.1.trans (he x hx.2).symm)
    filter_upwards [(ae_restrict_iff' hA).mp HC] with x hx hxB hxC
    have hF:=hx ⟨hxC,hxB⟩
    have hEq:w=ᶠ[𝓝 x] L:=Filter.Eventually.mono (isOpen_ball.mem_nhds hxB) (fun y hy=>he y hy)
    have hg':gradient w x=gradient L x:=by
      unfold gradient
      rw [hEq.fderiv_eq]
    exact hF.trans hg'
  filter_upwards [ae_all_iff.mpr hOne,hL.ae_differentiableAt (μ:=volume)] with x hx hD hEq
  refine ⟨hD,?_⟩
  obtain ⟨m,hm⟩:=exists_nat_gt ‖x‖
  exact hx m (by rw [mem_ball,dist_zero_right];linarith) hEq

lemma largeMax_mono_threshold {α s t:ℝ}(hα:0≤α)(ht:0<t)(hts:t≤s)
    {g:X d→ℝ}(hg:Integrable g volume)(x:X d):largeMax α s g x≤largeMax α t g x:=by
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα (ht.trans_le hts) g x)
  rintro _ ⟨r,v,hr,hv,rfl⟩
  exact le_csSup (largeMax_bdd ht α hg x) ⟨r,v,hts.trans hr,hv,rfl⟩

lemma fderiv_sample_eq_of_largeContact {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)
    {α t r:ℝ}(ht:0<t)(htr:t≤r)(x z:X d)
    (hz:‖(α*r) • z‖≤α*r)
    (hd:DifferentiableAt ℝ (largeMax α t g) x)
    (hE:largeMax α t g x=ballAvg g (x+(α*r) • z) r):
    gradient (largeMax α t g) x=vectorBallAvg F (x+(α*r) • z) r:=by
  let c:=(α*r) • z
  let w:X d→ℝ:=fun y=>ballAvg g (y+c) r
  let L:=largeMax α t g
  let v:=vectorBallAvg F (x+c) r
  let e:X d→L[ℝ](X d×ℝ):=(ContinuousLinearMap.id ℝ (X d)).prod (0:X d→L[ℝ]ℝ)
  have hA:HasFDerivAt (fun y:X d=>(y+c,r)) e x:=by
    simpa only [e] using ((hasFDerivAt_id x).add_const c).prodMk (hasFDerivAt_const r x)
  have hW:HasFDerivAt w ((jointAvgDerivative F (x+c,r)).comp e) x:=by
    have H:=actual_ballAvg_joint_derivative hg hF (x+c,r) (ht.trans_le htr)
    exact H.comp x hA
  have hL:HasFDerivAt L (fderiv ℝ L x) x:=hd.hasFDerivAt
  have hMin:IsLocalMin (fun y=>L y-w y) x:=by
    apply Filter.Eventually.of_forall
    intro y
    change L x-w x≤L y-w y
    have hE':L x=w x:=hE
    have hB:w y≤L y:=largeMax_ge_avg ht hg y c htr hz
    rw [hE',sub_self]
    exact sub_nonneg.mpr hB
  have h0:=hMin.hasFDerivAt_eq_zero (hL.sub hW)
  have hEq:fderiv ℝ L x=(jointAvgDerivative F (x+c,r)).comp e:=sub_eq_zero.mp h0
  apply (InnerProductSpace.toDual ℝ (X d)).injective
  rw [gradient,LinearIsometryEquiv.apply_symm_apply,hEq]
  ext u
  change (jointAvgDerivative F (x+c,r)) (u,0)=@inner ℝ _ _ v u
  simp [jointAvgDerivative,avgDifferential_apply,v]

end
end R17
