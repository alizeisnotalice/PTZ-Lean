import R324.ActualShortAngularAtomsLp
import R324.ActualAngularTailCutoff
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma circularConvolution_kernel_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    circularConvolution (K+L) R f x=circularConvolution K R f x+circularConvolution L R f x:=by
  have hi:∀Q:Circle→ℂ,Integrable Q circleProb→Integrable (fun z=>Q z*f (x-circularShift R z)) circleProb:=by
    intro Q hQ
    simpa only [mul_comm] using hQ.bdd_mul (hmf.comp (measurable_const.sub (circularShift_measurable R))).aestronglyMeasurable ⟨M,fun z=>hM _⟩
  unfold circularConvolution shiftConvolution
  simp only [Pi.add_apply,add_mul]
  exact integral_add (hi _ hK) (hi _ hL)
lemma shortAbsAmplitude_kernel_add {K L:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmL:Measurable L)(hL:Integrable L circleProb)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude (K+L) R f x≤shortAbsAmplitude K R f x+shortAbsAmplitude L R f x:=by
  unfold shortAbsAmplitude
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  rw [←lintegral_add_left hm]
  apply lintegral_mono
  intro t
  dsimp only
  rw [circularConvolution_kernel_add hK hL _ hmf hM]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
lemma shortAbsAmplitude_finite_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(R:ℝ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude K R f x≠⊤:=by
  rw [shortAbsAmplitude_eq_integral hmK hK R hmf hM]
  exact ENNReal.ofReal_ne_top
lemma shortVectorRoot_eq_real_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortVectorRoot K S (fun _=>f) x=ENNReal.ofReal (Real.sqrt (∑j∈S,(shortAbsAmplitude K ((2:ℝ)^j) f x).toReal^2)):=by
  unfold shortVectorRoot
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun j _=>sq_nonneg _)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (shortAbsAmplitude_finite_bounded hmK hK _ hmf hM x)]
lemma shortAbsAmplitude_kernel_sum {I:Type*}(T:Finset I)(K:I→Circle→ℂ)
    (hmK:∀i,Measurable (K i))(hK:∀i,Integrable (K i) circleProb)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortAbsAmplitude (fun z=>∑i∈T,K i z) R f x≤∑i∈T,shortAbsAmplitude (K i) R f x:=by
  induction T using Finset.induction_on with
  | empty=>simp [shortAbsAmplitude,circularConvolution,shiftConvolution]
  | @insert i T hi ih=>
    simp only [Finset.sum_insert hi]
    exact (shortAbsAmplitude_kernel_add (hmK i) (hK i) (Finset.measurable_sum _ (fun j _=>hmK j))
      (integrable_finset_sum _ (fun j _=>hK j)) _ hmf hM x).trans (add_le_add_left ih _)
theorem shortVectorRoot_kernel_sum_le {I:Type*}(T:Finset I)(K:I→Circle→ℂ)
    (hmK:∀i,Measurable (K i))(hK:∀i,Integrable (K i) circleProb)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    shortVectorRoot (fun z=>∑i∈T,K i z) S (fun _=>f) x≤
      ∑i∈T,shortVectorRoot (K i) S (fun _=>f) x:=by
  let a:=fun i (j:ℤ)=>(shortAbsAmplitude (K i) ((2:ℝ)^j) f x).toReal
  let b:=fun j:ℤ=>(shortAbsAmplitude (fun z=>∑i∈T,K i z) ((2:ℝ)^j) f x).toReal
  have hmQ:=Finset.measurable_sum T (fun i _=>hmK i)
  have hQ:=integrable_finset_sum T (fun i _=>hK i)
  have hPt:∀j,b j≤∑i∈T,a i j:=by
    intro j
    have hFin:(∑i∈T,shortAbsAmplitude (K i) ((2:ℝ)^j) f x)≠⊤:=
      ENNReal.sum_ne_top.mpr (fun i _=>shortAbsAmplitude_finite_bounded (hmK i) (hK i) _ hmf hM x)
    have hh:=ENNReal.toReal_mono hFin (shortAbsAmplitude_kernel_sum T K hmK hK ((2:ℝ)^j) hmf hM x)
    rw [ENNReal.toReal_sum (fun i _=>shortAbsAmplitude_finite_bounded (hmK i) (hK i) _ hmf hM x)] at hh
    exact hh
  have hTri:=finite_l2_triangle (J:=↥S) T (fun i j=>a i j.val)
  have he:(∑j:↥S,(∑i∈T,a i j.val)^2)=∑j∈S,(∑i∈T,a i j)^2:=Finset.sum_attach S (fun j:ℤ=>(∑i∈T,a i j)^2)
  have he2:∀i,(∑j:↥S,(a i j.val)^2)=∑j∈S,(a i j)^2:=fun i=>Finset.sum_attach S (fun j:ℤ=>(a i j)^2)
  rw [he] at hTri
  simp_rw [he2] at hTri
  have hReal:Real.sqrt (∑j∈S,(b j)^2)≤∑i∈T,Real.sqrt (∑j∈S,(a i j)^2):=
    (Real.sqrt_le_sqrt (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ ENNReal.toReal_nonneg (hPt j) 2))).trans hTri
  rw [shortVectorRoot_eq_real_bounded hmQ hQ S hmf hM]
  simp_rw [shortVectorRoot_eq_real_bounded (hmK _) (hK _) S hmf hM]
  unfold a b at hReal
  exact (ENNReal.ofReal_le_ofReal hReal).trans_eq (ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.sqrt_nonneg _))
lemma shortVectorRoot_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    Tendsto (fun n=>shortVectorRoot (angularAtom K (angularCutoff K n)) S (fun _=>f) x) atTop
      (𝓝 (shortVectorRoot K S (fun _=>f) x)):=by
  let Q:=fun n=>angularAtom K (angularCutoff K n)
  have hmQ:∀n,Measurable (Q n):=fun n=>angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:∀n,Integrable (Q n) circleProb:=fun n=>angularAtom_integrable hK (angularCutoff_measurable hmK n)
  have hL:∀n,(∫z,‖K z-Q n z‖ ∂circleProb)≤2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb:=by
    intro n
    have he:=angularAtom_cutoff_error hmK hK hZero n
    change (∫z,‖(fun z=>K z-Q n z) z‖ ∂circleProb)≤_
    rw [he]
    have hh:=angularAtom_L1 hK (angularCutoff_measurable hmK n).compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
  have hcd:∀n r,‖circularConvolution K r f x-circularConvolution (Q n) r f x‖≤
      M*(2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb):=by
    intro n r
    have hM0:0≤M:=(norm_nonneg (f x)).trans (hM x)
    have hSub:K= (fun z=>K z-Q n z)+Q n:=by funext z; simp
    have hEq:circularConvolution K r f x-circularConvolution (Q n) r f x=
      circularConvolution (fun z=>K z-Q n z) r f x:=by
      conv_lhs=>lhs;rw [hSub]
      change circularConvolution ((K-Q n)+Q n) r f x-circularConvolution (Q n) r f x=
        circularConvolution (K-Q n) r f x
      rw [circularConvolution_kernel_add (hK.sub (hQ n)) (hQ n) _ hmf hM]
      ring
    rw [hEq]
    exact (shiftConvolution_bound circleProb _ _ _ (hK.sub (hQ n)) (circularShift_measurable _) hmf hM x).trans (mul_le_mul_of_nonneg_left (hL n) hM0)
  have hApprox:∀r,Tendsto (fun n=>circularConvolution (Q n) r f x) atTop (𝓝 (circularConvolution K r f x)):=by
    intro r
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have ht:Tendsto (fun n=>M*(2*∫z,‖(angularCutoff K n)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
      simpa using ((angularCutoff_tail_norm_tendsto hmK hK).const_mul 2).const_mul M
    obtain ⟨N,hN⟩:=eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    exact ⟨N,fun n hn=>by rw [dist_eq_norm,norm_sub_rev];exact (hcd n r).trans_lt (hN n hn)⟩
  have hAmp:∀R,Tendsto (fun n=>shortAbsAmplitude (Q n) R f x) atTop (𝓝 (shortAbsAmplitude K R f x)):=by
    intro R
    simp_rw [shortAbsAmplitude_eq_integral (hmQ _) (hQ _) R hmf hM x,shortAbsAmplitude_eq_integral hmK hK R hmf hM x]
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    apply tendsto_integral_of_dominated_convergence (bound:=fun _=>M*(2*∫z,‖K z‖ ∂circleProb))
    · intro n
      exact ((circularConvolution_joint_measurable (hmQ n) hmf).comp ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun t=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hB: (∫z,‖Q n z‖ ∂circleProb)≤2*∫z,‖K z‖ ∂circleProb:=by
          have h:=angularAtom_L1 hK (angularCutoff_measurable hmK n)
          have hQb:=angularAtom_mass_le_total hK (angularCutoff_measurable hmK n)
          exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQb (by norm_num))))
        exact (shiftConvolution_bound circleProb _ _ _ (hQ n) (circularShift_measurable _) hmf hM x).trans (mul_le_mul_of_nonneg_left hB ((norm_nonneg (f x)).trans (hM x)))
    · exact Eventually.of_forall fun t=>(hApprox (R*t)).norm
  unfold shortVectorRoot
  apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
  apply tendsto_finset_sum
  intro j hj
  simpa [ENNReal.rpow_natCast] using (ENNReal.continuous_rpow_const (y:=2)).continuousAt.tendsto.comp (hAmp ((2:ℝ)^j))
end
end R324
