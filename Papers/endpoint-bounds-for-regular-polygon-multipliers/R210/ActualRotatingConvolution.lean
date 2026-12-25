import R210.ActualWeightedMax
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma finiteMax_measurable (g:ℕ→Plane→ℝ) (hg:∀ j,Measurable (g j)) (M:ℕ):Measurable (finiteMax g M):=by
  induction M with
  | zero=>exact hg 0
  | succ M ih=>exact ih.max (hg (M+1))

lemma joint_translatedMax_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    Continuous (fun p:Plane×Plane=>translatedMax β γ lam mu (p.1 0) (p.1 1) H θ f M p.2):=by
  induction M with
  | zero=>
    have hC:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ 0) 0 0 H) f
    have H0:Continuous (fun p:Plane×Plane=>p.2-shift lam mu (θ 0) (p.1 0) (p.1 1)):=by
      simp_rw [←shiftLinear_apply]
      exact continuous_snd.sub ((shiftLinear lam mu (θ 0)).continuous_of_finiteDimensional.comp continuous_fst)
    exact (hC.comp H0).norm
  | succ M ih=>
    have hC:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ (M+1)) 0 0 H) f
    have H0:Continuous (fun p:Plane×Plane=>p.2-shift lam mu (θ (M+1)) (p.1 0) (p.1 1)):=by
      simp_rw [←shiftLinear_apply]
      exact continuous_snd.sub ((shiftLinear lam mu (θ (M+1))).continuous_of_finiteDimensional.comp continuous_fst)
    exact ih.max ((hC.comp H0).norm)

def convMax (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):Plane→ℝ:=
  finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-z)‖) M

lemma convMax_measurable (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):Measurable (convMax β γ lam mu H θ f M):=by
  unfold convMax
  apply finiteMax_measurable
  intro j
  have hc:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f
  have hC:Continuous (fun p:Plane×Plane=>kernelP lam mu (θ j) p.2*‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (p.1-p.2)‖):=
    ((kernelP_continuous hlam hmu (θ j)).comp continuous_snd).mul ((hc.comp (continuous_fst.sub continuous_snd)).norm)
  exact hC.measurable.stronglyMeasurable.integral_prod_right'.measurable

lemma translatedMax_nonneg (β γ:Cutoff) (lam mu u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):
    0≤translatedMax β γ lam mu u v H θ f M x:=by
  unfold translatedMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  exact norm_nonneg _

lemma translatedMax_uniform (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    ∃ B:ℝ,∀ (z x:Plane),0≤translatedMax β γ lam mu (z 0) (z 1) H θ f M x∧
       translatedMax β γ lam mu (z 0) (z 1) H θ f M x≤B:=by
  let A:=fun j=>∫ ξ,‖rotateSymbol β γ lam mu (θ j) 0 0 H ξ*F f ξ‖
  refine ⟨∑ j∈range (M+1),A j,fun z x=>⟨translatedMax_nonneg β γ lam mu (z 0) (z 1) H θ f M x,?_⟩⟩
  unfold translatedMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  have hb:=pointwiseT_bound (rotateSymbol β γ lam mu (θ j) 0 0 H) (rotate_compact β γ hlam hmu _ _ _ _) f (x-shift lam mu (θ j) (z 0) (z 1))
  change ‖pointwiseT _ f _‖≤∑ k∈range (M+1),A k
  exact hb.trans (single_le_sum (f:=A) (s:=range (M+1)) (fun k _=>integral_nonneg (fun _=>norm_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Generic actual positive convolution comparison before introducing any
Fourier multipliers: this isolates measurable functions from large spectral definitions. -/
lemma convMax_le_weighted_generic (g:ℕ→Plane→ℝ) (hg:∀ j,Measurable (g j))
    {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℕ→ℝ) (M:ℕ)
    (G:Plane→Plane→ℝ) (hG:Measurable (Function.uncurry G)) {B:ℝ}
    (hB:∀ z x,0≤G z x∧G z x≤B)
    (hdom:∀ j≤M,∀ z x,0≤g j (x-shiftLinear lam mu (θ j) z)∧
      g j (x-shiftLinear lam mu (θ j) z)≤G z x) (x:Plane):
    0≤finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x ∧
    finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x≤∫ z,weight z*G z x:=by
  obtain ⟨j,hj,he⟩:=finiteMax_select (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x
  rw [he]
  let F0:Plane→ℝ:=fun z=>g j (x-z)
  have hF0:Measurable F0:=(hg j).comp (measurable_const.sub measurable_id)
  rw [show (∫ z,kernelP lam mu (θ j) z*g j (x-z))=(∫ z,kernelP lam mu (θ j) z*F0 z) from rfl,
    kernelP_integral_change hlam hmu (θ j) F0 hF0]
  let φ:Plane→Plane:=shiftLinear lam mu (θ j)
  have hφ:Measurable φ:=(shiftLinear lam mu (θ j)).continuous_of_finiteDimensional.measurable
  let U:Plane→ℝ:=F0∘φ
  let V:Plane→ℝ:=Function.uncurry G∘fun z:Plane=>(z,x)
  have hU:Measurable U:=hF0.comp hφ
  have hV:Measurable V:=hG.comp (measurable_id.prodMk measurable_const)
  have H:∀ z,0≤U z ∧ U z≤V z:=fun z=>hdom j hj z x
  have HV:∀ z,0≤V z∧V z≤B:=fun z=>hB z x
  have HU:∀ z,0≤U z∧U z≤B:=fun z=>⟨(H z).1,(H z).2.trans (HV z).2⟩
  change 0≤(∫ z,weight z*U z) ∧ (∫ z,weight z*U z)≤(∫ z,weight z*V z)
  exact ⟨integral_nonneg (fun z=>mul_nonneg (weight_positive z).le (H z).1),
    integral_mono (weight_mul_integrable_of_bounded hU HU) (weight_mul_integrable_of_bounded hV HV)
      (fun z=>mul_le_mul_of_nonneg_left (H z).2 (weight_positive z).le)⟩

/-- Lemma 2.1, second inequality: the actual positive anisotropic convolution
maximal function has the same logarithmic cost. Uses exact 2D change of
variables and a finite second moment of the common weight. -/
theorem actual_rotating_convolution_max (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ H (θ:ℕ→ℝ),
      Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
      Integrable (fun x=>convMax β γ lam mu H θ f M x^2)∧
      (∫ x,convMax β γ lam mu H θ f M x^2)≤(C*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨A,hA,h⟩:=actual_rotating_max β γ
  let C:=A*Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1)
  have w0:0≤∫ z,weight z:=integral_nonneg fun z=>(weight_positive z).le
  have w1:0≤∫ z,weightMoment z:=integral_nonneg (fun z=>mul_nonneg (weight_positive z).le (sq_nonneg _))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu hlam hmu H θ hm hθ M f
  let K:ℝ:=(A*Real.log (2+(M:ℝ))*‖f‖)^2
  let G:Plane→Plane→ℝ:=fun z x=>translatedMax β γ lam mu (z 0) (z 1) H θ f M x
  have hG:Measurable (Function.uncurry G):=(joint_translatedMax_continuous β γ hlam hmu H θ f M).measurable
  obtain ⟨B,hB⟩:=translatedMax_uniform β γ hlam hmu H θ f M
  have hGL:∀ z,Integrable (fun x=>G z x^2)∧(∫ x,G z x^2)≤K*(weightScale z)^2:=by
    intro z
    have H:=h lam mu (z 0) (z 1) hlam hmu H θ hm hθ M f
    refine ⟨H.1,H.2.trans_eq ?_⟩
    unfold K weightScale
    ring
  obtain ⟨hi,hBound⟩:=weighted_square_transport G hG hB (sq_nonneg _) hGL
  let g0:ℕ→Plane→ℝ:=fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f x‖
  have hg0:∀ j,Measurable (g0 j):=fun j=>(pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f).norm.measurable
  have hdom:∀ j≤M,∀ z x,0≤g0 j (x-shiftLinear lam mu (θ j) z)∧g0 j (x-shiftLinear lam mu (θ j) z)≤G z x:=by
    intro j hj z x
    rw [shiftLinear_apply]
    refine ⟨norm_nonneg _,?_⟩
    change g0 j (x-shift lam mu (θ j) (z 0) (z 1))≤finiteMax (fun k y=>g0 k (y-shift lam mu (θ k) (z 0) (z 1))) M x
    exact finiteMax_ge (fun k y=>g0 k (y-shift lam mu (θ k) (z 0) (z 1))) hj x
  have hpt:∀ x,0≤convMax β γ lam mu H θ f M x ∧
    convMax β γ lam mu H θ f M x≤∫ z,weight z*G z x:=
      convMax_le_weighted_generic g0 hg0 hlam hmu θ M G hG hB hdom
  have hsq:∀ x,convMax β γ lam mu H θ f M x^2≤(∫ z,weight z*G z x)^2:=
    fun x=>pow_le_pow_left₀ (hpt x).1 (hpt x).2 2
  have hInt:Integrable (fun x=>convMax β γ lam mu H θ f M x^2):=hi.mono'
    ((convMax_measurable β γ hlam hmu H θ f M).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hsq x)
  refine ⟨hInt,(integral_mono hInt hi hsq).trans (hBound.trans ?_)⟩
  dsimp [C,K]
  rw [show (A*Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1)*Real.log (2+(M:ℝ))*‖f‖)^2=
     (A*Real.log (2+(M:ℝ))*‖f‖)^2*(Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1))^2 by ring,
    Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (A*Real.log (2+(M:ℝ))*‖f‖)]

end
end R210.Actual
