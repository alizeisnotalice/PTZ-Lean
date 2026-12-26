import R369.ActualSphereModel
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]

theorem convexMoment_covariance {d:ℕ} (f:ι→Euc 𝕜 d) {u:ι→ℝ}
    (hu:u∈convexHull ℝ (momentVector (𝕜:=𝕜) f '' closedBall 0 1)):
    ∃ (J:Type) (_:Fintype J) (X:J→Euc 𝕜 d),
      (∑ j,‖X j‖^2)≤1 ∧ ∀ i,u i=∑ j,‖inner 𝕜 (X j) (f i)‖^2:=by
  classical
  obtain ⟨J,hJ,w,z,hw,hwSum,hz,he⟩:=mem_convexHull_iff_exists_fintype.mp hu
  letI:=hJ
  choose y hy hyEq using hz
  let X:=fun j:J=>(Real.sqrt (w j):𝕜) • y j
  refine ⟨J,hJ,X,?_,?_⟩
  · calc
      _=∑ j:J,w j*‖y j‖^2:=by
        apply sum_congr rfl;intro j _
        simp [X,norm_smul,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw j)]
      _≤∑ j:J,w j*1:=sum_le_sum (fun j _=>by
        have hY:‖y j‖≤1:=by rw [←dist_zero_right];exact mem_closedBall.mp (hy j)
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (y j)]) (hw j))
      _=1:=by simpa using hwSum
  · intro i
    have hEi:=congrArg (fun a:ι→ℝ=>a i) he
    change (∑ j:J,w j • z j) i=u i at hEi
    have hE:u i=∑ j:J,w j*‖inner 𝕜 (y j) (f i)‖^2:=by
      rw [←hEi]
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←hyEq]
      apply sum_congr rfl;intro j _
      unfold momentVector
      rw [norm_inner_symm]
    rw [hE]
    apply sum_congr rfl;intro j _
    unfold X
    rw [inner_smul_left,norm_mul,RCLike.norm_conj,RCLike.norm_ofReal,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hw j)]

lemma sphere_covariance_sample {d:ℕ} (hd:0<d) (A:SphereLaw 𝕜 d)
    {J:Type*} [Fintype J] (X:J→Euc 𝕜 d) (hX:∑ j,‖X j‖^2≤1):
    ∃ L:Euc 𝕜 d→ₗ[𝕜]Euc 𝕜 d,LinearMap.adjoint L=L ∧
      (∀ x:Euc 𝕜 d,‖L x‖^2=∑ j,‖inner 𝕜 (X j) x‖^2) ∧
      (∫ u:UnitSphere A.D,‖L (A.sample u)‖ ∂sphereProb A.D)≤1/Real.sqrt (d:ℝ):=by
  obtain ⟨L,hAdj,hSq⟩:=covariance_square_root X
  refine ⟨L,hAdj,hSq,?_⟩
  let g:=fun u:UnitSphere A.D=>‖L (A.sample u)‖
  have hC:Continuous g:=(L.toContinuousLinearMap.continuous.comp A.sample_cont).norm
  have hI (j:J):Integrable (fun u:UnitSphere A.D=>‖inner 𝕜 (X j) (A.sample u)‖^2) (sphereProb A.D):=
    A.integrable (((innerSL 𝕜 (X j)).continuous.comp A.sample_cont).norm.pow 2)
  have hI2:(∫ u,g u^2 ∂sphereProb A.D)≤1/(d:ℝ):=by
    simp only [g,hSq]
    rw [integral_finset_sum _ (fun j _=>hI j)]
    simp_rw [A.second_moment,←sum_div]
    exact div_le_div_of_nonneg_right hX (by positivity)
  have hLSq: (∫ u,g u ∂sphereProb A.D)^2≤∫ u,g u^2 ∂sphereProb A.D:=by
    have H:=sphere_l1_sq_le_l2 A.hD hC
    have hg (u:UnitSphere A.D):0≤g u:=norm_nonneg _
    simp_rw [abs_of_nonneg (hg _)] at H
    exact H
  have hL:0≤∫ u,g u ∂sphereProb A.D:=integral_nonneg (fun _=>norm_nonneg _)
  apply (sq_le_sq₀ hL (by positivity)).mp
  rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
  exact hLSq.trans hI2

lemma covariance_inner_expect {d:ℕ} (A:SphereLaw 𝕜 d) (L:Euc 𝕜 d→ₗ[𝕜]Euc 𝕜 d)
    (hAdj:LinearMap.adjoint L=L) (v:Euc 𝕜 d):
    (∫ u:UnitSphere A.D,‖inner 𝕜 v (L (A.sample u))‖ ∂sphereProb A.D)=A.μ*‖L v‖:=by
  simp_rw [←LinearMap.adjoint_inner_left,hAdj]
  exact A.first_moment _

theorem covariance_dual_upper {p q:ℕ} (hp:0<p) (hq:0<q) (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q)
    (m:ι→𝕜) (ψ:ι→Euc 𝕜 p) (φ:ι→Euc 𝕜 q)
    {u v:ι→ℝ}
    (hu:u∈convexHull ℝ (momentVector (𝕜:=𝕜) φ '' closedBall 0 1))
    (hv:v∈convexHull ℝ (momentVector (𝕜:=𝕜) ψ '' closedBall 0 1)):
    dualMass m u v≤uncondNorm m ψ φ/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)*A.μ*B.μ):=by
  obtain ⟨J,hJ,X,hX,hvX⟩:=convexMoment_covariance ψ hv
  obtain ⟨K,hK,Y,hY,huY⟩:=convexMoment_covariance φ hu
  letI:=hJ
  letI:=hK
  obtain ⟨L,hLA,hLS,hLE⟩:=sphere_covariance_sample hp A X hX
  obtain ⟨M,hMA,hMS,hME⟩:=sphere_covariance_sample hq B Y hY
  have hvL (i:ι):Real.sqrt (v i)=‖L (ψ i)‖:=by rw [hvX i,←hLS,Real.sqrt_sq (norm_nonneg _)]
  have huM (i:ι):Real.sqrt (u i)=‖M (φ i)‖:=by rw [huY i,←hMS,Real.sqrt_sq (norm_nonneg _)]
  let P:=fun a:UnitSphere A.D=>L (A.sample a)
  let Q:=fun b:UnitSphere B.D=>M (B.sample b)
  have hPc:Continuous P:=L.toContinuousLinearMap.continuous.comp A.sample_cont
  have hQc:Continuous Q:=M.toContinuousLinearMap.continuous.comp B.sample_cont
  let C:=uncondNorm m ψ φ
  have hC:0≤C:=uncondNorm_nonneg m ψ φ
  let EL:=∫ a:UnitSphere A.D,‖P a‖ ∂sphereProb A.D
  let EM:=∫ b:UnitSphere B.D,‖Q b‖ ∂sphereProb B.D
  have hEL:0≤EL:=integral_nonneg (fun _=>norm_nonneg _)
  have hEM:0≤EM:=integral_nonneg (fun _=>norm_nonneg _)
  have hInner (b:UnitSphere B.D):
      ∑ i,‖m i‖*(A.μ*‖L (ψ i)‖)*‖inner 𝕜 (φ i) (Q b)‖≤C*EL*‖Q b‖:=by
    have hI (i:ι):Integrable (fun a:UnitSphere A.D=>‖m i‖*‖inner 𝕜 (ψ i) (P a)‖*‖inner 𝕜 (φ i) (Q b)‖) (sphereProb A.D):=
      A.integrable ((continuous_const.mul ((innerSL 𝕜 (ψ i)).continuous.comp hPc).norm).mul continuous_const)
    have hJ:Integrable (fun a:UnitSphere A.D=>C*‖P a‖*‖Q b‖) (sphereProb A.D):=
      A.integrable ((continuous_const.mul hPc.norm).mul continuous_const)
    have H:=integral_mono (integrable_finset_sum _ (fun i _=>hI i)) hJ (fun a=>uncondSum_le_scaled m ψ φ (P a) (Q b))
    change (∫ a:UnitSphere A.D,∑ i,‖m i‖*‖inner 𝕜 (ψ i) (P a)‖*‖inner 𝕜 (φ i) (Q b)‖ ∂sphereProb A.D)≤_ at H
    rw [integral_finset_sum _ (fun i _=>hI i),integral_mul_const,integral_const_mul] at H
    simp_rw [integral_mul_const,integral_const_mul] at H
    have hL (i:ι):(∫ a:UnitSphere A.D,‖inner 𝕜 (ψ i) (P a)‖ ∂sphereProb A.D)=A.μ*‖L (ψ i)‖:=covariance_inner_expect A L hLA (ψ i)
    simp_rw [hL] at H
    exact H
  have hI (i:ι):Integrable (fun b:UnitSphere B.D=>‖m i‖*(A.μ*‖L (ψ i)‖)*‖inner 𝕜 (φ i) (Q b)‖) (sphereProb B.D):=
    B.integrable (continuous_const.mul ((innerSL 𝕜 (φ i)).continuous.comp hQc).norm)
  have hJ:Integrable (fun b:UnitSphere B.D=>C*EL*‖Q b‖) (sphereProb B.D):=
    B.integrable (continuous_const.mul hQc.norm)
  have H:=integral_mono (integrable_finset_sum _ (fun i _=>hI i)) hJ hInner
  change (∫ b:UnitSphere B.D,∑ i,‖m i‖*(A.μ*‖L (ψ i)‖)*‖inner 𝕜 (φ i) (Q b)‖ ∂sphereProb B.D)≤_ at H
  rw [integral_finset_sum _ (fun i _=>hI i),integral_const_mul] at H
  simp_rw [integral_const_mul] at H
  have hM (i:ι):(∫ b:UnitSphere B.D,‖inner 𝕜 (φ i) (Q b)‖ ∂sphereProb B.D)=B.μ*‖M (φ i)‖:=covariance_inner_expect B M hMA (φ i)
  simp_rw [hM] at H
  have hE:∑ i,‖m i‖*(A.μ*‖L (ψ i)‖)*(B.μ*‖M (φ i)‖)=
      A.μ*B.μ*dualMass m u v:=by
    unfold dualMass geoMass
    rw [mul_sum]
    simp only [huM,hvL]
    apply sum_congr rfl;intro i _;ring
  rw [hE] at H
  have hEL':EL≤1/Real.sqrt (p:ℝ):=hLE
  have hEM':EM≤1/Real.sqrt (q:ℝ):=hME
  have hP:0<Real.sqrt (p:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have hQ:0<Real.sqrt (q:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have hBound:A.μ*B.μ*dualMass m u v≤C/ (Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)):=calc
    _≤C*EL*EM:=H
    _≤C*(1/Real.sqrt (p:ℝ))*(1/Real.sqrt (q:ℝ)):=mul_le_mul (mul_le_mul_of_nonneg_left hEL' hC) hEM' hEM (by positivity)
    _=_:=by ring
  apply (le_div_iff₀ (mul_pos (mul_pos (mul_pos hP hQ) A.μ_pos) B.μ_pos)).mpr
  have HH: (A.μ*B.μ*dualMass m u v)*(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ))≤C:=
    (le_div_iff₀ (mul_pos hP hQ)).mp hBound
  nlinarith

theorem actual_finite_upper {p q:ℕ} (hp:0<p) (hq:0<q) (A:SphereLaw 𝕜 p) (B:SphereLaw 𝕜 q)
    (m:ι→𝕜) (ψ:ι→Euc 𝕜 p) (φ:ι→Euc 𝕜 q):
    rescalingCost m ψ φ≤uncondNorm m ψ φ/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)*A.μ*B.μ):=by
  let C:=uncondNorm m ψ φ/(Real.sqrt (p:ℝ)*Real.sqrt (q:ℝ)*A.μ*B.μ)
  let U:=convexHull ℝ (momentVector (𝕜:=𝕜) φ '' closedBall 0 1)
  let V:=convexHull ℝ (momentVector (𝕜:=𝕜) ψ '' closedBall 0 1)
  have hBound1 (v:ι→ℝ) (hv:v∈V):∀ u∈closure U,dualMass m u v≤C:=by
    let F:=fun u:ι→ℝ=>dualMass m u v
    have hCont':Continuous F:=by
      unfold F dualMass geoMass
      exact continuous_finset_sum _ (fun i _=>(continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply i))).mul continuous_const)
    have hs:U⊆F ⁻¹' Iic C:=fun u hu=>covariance_dual_upper hp hq A B m ψ φ hu hv
    have hClosed:IsClosed (F ⁻¹' Iic C):=isClosed_Iic.preimage hCont'
    have H:closure U⊆F ⁻¹' Iic C:=closure_minimal hs hClosed
    exact fun u hu=>H hu
  have hBound2 (u:ι→ℝ) (hu:u∈closure U):∀ v∈closure V,dualMass m u v≤C:=by
    let F:=fun v:ι→ℝ=>dualMass m u v
    have hCont':Continuous F:=by
      unfold F dualMass geoMass
      exact continuous_finset_sum _ (fun i _=>continuous_const.mul (Real.continuous_sqrt.comp (continuous_apply i)))
    have hs:V⊆F ⁻¹' Iic C:=fun v hv=>hBound1 v hv u hu
    have hClosed:IsClosed (F ⁻¹' Iic C):=isClosed_Iic.preimage hCont'
    have H:closure V⊆F ⁻¹' Iic C:=closure_minimal hs hClosed
    exact fun v hv=>H hv
  obtain ⟨u,hu,v,hv,hEq,_⟩:=actual_dual m ψ φ
  rw [hEq]
  exact hBound2 u hu v hv

end
end R369.Actual
