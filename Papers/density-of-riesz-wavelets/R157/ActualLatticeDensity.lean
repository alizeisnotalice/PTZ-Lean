import R157.ActualRieszDensity
namespace R157
open Set Filter MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

lemma sqrt_inv_mul_complex {a:ℝ}(ha:0<a):
    (Real.sqrt a⁻¹:ℂ)*(Real.sqrt a:ℂ)=1:=by
  have H:Real.sqrt a⁻¹*Real.sqrt a=1:=by
    rw [Real.sqrt_inv,inv_mul_cancel₀ (Real.sqrt_pos.mpr ha).ne']
  exact_mod_cast H

lemma normalizedLinearAct_comp_ae (A B:Aut (d+1))(f:FreqL2 (d+1)):
    normalizedLinearAct A (normalizedLinearAct B f)=ᵐ[(volume:Measure (X (d+1)))]
      (fun x=>(Real.sqrt (detAbs A):ℂ)*((Real.sqrt (detAbs B):ℂ)*f (B (A x)))):=by
  have h1:=normalizedLinearAct_ae A (normalizedLinearAct B f)
  have h2:= (dilation_quasi A).ae_eq_comp (normalizedLinearAct_ae B f)
  refine h1.trans ?_
  filter_upwards [h2] with x hx
  simp only [Function.comp_apply] at hx
  rw [hx]

lemma normalizedLinearAct_inv_ae (A:Aut (d+1))(f:FreqL2 (d+1)):
    normalizedLinearAct A⁻¹ (normalizedLinearAct A f)=ᵐ[(volume:Measure (X (d+1)))] f:=by
  have hC:(Real.sqrt (detAbs A⁻¹):ℂ)*(Real.sqrt (detAbs A):ℂ)=1:=by
    rw [detAbs_inv]
    exact sqrt_inv_mul_complex (detAbs_pos A)
  have h:=normalizedLinearAct_comp_ae A⁻¹ A f
  exact h.trans (Filter.Eventually.of_forall (fun x=>by
    have hAx:A (A⁻¹ x)=x:=by rw [aut_inv_apply,A.apply_symm_apply]
    change (Real.sqrt (detAbs A⁻¹):ℂ)*((Real.sqrt (detAbs A):ℂ)*f (A (A⁻¹ x)))=f x
    rw [hAx,←mul_assoc,hC,one_mul]))

lemma normalizedLinearAct_inv (A:Aut (d+1))(f:FreqL2 (d+1)):
    normalizedLinearAct A⁻¹ (normalizedLinearAct A f)=f:=
  Lp.ext (normalizedLinearAct_inv_ae A f)

lemma normalizedLinearAct_symm (A:Aut (d+1))(f:FreqL2 (d+1)):
    (normalizedLinearAct A).symm f=normalizedLinearAct A⁻¹ f:=by
  apply (normalizedLinearAct A).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  symm
  simpa only [inv_inv] using normalizedLinearAct_inv A⁻¹ f

lemma spatialAffine_zero_translate (A:Aut (d+1))(f:FreqL2 (d+1)):
    actualSpatialAffine A 1 0 f=normalizedLinearAct A f:=by
  apply Lp.ext
  filter_upwards [actualSpatialAffine_ae A 1 0 f,normalizedLinearAct_ae A f] with x h1 h2
  rw [h1,h2,zpow_one,zpow_one,latticeVec_zero,add_zero]
lemma fourierAffine_zero_translate (A:Aut (d+1))(f:FreqL2 (d+1)):
    actualFourierAffine A 1 0 f=normalizedLinearAct A⁻¹ f:=by
  apply Lp.ext
  filter_upwards [actualFourierAffine_ae A 1 0 f,normalizedLinearAct_ae A⁻¹ f] with x h1 h2
  rw [h1,h2,positivePhase,mFourier_zero,ContinuousMap.one_apply,mul_one,detAbs_inv,zpow_neg_one,zpow_neg_one]

lemma normalizedLinearAct_fourier (A:Aut (d+1))(f:FreqL2 (d+1)):
    actualFourier _ (normalizedLinearAct A f)=normalizedLinearAct (adjointAut A)⁻¹ (actualFourier _ f):=by
  rw [←spatialAffine_zero_translate,actual_L2_affine_fourier_covariance,fourierAffine_zero_translate]

lemma CompactFourierAnnulus_linear (A:Aut (d+1))(F:FreqL2 (d+1))(hF:CompactFourierAnnulus F):
    CompactFourierAnnulus (normalizedLinearAct A F):=by
  obtain ⟨g,hMe,hAe,a,b,M,ha,hM,hSupp⟩:=hF
  let h:X (d+1)→ℂ:=fun x=>(Real.sqrt (detAbs A):ℂ)*g (A x)
  have hMe':Measurable h:=measurable_const.mul (hMe.comp A.continuous.measurable)
  have hAe':normalizedLinearAct A F=ᵐ[volume] h:=(normalizedLinearAct_ae A F).trans
    (((dilation_quasi A).ae_eq_comp hAe).mono fun x hx=>by
      simp only [Function.comp_apply] at hx
      change (Real.sqrt (detAbs A):ℂ)*F (A x)=(Real.sqrt (detAbs A):ℂ)*g (A x)
      rw [hx])
  let C:ℝ:=max 1 ‖A.toContinuousLinearMap‖
  let D:ℝ:=max 1 ‖A.symm.toContinuousLinearMap‖
  have hC:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  have hD:0<D:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨h,hMe',hAe',a/C,D*max b 0,Real.sqrt (detAbs A)*M,div_pos ha hC,?_ ,?_⟩
  · intro x
    unfold h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM _) (Real.sqrt_nonneg _)
  · intro x hx
    have H:¬(a≤‖A x‖∧‖A x‖≤b):=by
      intro H
      have hA:‖A x‖≤C*‖x‖:=(A.toContinuousLinearMap.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      have hB:‖x‖≤D*‖A x‖:=by
        have h:=A.symm.toContinuousLinearMap.le_opNorm (A x)
        change ‖A.symm (A x)‖≤_ at h
        rw [ContinuousLinearEquiv.symm_apply_apply] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      exact hx ⟨(div_le_iff₀ hC).2 (by simpa [mul_comm] using H.1.trans hA),
        hB.trans (mul_le_mul_of_nonneg_left (H.2.trans (le_max_left _ _)) hD.le)⟩
    exact mul_eq_zero_of_right _ (hSupp (A x) H)

lemma normalizedLinearAct_real (A:Aut (d+1))(f:FreqL2 (d+1))(h:realLp f):
    realLp (normalizedLinearAct A f):=by
  rw [realLp_iff_ae] at h ⊢
  have h1:=normalizedLinearAct_ae A f
  have h2:= (dilation_quasi A).ae_eq_comp h
  filter_upwards [h1,h2] with x h1 h2
  rw [h1,map_mul,Complex.conj_ofReal]
  simp only [Function.comp_apply] at h2
  rw [h2]

/-- Theorem1.1 genuine arbitrary full-rank lattice via actual
continuous-linear spatial conjugation. -/
theorem actual_lattice_Riesz_density_real_aware (A M:Aut (d+1))(hA:Expansive A)(g:FreqL2 (d+1)){ε:ℝ}(hε:0<ε):
    ∃u:FreqL2 (d+1),ActualLatticeRieszWavelet A M u∧‖u-g‖<ε∧CompactFourierAnnulus (actualFourier _ u)∧(realLp g→ realLp u):=by
  let B:=M⁻¹*A*M
  let h:=normalizedLinearAct M g
  obtain ⟨v,hV,hClose,hAnn,hReal⟩:=actual_standard_Riesz_density_real_aware B (expansive_similarity A M hA) h hε
  let u:= (normalizedLinearAct M).symm v
  have hu:normalizedLinearAct M u=v:=(normalizedLinearAct M).apply_symm_apply v
  refine ⟨u,?_ ,?_ ,?_ ,?_⟩
  · apply (actual_lattice_riesz_conjugacy A M u).mpr
    rw [hu]
    exact hV
  · rw [←(normalizedLinearAct M).norm_map,map_sub,hu]
    exact hClose
  · rw [show u=normalizedLinearAct M⁻¹ v from normalizedLinearAct_symm M v,normalizedLinearAct_fourier]
    exact CompactFourierAnnulus_linear _ _ hAnn
  · intro hg
    rw [show u=normalizedLinearAct M⁻¹ v from normalizedLinearAct_symm M v]
    exact normalizedLinearAct_real M⁻¹ v (hReal (normalizedLinearAct_real M g hg))

end
end R157
