import Caloric.ActualJWEquilibrium

/-! Scaling the actual classical logarithmic energy on normalized
compact sets. This discharges the distinction between the sup-metric
normalization and the genuine Euclidean logarithmic capacity used in
disk replacement. Under a positive contraction a≤1, the energy
increases by −log a (including the infinite diagonal); actual compact
minimizers and the inverse affine homeomorphism identify minima, and
capacity scales by a. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

section Affine
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def jwAffineHomeomorph (a:ℝ) (b:V) (ha:a≠0):V≃ₜ V where
  toFun x:=a•x+b
  invFun y:=a⁻¹•(y-b)
  left_inv x:=by simp [smul_smul,ha]
  right_inv y:=by simp [smul_smul,ha]
  continuous_toFun:=by fun_prop
  continuous_invFun:=by fun_prop

@[simp] theorem jwAffineHomeomorph_apply (a:ℝ)(b:V)(ha:a≠0)(x:V):
    jwAffineHomeomorph a b ha x=a•x+b:=rfl

theorem jwAffineHomeomorph_dist (a:ℝ)(b:V)(ha:0<a)(x y:V):
    dist (jwAffineHomeomorph a b ha.ne' x) (jwAffineHomeomorph a b ha.ne' y)=a*dist x y:=by
  rw [jwAffineHomeomorph_apply,jwAffineHomeomorph_apply,dist_add_right,
    dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,dist_eq_norm]

end Affine

section Kernel
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem jwLogKernel_affine_contraction (a:ℝ)(b:V)(ha:0<a)(ha1:a≤1)
    {x y:V}(hd:dist x y≤1):
    jwLogKernel (jwAffineHomeomorph a b ha.ne' x) (jwAffineHomeomorph a b ha.ne' y)=
      jwLogKernel x y+ENNReal.ofReal (-Real.log a):=by
  by_cases hxy:x=y
  · subst y
    simp [jwLogKernel]
  let f:=jwAffineHomeomorph a b ha.ne'
  have hne:f x≠f y:=fun h=>hxy (f.injective h)
  have hDpos:0<dist x y:=dist_pos.mpr hxy
  have hDd:dist (f x) (f y)≤1:=by
    rw [jwAffineHomeomorph_dist a b ha]
    exact (mul_le_mul_of_nonneg_left hd ha.le).trans (by simpa using ha1)
  rw [jwLogKernel_diameter_one hne hDd,jwLogKernel_diameter_one hxy hd]
  rw [jwAffineHomeomorph_dist a b ha,Real.log_mul ha.ne' hDpos.ne',neg_add_rev]
  rw [ENNReal.ofReal_add (neg_nonneg.mpr (Real.log_nonpos dist_nonneg hd))
    (neg_nonneg.mpr (Real.log_nonpos ha.le ha1))]

theorem jwLogEnergy_affine_contraction (K:Set V)(hK:MeasurableSet K)
    (hDiam:∀x∈K,∀y∈K,dist x y≤1)
    (a:ℝ)(b:V)(ha:0<a)(ha1:a≤1)
    (μ:Measure V)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0):
    jwLogEnergy (Measure.map (jwAffineHomeomorph a b ha.ne') μ)=
      jwLogEnergy μ+ENNReal.ofReal (-Real.log a):=by
  let f:=jwAffineHomeomorph a b ha.ne'
  have hF:Measurable f:=f.continuous.measurable
  have hKae:∀ᵐ x∂μ,x∈K:=ae_iff.mpr hμ
  have hPair:∀ᵐ z∂μ.prod μ,z.1∈K∧z.2∈K:=by
    apply (Measure.ae_prod_iff_ae_ae (hK.preimage measurable_fst|>.inter
      (hK.preimage measurable_snd))).mpr
    filter_upwards [hKae] with x hx
    filter_upwards [hKae] with y hy
    exact ⟨hx,hy⟩
  rw [jwLogEnergy_prod,jwLogEnergy_prod,Measure.map_prod_map _ _ hF hF,
    lintegral_map jwLogKernel_joint_measurable (hF.prodMap hF)]
  have he:(fun z:V×V=>jwLogKernel (f z.1) (f z.2))=ᵐ[μ.prod μ]
      (fun z=>jwLogKernel z.1 z.2+ENNReal.ofReal (-Real.log a)):=by
    filter_upwards [hPair] with z hz
    exact jwLogKernel_affine_contraction a b ha ha1 (hDiam z.1 hz.1 z.2 hz.2)
  -- The mapped integrand is the explicit pair of affine values.
  change (∫⁻ z,jwLogKernel (f z.1) (f z.2)∂μ.prod μ)=_
  rw [lintegral_congr_ae he,lintegral_add_left jwLogKernel_joint_measurable]
  simp

theorem jwAffineImage_probability (K:Set V)(hK:MeasurableSet K)
    (f:V≃ₜ V)(μ:Measure V)[IsProbabilityMeasure μ](hμ:μ Kᶜ=0):
    IsProbabilityMeasure (Measure.map f μ)∧Measure.map f μ (f '' K)ᶜ=0:=by
  have hf:Measurable f:=f.continuous.measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_⟩
  have hImage:MeasurableSet (f '' K):=f.measurableEmbedding.measurableSet_image.mpr hK
  rw [Measure.map_apply hf hImage.compl]
  have he:f ⁻¹' (f '' K)ᶜ=Kᶜ:=by ext x;simp
  rwa [he]

/-- Actual minimum logarithmic energy under affine contraction,
using the compact minimizers on both genuine compact sets. -/
theorem jwLogMinEnergy_affine_contraction (K:Set V)(hK:IsCompact K)
    (hNe:K.Nonempty)(hDiam:∀x∈K,∀y∈K,dist x y≤1)
    (a:ℝ)(b:V)(ha:0<a)(ha1:a≤1):
    jwLogMinEnergy (jwAffineHomeomorph a b ha.ne' '' K)=
      jwLogMinEnergy K+ENNReal.ofReal (-Real.log a):=by
  let f:=jwAffineHomeomorph a b ha.ne'
  let A:=f '' K
  have hA:IsCompact A:=hK.image f.continuous
  have hANe:A.Nonempty:=hNe.image f
  obtain ⟨μ,hProb,hμ,hMin⟩:=jw_compact_energy_minimizer K hK hNe
  letI:IsProbabilityMeasure μ:=hProb
  obtain ⟨hμP,hμA⟩:=jwAffineImage_probability K hK.measurableSet f μ hμ
  have hDir:jwLogMinEnergy A≤jwLogMinEnergy K+ENNReal.ofReal (-Real.log a):=by
    have hLe:jwLogMinEnergy A≤jwLogEnergy (Measure.map f μ):=
      sInf_le ⟨Measure.map f μ,hμP,hμA,rfl⟩
    apply hLe.trans_eq
    change jwLogEnergy (Measure.map (jwAffineHomeomorph a b ha.ne') μ)=_
    rw [jwLogEnergy_affine_contraction K hK.measurableSet hDiam a b ha ha1 μ hμ,hMin]
  obtain ⟨ν,hνP,hνA,hνMin⟩:=jw_compact_energy_minimizer A hA hANe
  letI:IsProbabilityMeasure ν:=hνP
  let ρ:=Measure.map f.symm ν
  obtain ⟨hρP,hρA⟩:=jwAffineImage_probability A hA.measurableSet f.symm ν hνA
  letI:IsProbabilityMeasure ρ:=hρP
  have hImage:f.symm '' A=K:=by
    ext x
    constructor
    · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩
      simpa using hw
    · intro hx
      exact ⟨f x,⟨x,hx,rfl⟩,f.symm_apply_apply x⟩
  rw [hImage] at hρA
  have hPush:Measure.map f ρ=ν:=by
    unfold ρ
    rw [Measure.map_map f.continuous.measurable f.symm.continuous.measurable]
    have he:f∘f.symm=id:=funext f.apply_symm_apply
    rw [he,Measure.map_id]
  have hRev:=jwLogEnergy_affine_contraction K hK.measurableSet hDiam a b ha ha1 ρ hρA
  change jwLogEnergy (Measure.map f ρ)=_ at hRev
  rw [hPush,hνMin] at hRev
  refine le_antisymm hDir ?_
  rw [hRev]
  have hLe:jwLogMinEnergy K≤jwLogEnergy ρ:=sInf_le ⟨ρ,hρP,hρA,rfl⟩
  exact add_le_add_left hLe _

theorem jwLogCapacity_affine_contraction (K:Set V)(hK:IsCompact K)
    (hNe:K.Nonempty)(hDiam:∀x∈K,∀y∈K,dist x y≤1)
    (a:ℝ)(b:V)(ha:0<a)(ha1:a≤1):
    jwLogCapacity (jwAffineHomeomorph a b ha.ne' '' K)=a*jwLogCapacity K:=by
  unfold jwLogCapacity
  rw [jwLogMinEnergy_affine_contraction K hK hNe hDiam a b ha ha1]
  by_cases h:jwLogMinEnergy K=∞
  · simp [h]
  · rw [if_neg h,if_neg (ENNReal.add_ne_top.mpr ⟨h,ENNReal.ofReal_ne_top⟩)]
    rw [ENNReal.toReal_add h ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos ha.le ha1)),neg_add_rev,
      neg_neg,Real.exp_add,Real.exp_log ha]

end Kernel
#print axioms jwLogKernel_affine_contraction
#print axioms jwLogEnergy_affine_contraction
#print axioms jwLogMinEnergy_affine_contraction
#print axioms jwLogCapacity_affine_contraction
end Caloric.Actual
