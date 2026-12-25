import R17.PotentialModulus
import R17.BandScaling
import R17.SweepPairing

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

def affineScale (x:X d) (t:ℝ) (z:X d):X d:=x+t • (z-x)

lemma affineScale_inverse (x z:X d) {t:ℝ} (ht:t≠0):
    x+t⁻¹ • (affineScale x t z-x)=z:=by
  simp [affineScale,smul_smul,ht]

lemma affineScale_integral (f:X d→ℝ) (x:X d) {t:ℝ} (ht:0<t) :
    (∫ z,f (affineScale x t z) ∂volume)=(t^d)⁻¹*(∫ y,f y ∂volume) := by
  let J:=fun z:X d=>f (x+t • z)
  change (∫ z,J (z+ -x) ∂volume)=_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-x)).integral_comp
    (measurableEmbedding_addRight _) J]
  unfold J
  have H:=Measure.integral_comp_smul_of_nonneg (volume:Measure (X d)) (fun z=>f (x+z)) t (hR:=ht.le)
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at H
  rw [H]
  have H':=(measurePreserving_add_right (volume:Measure (X d)) x).integral_comp
    (measurableEmbedding_addRight _) f
  simp_rw [add_comm x] 
  rw [H']

lemma affineScale_integrable_iff (f:X d→ℝ) (x:X d) {t:ℝ} (ht:t≠0) :
    Integrable (fun z=>f (affineScale x t z)) volume ↔ Integrable f volume := by
  let J:=fun z:X d=>f (x+t • z)
  change Integrable (J ∘ fun z:X d=>z+ -x) volume↔_
  rw [(measurePreserving_add_right (volume:Measure (X d)) (-x)).integrable_comp_emb
    (measurableEmbedding_addRight _) (g:=J)]
  unfold J
  rw [integrable_comp_smul_iff volume (fun z=>f (x+z)) ht]
  simp_rw [add_comm x]
  change Integrable (f ∘ fun z:X d=>z+x) volume↔_
  exact (measurePreserving_add_right (volume:Measure (X d)) x).integrable_comp_emb
    (measurableEmbedding_addRight _) (g:=f)

def segmentPair (g ψ:X d→ℝ) (x:X d) (t:ℝ) (z:X d):ℝ :=
    ψ z*fderiv ℝ g (affineScale x t z) (x-z)

def scaledPair (g ψ:X d→ℝ) (x:X d) (t:ℝ) (y:X d):ℝ :=
    t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))*fderiv ℝ g y (x-y)

lemma scaledPair_at_affine (g ψ:X d→ℝ) (x z:X d) {t:ℝ} (ht:0<t):
    scaledPair g ψ x t (affineScale x t z)=(t^d)⁻¹*segmentPair g ψ x t z := by
  unfold scaledPair segmentPair
  rw [affineScale_inverse x z ht.ne']
  have H: x-affineScale x t z=t • (x-z):=by
    unfold affineScale
    rw [sub_add_eq_sub_sub,sub_self,zero_sub,←smul_neg,neg_sub]
  rw [H,map_smul,smul_eq_mul]
  have hpow : t^(-(d:ℝ)-1)*t=(t^d)⁻¹ := by
    calc
      _=t^(-(d:ℝ)-1)*t^(1:ℝ):=by rw [Real.rpow_one]
      _=t^(-(d:ℝ)):=by rw [←Real.rpow_add ht]; congr 1; ring
      _=_:=by rw [Real.rpow_neg ht.le,Real.rpow_natCast]
  calc
    _=(t^(-(d:ℝ)-1)*t)*(ψ z*fderiv ℝ g (affineScale x t z) (x-z)):=by ring
    _=_:=by rw [hpow]

lemma scaledPair_integral (g ψ:X d→ℝ) (x:X d) {t:ℝ} (ht:0<t) :
    (∫ y,scaledPair g ψ x t y ∂volume)=∫ z,segmentPair g ψ x t z ∂volume := by
  have H:=affineScale_integral (scaledPair g ψ x t) x ht
  simp_rw [scaledPair_at_affine g ψ x _ ht] at H
  rw [integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne')) H).symm

lemma scaledPair_integral_norm (g ψ:X d→ℝ) (x:X d) {t:ℝ} (ht:0<t) :
    (∫ y,‖scaledPair g ψ x t y‖ ∂volume)=∫ z,‖segmentPair g ψ x t z‖ ∂volume := by
  have H:=affineScale_integral (fun y=>‖scaledPair g ψ x t y‖) x ht
  simp_rw [scaledPair_at_affine g ψ x _ ht,norm_mul,
    Real.norm_of_nonneg (by positivity:0≤(t^d)⁻¹)] at H
  rw [integral_const_mul] at H
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ ht.ne')) H).symm

lemma segmentPair_integrable {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (x:X d):
    Integrable (fun p:ℝ×X d=>segmentPair g ψ x p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  obtain ⟨C,hC,hDb⟩:=contDiff_derivative_bounded hg hgc
  let b:=fun z:X d=>ψ z*‖x-z‖
  have hb:Integrable b volume:=(hψ.mul (continuous_const.sub continuous_id).norm).integrable_of_hasCompactSupport
      (hψc.mul_right (f':=fun z:X d=>‖x-z‖))
  have hi:Integrable (fun (_:ℝ)=>(1:ℝ)) (volume.restrict (Ioc 0 1)):=integrableOn_const measure_Ioc_lt_top.ne
  have hM:Measurable (fun p:ℝ×X d=>segmentPair g ψ x p.1 p.2) := by
    unfold segmentPair affineScale
    apply Continuous.measurable
    exact (hψ.comp continuous_snd).mul
      (((hg.continuous_fderiv (by norm_num)).comp
        (show Continuous (fun p:ℝ×X d=>x+p.1 • (p.2-x)) by fun_prop)).clm_apply
          (continuous_const.sub continuous_snd))
  apply (hi.mul_prod hb).norm.const_mul C |>.mono' hM.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  change ‖segmentPair g ψ x p.1 p.2‖≤C*‖(1:ℝ)*b p.2‖
  unfold segmentPair b
  rw [one_mul,norm_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  have H:=((fderiv ℝ g (affineScale x p.1 p.2)).le_opNorm (x-p.2)).trans
    (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)

lemma scaledPair_integrable {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (x:X d):
    Integrable (fun p:ℝ×X d=>scaledPair g ψ x p.1 p.2)
      ((volume.restrict (Ioc 0 1)).prod volume) := by
  have hG:=segmentPair_integrable hg hgc hψ hψc x
  have hM : Measurable (fun p:ℝ×X d=>scaledPair g ψ x p.1 p.2):=by
    unfold scaledPair
    exact ((measurable_fst.pow_const _).mul (hψ.measurable.comp
      (measurable_const.add (measurable_fst.inv.smul (measurable_snd.sub measurable_const))))).mul
      ((((hg.continuous_fderiv (by norm_num)).comp continuous_snd).clm_apply
        (continuous_const.sub continuous_snd)).measurable)
  refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [hG.prod_right_ae,ae_restrict_mem measurableSet_Ioc] with t ht1 ht2
    apply (affineScale_integrable_iff (scaledPair g ψ x t) x ht2.1.ne').mp
    simp_rw [scaledPair_at_affine g ψ x _ ht2.1]
    exact ht1.const_mul _
  · apply hG.integral_norm_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (scaledPair_integral_norm g ψ x ht.1).symm

lemma segment_FTC {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (x z:X d):
    (∫ t in Ioc (0:ℝ) 1,fderiv ℝ g (affineScale x t z) (x-z) ∂volume)=g x-g z := by
  let H:ℝ→ℝ:=fun t=>g (affineScale x t z)
  let H':ℝ→ℝ:=fun t=>fderiv ℝ g (affineScale x t z) (z-x)
  have hd:∀t,HasDerivAt H (H' t) t := by
    intro t
    have h1:HasDerivAt (fun v:ℝ=>affineScale x v z) (z-x) t := by
      unfold affineScale
      simpa using (((hasDerivAt_id t).smul_const (z-x)).const_add x)
    exact (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ h1
  have hcont:Continuous H':=( (hg.continuous_fderiv (by norm_num)).comp
    (show Continuous (fun t:ℝ=>affineScale x t z) by unfold affineScale;fun_prop)).clm_apply continuous_const
  have hf:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hf
  have hval : H 1-H 0=g z-g x:=by simp [H,affineScale]
  rw [hval] at hf
  have he : (fun t:ℝ=>fderiv ℝ g (affineScale x t z) (x-z))=fun t=> -H' t := by
    funext t
    unfold H'
    rw [←map_neg,neg_sub]
  rw [he,integral_neg,hf]
  ring

/-- Source §5.3 genuine fixed-bump representation. Its Fubini swap is
justified by integrable transformed products (Haar affine change for
each t>0) rather than by the singular formula itself. -/
theorem potential_representation {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ)
    (hnorm:∫ z,ψ z ∂volume=1) (x:X d):
    g x-(∫ z,ψ z*g z ∂volume)=
      ∫ y,fderiv ℝ g y (potentialKernel ψ x y) ∂volume := by
  have hG:=segmentPair_integrable hg hgc hψ hψc x
  have hH:=scaledPair_integrable hg hgc hψ hψc x
  have hψi:Integrable ψ volume:=hψ.integrable_of_hasCompactSupport hψc
  have hψgi:Integrable (fun z=>ψ z*g z) volume:=(hψ.mul hg.continuous).integrable_of_hasCompactSupport (hψc.mul_right (f':=g))
  have H1:
      (∫ z,ψ z*(g x-g z) ∂volume)=g x-∫ z,ψ z*g z ∂volume:=by
    simp_rw [mul_sub]
    rw [integral_sub (hψi.mul_const _) hψgi,integral_mul_const,hnorm,one_mul]
  have H2:(∫ t in Ioc (0:ℝ) 1,∫ z,segmentPair g ψ x t z ∂volume ∂volume)=
      g x-∫ z,ψ z*g z ∂volume := by
    rw [integral_integral_swap hG,←H1]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    change (∫t in Ioc (0:ℝ) 1,ψ z*fderiv ℝ g (affineScale x t z) (x-z) ∂volume)=ψ z*(g x-g z)
    rw [integral_const_mul,segment_FTC hg x z]
  have H3:(∫ t in Ioc (0:ℝ) 1,∫ y,scaledPair g ψ x t y ∂volume ∂volume)=
      ∫ t in Ioc (0:ℝ) 1,∫ z,segmentPair g ψ x t z ∂volume ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact scaledPair_integral g ψ x ht.1
  rw [←H2,←H3,integral_integral_swap hH]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change (∫t in Ioc (0:ℝ) 1,t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x))*fderiv ℝ g y (x-y) ∂volume)=fderiv ℝ g y (potentialIntegral ψ x y • (x-y))
  unfold potentialIntegral
  rw [integral_mul_const,map_smul,smul_eq_mul]

end
end R17
