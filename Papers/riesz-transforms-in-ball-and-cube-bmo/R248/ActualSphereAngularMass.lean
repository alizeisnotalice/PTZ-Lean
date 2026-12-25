import R248.ActualSphereTauBounds
import R248.ActualSphereInverseMoment
import R248.ActualSphereIsotropy
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section

def sphereAxisUnit {d:ℕ} (j:Fin d):UnitSphere d :=
  ⟨sphereAxis j,by simp [UnitSphere,sphereAxis_norm]⟩
lemma sphereAxisUnit_inner {d:ℕ} (j:Fin d) (u:UnitSphere d):
    ⟪u.1,(sphereAxisUnit j).1⟫_ℝ=u.1 j:=sphereAxis_inner _ _
def sphereAngularA (d:ℕ) (ρ:ℝ):ℝ:=sphereTau d 0 ρ

lemma spherePotential_mass {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=sphereAngularA d ρ := by
  have hH:=sphereHom_degree_zero_harmonic (sphereHom_const (d:=d) 1)
  simpa [spherePotentialOp,sphereAngularA] using spherePotential_harmonic_multiplier hd hρ hρ1 hH v

lemma spherePotential_first_moment {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d):
    (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=sphereTau d 1 ρ :=by
  have hH:=sphereHom_degree_one_harmonic (sphereHom_inner v.1)
  have h:=spherePotential_harmonic_multiplier hd hρ hρ1 hH v
  change (∫ u:UnitSphere d,⟪u.1,v.1⟫_ℝ * spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
    sphereTau d 1 ρ*⟪v.1,v.1⟫_ℝ at h
  rwa [real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow,mul_one] at h

lemma sphereAngularA_beta {d:ℕ} (hd:2≤d) (ρ:ℝ):
    sphereAngularA d ρ=∫ v,sphereBetaWeight ρ v ∂sphereBetaProb d :=by
  unfold sphereAngularA
  rw [sphereTau_beta_prob hd]
  simp

lemma sphereBetaProb_one_sub_moment {d:ℕ} (hd:2≤d):
    (∫ v,1-v ∂sphereBetaProb d)=1/(d:ℝ) :=by
  letI:=sphereBetaProb_probability hd
  have hi:Integrable (fun v:ℝ=>v) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd continuousOn_id measurable_id
  rw [integral_sub (integrable_const _) hi,integral_const,sphereBetaProb_first_moment hd]
  simp

/-- Direct lower mass bound using the true beta first moment. The linear
minorant below is a Markov-type receiver, so no Jensen theorem is assumed. -/
lemma sphereAngularA_lower {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    (1/2:ℝ)*(1-ρ^2+2/(d:ℝ))^(-(1/2:ℝ)) ≤ sphereAngularA d ρ := by
  letI:=sphereBetaProb_probability hd
  let C:ℝ:=(1-ρ^2+2/(d:ℝ))^(-(1/2:ℝ))
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hρsq:ρ^2<1:=by nlinarith
  have hC:0<C:=Real.rpow_pos_of_pos (by linarith [show 0<2/(d:ℝ) by positivity]) _
  rw [sphereAngularA_beta hd]
  have hw:=sphereBetaProb_integrable_contOn hd (sphereBetaWeight_contOn hρ hρ1) (sphereBetaWeight_measurable ρ)
  have hi : Integrable (fun v:ℝ=>1-v) (sphereBetaProb d):=
    (integrable_const _).sub (sphereBetaProb_integrable_contOn hd (f:=id) continuousOn_id measurable_id)
  have hlin (v:ℝ) (hv:v∈Icc 0 1):C*(1-(d:ℝ)/2*(1-v))≤sphereBetaWeight ρ v:=by
    by_cases hv1:1-v≤2/(d:ℝ)
    · have hW:C≤sphereBetaWeight ρ v:=by
        unfold C sphereBetaWeight
        have hD:0<1-ρ^2*v:=by nlinarith [mul_le_mul_of_nonneg_left hv.2 (sq_nonneg ρ)]
        apply Real.rpow_le_rpow_of_nonpos hD _ (by norm_num)
        have he:1-ρ^2*v=1-ρ^2+ρ^2*(1-v):=by ring
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_right hρsq.le (sub_nonneg.mpr hv.2)]
      calc
        _≤C*1:=mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hdR.le (sub_nonneg.mpr hv.2)]) hC.le
        _≤_:=by simpa using hW
    · have hvlt:2/(d:ℝ)<1-v:=lt_of_not_ge hv1
      have he:2<(1-v)*(d:ℝ):=(div_lt_iff₀ hdR).mp hvlt
      exact (mul_nonpos_of_nonneg_of_nonpos hC.le (by nlinarith)).trans
        (sphereBetaWeight_pos hρ hρ1 hv).le
  calc
    _=∫ v:ℝ,C*(1-(d:ℝ)/2*(1-v)) ∂sphereBetaProb d :=by
      rw [integral_const_mul,integral_sub (integrable_const _) (hi.const_mul _),
        integral_const,integral_const_mul,sphereBetaProb_one_sub_moment hd]
      simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]
      change (1/2:ℝ)*C=C*(1-(d:ℝ)/2*(1/(d:ℝ)))
      rw [show 1-(d:ℝ)/2*(1/(d:ℝ))=1/2 by field_simp [hdR.ne'];ring]
      ring
    _≤_:=integral_mono_ae ((integrable_const _).sub (hi.const_mul _) |>.const_mul _) hw
      ((sphereBetaProb_ae_mem d).mono (fun v hv=>hlin v ⟨hv.1.le,hv.2.le⟩))

lemma sphereAngularA_upper {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    sphereAngularA d ρ≤(1-ρ)^(-(1/2:ℝ)) :=by
  have h:=(sphereTau_nonneg_le hd 0 hρ hρ1).2
  simpa [sphereAngularA] using h

/-- A bound for the actual angular first gap: A−τ₁, with a true beta moment,
uniform for h=1−ρ≥1/d. -/
lemma sphereAngular_gap_bound {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1):
    sphereAngularA d ρ-sphereTau d 1 ρ≤
      (1-ρ)^(-(1/2:ℝ))*((1-ρ)+1/(d:ℝ)) :=by
  letI:=sphereBetaProb_probability hd
  let w:=sphereBetaWeight ρ
  let C:ℝ:=(1-ρ)^(-(1/2:ℝ))
  have hi:=sphereBetaProb_integrable_contOn hd (sphereBetaWeight_contOn hρ hρ1) (sphereBetaWeight_measurable ρ)
  have hj:Integrable (fun v=>sphereBetaWeight ρ v*(ρ*v)) (sphereBetaProb d):=sphereBetaProb_integrable_contOn hd
    ((sphereBetaWeight_contOn hρ hρ1).mul (continuous_const.mul continuous_id).continuousOn)
    ((sphereBetaWeight_measurable ρ).mul (measurable_const.mul measurable_id))
  rw [sphereAngularA_beta hd,sphereTau_beta_prob hd]
  simp only [pow_one]
  rw [←integral_sub hi hj]
  have he: (∫ v,w v-w v*(ρ*v) ∂sphereBetaProb d)=
      ∫ v,w v*(1-ρ*v) ∂sphereBetaProb d:=integral_congr_ae (Eventually.of_forall (fun _=>by ring))
  change (∫ v,w v-w v*(ρ*v) ∂sphereBetaProb d)≤_
  rw [he]
  have hI:Integrable (fun v:ℝ=>1-ρ*v) (sphereBetaProb d):=
    sphereBetaProb_integrable_contOn hd (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hM:(∫ v,w v*(1-ρ*v) ∂sphereBetaProb d)≤∫ v,C*(1-ρ*v) ∂sphereBetaProb d:=by
    apply integral_mono_ae
      (by simpa [mul_sub] using hi.sub hj) (hI.const_mul _)
    filter_upwards [sphereBetaProb_ae_mem d] with v hv
    exact mul_le_mul_of_nonneg_right (sphereBetaWeight_le hρ hρ1 ⟨hv.1.le,hv.2.le⟩)
      (by nlinarith [mul_le_mul_of_nonneg_left hv.2.le hρ])
  calc
    _≤_:=hM
    _=C*(1-ρ*(1-1/(d:ℝ))):=by
      rw [integral_const_mul,integral_sub (integrable_const _)
        ((sphereBetaProb_integrable_contOn hd (f:=fun v:ℝ=>v) continuousOn_id measurable_id).const_mul ρ),
        integral_const,integral_const_mul,sphereBetaProb_first_moment hd]
      simp
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (sub_nonneg.mpr hρ1.le) _)
      have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
      have hh : ρ*(1/(d:ℝ))≤1/(d:ℝ):=mul_le_of_le_one_left (by positivity) hρ1.le
      nlinarith

#print axioms sphereAngularA_lower
#print axioms sphereAngular_gap_bound
end
end R248.Actual
