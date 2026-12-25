import R248.ActualSpherePoissonMoments
import R248.ActualSphereHarmonicDensity
import Mathlib.MeasureTheory.Integral.Prod
namespace R248.Actual
open Set Filter MeasureTheory
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def spherePoissonOp {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):ℝ :=
  ∫ u:UnitSphere d,f u*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
def spherePotentialOp {d:ℕ} (ρ:ℝ) (f:UnitSphere d→ℝ) (v:UnitSphere d):ℝ :=
  ∫ u:UnitSphere d,f u*spherePotentialScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d
def sphereBetaWeight (ρ v:ℝ):ℝ:=(1-ρ^2*v)^(-(1/2:ℝ))
def sphereTau (d l:ℕ) (ρ:ℝ):ℝ :=
  (∫ v in Ioo (0:ℝ) 1,betaSphereDensity d v*sphereBetaWeight ρ v*(ρ*v)^l)/betaSphereMass d

lemma spherePoisson_harmonic_multiplier {d l:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:Space d→ℝ} (hf:SphereHarmonic l f) (v:UnitSphere d):
    spherePoissonOp ρ (fun u=>f u.1) v=ρ^l*f v.1 := by
  unfold spherePoissonOp
  rw [spherePoisson_reproduces_pos hd hρ hρ1 v (hf.1.smooth.of_le (by simp)) hf.2]
  exact hf.1.scale ρ hρ v.1

lemma sphereBetaPoisson_contOn {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    ContinuousOn (fun p:ℝ×UnitSphere d=>sphereBetaWeight ρ p.1*
      spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2)
      (Icc 0 1 ×ˢ univ) := by
  let K:Set (ℝ×UnitSphere d):=Icc 0 1 ×ˢ univ
  let r:ℝ×UnitSphere d→ℝ:=fun p=>ρ*p.1
  let t:ℝ×UnitSphere d→ℝ:=fun p=>⟪p.2.1,v.1⟫_ℝ
  have hr:Continuous r:=continuous_const.mul continuous_fst
  have ht:Continuous t:=(continuous_subtype_val.comp continuous_snd).inner continuous_const
  have hD:Continuous (fun p=>D_rho (r p) (t p)):=by unfold D_rho;fun_prop
  have hDpos:∀ p∈K,0<D_rho (r p) (t p):=by
    intro p hp
    exact D_rho_pos (mul_nonneg hρ hp.1.1)
      ((mul_le_mul_of_nonneg_left hp.1.2 hρ).trans_lt (by simpa using hρ1)) (sphereInner_abs_le _ _)
  have hw0:∀ p∈K,0<1-ρ^2*p.1:=by
    intro p hp
    have hρsq:ρ^2<1:=by nlinarith
    have h:=mul_le_mul_of_nonneg_left hp.1.2 (sq_nonneg ρ)
    nlinarith
  have hw:ContinuousOn (fun p:ℝ×UnitSphere d=>sphereBetaWeight ρ p.1) K := by
    unfold sphereBetaWeight
    have hh:Continuous (fun p:ℝ×UnitSphere d=>1-ρ^2*p.1):=by fun_prop
    exact hh.continuousOn.rpow_const (fun x hx=>Or.inl (hw0 x hx).ne')
  have hP:ContinuousOn (fun p:ℝ×UnitSphere d=>spherePoissonScalar d (r p) (t p)) K:=by
    unfold spherePoissonScalar
    exact (continuous_const.sub (hr.pow 2)).continuousOn.div
      (hD.continuousOn.rpow_const (fun x hx=>Or.inl (hDpos x hx).ne'))
      (fun x hx=>(Real.rpow_pos_of_pos (hDpos x hx) _).ne')
  exact (hw.mul hP).mul (hf.comp continuous_snd).continuousOn

lemma sphereBetaPoisson_integrable_prod {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    Integrable (fun p:ℝ×UnitSphere d=>betaSphereDensity d p.1*
      (sphereBetaWeight ρ p.1*spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2))
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)) := by
  letI : IsProbabilityMeasure (sphereProb d):=sphereProb_probability (show 0<d by omega)
  letI : IsFiniteMeasure (sphereProb d):=⟨by rw [sphereProb_univ (by omega)]; exact ENNReal.one_lt_top⟩
  letI : SFinite (sphereProb d):=inferInstance
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K:Set (ℝ×UnitSphere d):=Icc 0 1 ×ˢ univ
  let G:ℝ×UnitSphere d→ℝ:=fun p=>sphereBetaWeight ρ p.1*
    spherePoissonScalar d (ρ*p.1) ⟪p.2.1,v.1⟫_ℝ * f p.2
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (sphereBetaPoisson_contOn hρ hρ1 hf v)
  have hB:Integrable (fun p:ℝ×UnitSphere d=>betaSphereDensity d p.1*max M 0)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)) :=
    (betaSphereDensity_integrable hd).mul_prod (integrable_const _)
  apply hB.mono'
  · apply Measurable.aestronglyMeasurable
    unfold betaSphereDensity sphereBetaWeight spherePoissonScalar D_rho
    fun_prop
  · have hae:∀ᵐ p:ℝ×UnitSphere d ∂((volume.restrict (Ioo (0:ℝ) 1)).prod (sphereProb d)),
        p.1∈Ioo (0:ℝ) 1 :=
      by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with w hw
        exact Eventually.of_forall (fun _=>hw)
    filter_upwards [hae] with p hp
    have hGp:‖G p‖≤M:=hM p ⟨⟨hp.1.le,hp.2.le⟩,mem_univ _⟩
    rw [norm_mul,Real.norm_of_nonneg (betaSphereDensity_pos hp).le]
    exact mul_le_mul_of_nonneg_left (hGp.trans (le_max_left _ _)) (betaSphereDensity_pos hp).le

/-- The manuscript beta-mixture identity as an actual integral operator, with
Fubini justified by the integrable beta density and compact uniform kernel
bounds. -/
theorem spherePotential_beta_mixture {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    {f:UnitSphere d→ℝ} (hf:Continuous f) (v:UnitSphere d):
    spherePotentialOp ρ f v =
      (∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*sphereBetaWeight ρ w*spherePoissonOp (ρ*w) f v)/betaSphereMass d := by
  letI : IsProbabilityMeasure (sphereProb d):=sphereProb_probability (show 0<d by omega)
  letI : IsFiniteMeasure (sphereProb d):=⟨by rw [sphereProb_univ (by omega)]; exact ENNReal.one_lt_top⟩
  letI : SFinite (sphereProb d):=inferInstance
  unfold spherePotentialOp
  simp_rw [actual_beta_mixture_scalar hd hρ hρ1 (sphereInner_abs_le _ _)]
  change (∫ u:UnitSphere d,f u*((∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*
    sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ)/betaSphereMass d) ∂sphereProb d)=_
  simp_rw [←mul_div_assoc,←integral_const_mul,integral_div]
  congr 1
  have hp:=sphereBetaPoisson_integrable_prod hd hρ hρ1 hf v
  calc
    _ = ∫ u:UnitSphere d,(∫ w in Ioo (0:ℝ) 1,betaSphereDensity d w*
        (sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ * f u)) ∂sphereProb d := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro u
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)
    _ = ∫ w in Ioo (0:ℝ) 1,∫ u:UnitSphere d,betaSphereDensity d w*
        (sphereBetaWeight ρ w*spherePoissonScalar d (ρ*w) ⟪u.1,v.1⟫_ℝ * f u) ∂sphereProb d :=
      (integral_integral_swap hp).symm
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro w hw
      unfold spherePoissonOp
      simp_rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun _=>by ring)

theorem spherePotential_harmonic_multiplier {d l:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    {f:Space d→ℝ} (hf:SphereHarmonic l f) (v:UnitSphere d):
    spherePotentialOp ρ (fun u=>f u.1) v=sphereTau d l ρ*f v.1 := by
  rw [spherePotential_beta_mixture (by omega) hρ.le hρ1
    (f:=fun u=>f u.1) (hf.1.smooth.continuous.comp continuous_subtype_val)]
  unfold sphereTau
  rw [div_mul_eq_mul_div,←integral_mul_const]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro w hw
  have hw0:0<ρ*w:=mul_pos hρ hw.1
  have hw1:ρ*w<1:=(mul_le_mul_of_nonneg_left hw.2.le hρ.le).trans_lt (by simpa using hρ1)
  dsimp only
  rw [spherePoisson_harmonic_multiplier hd hw0 hw1 hf]
  ring

#print axioms spherePotential_harmonic_multiplier
end
end R248.Actual
