import R356.ActualHarmonicPolynomial
import R248.ActualSphereIsotropy
import Mathlib.MeasureTheory.Measure.OpenPos
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

/-- The actual cone definition of sphere measure gives positive mass to every
nonempty relatively open spherical set. -/
theorem sphereProb_openPos {d:ℕ} (hd:0<d):(sphereProb d).IsOpenPosMeasure:=by
  have hS:(sphereSurface d).IsOpenPosMeasure:=by
    constructor
    intro s hs hne
    let e:=homeomorphUnitSphereProd (Space d)
    let J:Ioi (0:ℝ)→Prop:=fun r=>r.1<1
    have he : (Ioo (0:ℝ) 1 • (Subtype.val '' s) : Set (Space d)) =
        Subtype.val '' (e ⁻¹' (s ×ˢ Iio ⟨(1:ℝ),Set.mem_Ioi.2 one_pos⟩)) :=by
      rw [←Homeomorph.image_symm,image_image]
      ext x
      constructor
      · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨(v,⟨r,hr.1⟩),⟨hv,hr.2⟩,rfl⟩
      · rintro ⟨⟨v,r⟩,⟨hv,hr⟩,rfl⟩
        exact ⟨r.1,⟨r.2,hr⟩,v.1,⟨v,hv,rfl⟩,rfl⟩
    have hOpen:IsOpen (Ioo (0:ℝ) 1 • (Subtype.val '' s):Set (Space d)):=by
      rw [he]
      exact isOpen_compl_singleton.isOpenMap_subtype_val _ ((hs.prod isOpen_Iio).preimage e.continuous)
    obtain ⟨u,hu⟩:=hne
    have hNe:(Ioo (0:ℝ) 1 • (Subtype.val '' s):Set (Space d)).Nonempty:=
      ⟨(1/2:ℝ) • u.1,1/2,by norm_num,u.1,⟨u,hu,rfl⟩,rfl⟩
    unfold sphereSurface
    rw [Measure.toSphere_apply' _ hs.measurableSet,finrank_euclideanSpace_fin]
    exact mul_ne_zero (show (d:ℝ≥0∞) ≠ 0 by exact_mod_cast hd.ne') (hOpen.measure_ne_zero volume hNe)
  letI:=hS
  unfold sphereProb
  exact Measure.isOpenPosMeasure_smul (sphereSurface d) (ENNReal.inv_ne_zero.mpr (sphereMass_ne_top d))

lemma harmonic_eq_of_sphere_eq {d k:ℕ} (hd:0<d) {f g:Space d→ℝ}
    (hf:SphereHom k f) (hg:SphereHom k g)
    (he:∀ u:UnitSphere d,f u.1=g u.1):f=g:=by
  have hNZ:∀ x:Space d,x≠0→f x=g x:=by
    intro x hx
    let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have hx':x=‖x‖ • u.1:=by
      dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [hx',hf.scale _ (norm_pos_iff.mpr hx),hg.scale _ (norm_pos_iff.mpr hx),he]
  funext x
  by_cases hx:x=0
  · subst x
    by_cases hk:k=0
    · subst k
      let i:Fin d:=⟨0,hd⟩
      have hu: sphereAxis i≠0:=by intro h;simpa [h] using sphereAxis_norm i
      rw [←sphereHom_degree_zero_const hf (sphereAxis i),←sphereHom_degree_zero_const hg (sphereAxis i)]
      exact hNZ _ hu
    · have h2:1<(2:ℝ)^k:=one_lt_pow₀ (by norm_num) hk
      have hF:=hf.scale 2 (by norm_num) 0
      have hG:=hg.scale 2 (by norm_num) 0
      rw [smul_zero] at hF hG
      have hzF:f 0=0:=by nlinarith
      have hzG:g 0=0:=by nlinarith
      rw [hzF,hzG]
  · exact hNZ x hx

local instance sphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

/-- Restriction of an actual homogeneous harmonic polynomial to the genuine
surface L² space is injective, not merely an abstract spectral encoding. -/
theorem harmonicToLp_injective (d k:ℕ) [Fact (0<d)]:
    Function.Injective (sphereHarmonicToLp d k):=by
  letI:=sphereProb_openPos (d:=d) Fact.out
  intro f g h
  have hC:sphereHarmonicContinuous d k f=sphereHarmonicContinuous d k g:=
    (ContinuousMap.toLp_injective (sphereProb d)) h
  apply Subtype.ext
  apply Subtype.ext
  exact harmonic_eq_of_sphere_eq Fact.out f.1.2 g.1.2 (fun u=>congrArg (fun T:C(UnitSphere d,ℝ)=>T u) hC)

#print axioms harmonicToLp_injective
end
end R356.Actual
