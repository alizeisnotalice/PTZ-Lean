import R248.ActualKernelDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise
noncomputable section

abbrev UnitSphere (d:ℕ) := sphere (0:Space d) 1
def sphereSurface (d:ℕ) : Measure (UnitSphere d) := (volume : Measure (Space d)).toSphere
def sphereArea (d:ℕ) : ℝ := (sphereSurface d).real univ
def sphereProb (d:ℕ) : Measure (UnitSphere d) :=
  ((sphereSurface d) univ)⁻¹ • sphereSurface d

instance (d:ℕ) : IsFiniteMeasure (sphereSurface d) := by unfold sphereSurface; infer_instance
lemma sphereArea_eq (d:ℕ) :
    sphereArea d = (d:ℝ)*volume.real (ball (0:Space d) 1) := by
  unfold sphereArea sphereSurface
  rw [Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_eq (d:ℕ) :
    sphereSurface d univ = (d:ℝ≥0∞)*volume (ball (0:Space d) 1) := by
  unfold sphereSurface
  rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]

lemma sphereMass_pos {d:ℕ} (hd:0<d) : 0<sphereSurface d univ := by
  rw [sphereMass_eq]
  exact ENNReal.mul_pos (by exact_mod_cast hd.ne') (measure_ball_pos volume (0:Space d) one_pos).ne'
lemma sphereMass_ne_top (d:ℕ) : sphereSurface d univ ≠ ∞ := (measure_lt_top _ _).ne
lemma sphereArea_pos {d:ℕ} (hd:0<d) : 0<sphereArea d := by
  unfold sphereArea Measure.real
  exact ENNReal.toReal_pos (sphereMass_pos hd).ne' (sphereMass_ne_top d)

lemma sphereProb_univ {d:ℕ} (hd:0<d) : sphereProb d univ = 1 := by
  unfold sphereProb
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (sphereMass_pos hd).ne' (sphereMass_ne_top d)]
lemma sphereProb_probability {d:ℕ} (hd:0<d) : IsProbabilityMeasure (sphereProb d) :=
  ⟨sphereProb_univ hd⟩

lemma sphereSurface_integral_eq {d:ℕ} (hd:0<d) (f:UnitSphere d→ℝ) :
    (∫ u,f u ∂sphereSurface d) = sphereArea d * ∫ u,f u ∂sphereProb d := by
  unfold sphereProb
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (∫ u,f u ∂sphereSurface d) = sphereArea d * ((sphereArea d)⁻¹ * ∫ u,f u ∂sphereSurface d)
  rw [←mul_assoc,mul_inv_cancel₀ (sphereArea_pos hd).ne',one_mul]

lemma sphere_unit_norm {d:ℕ} (u:UnitSphere d) : ‖(u:Space d)‖=1 :=
  mem_sphere_zero_iff_norm.mp u.property

lemma sphere_polar_integral {d:ℕ} (hd:0<d) {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f:Space d→F} (hf:Integrable f volume) :
    (∫ x,f x) =
      ∫ u,∫ r:Ioi (0:ℝ),f (r.1 • (u:Space d)) ∂Measure.volumeIoiPow (d-1) ∂sphereSurface d := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→F := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = _ := integral_prod _ hG

lemma sphere_volume_gamma {d:ℕ} (hd:0<d) :
    volume.real (ball (0:Space d) 1) =
      (Real.sqrt Real.pi)^d / Real.Gamma ((d:ℝ)/2+1) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [Measure.real,EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le

lemma sphereArea_gamma {d:ℕ} (hd:0<d):
    sphereArea d=2*(Real.sqrt Real.pi)^d/Real.Gamma ((d:ℝ)/2) := by
  rw [sphereArea_eq,sphere_volume_gamma hd,Real.Gamma_add_one (by positivity)]
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hG := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  field_simp [hdR.ne',hG.ne']
  ring

def sphereRieszConstant (d:ℕ) : ℝ := sphereArea d*rieszConstant d/((d:ℝ)-1)
lemma sphereRieszConstant_gamma {d:ℕ} (hd:2≤d):
    sphereRieszConstant d =
      Real.Gamma (((d:ℝ)-1)/2)/(Real.sqrt Real.pi*Real.Gamma ((d:ℝ)/2)) := by
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have h1 : 0<((d:ℝ)-1)/2 := by linarith
  have h2 : 0<(d:ℝ)/2 := by linarith
  rw [sphereRieszConstant,sphereArea_gamma (by omega),rieszConstant,
    show ((d:ℝ)+1)/2=((d:ℝ)-1)/2+1 by ring,Real.Gamma_add_one h1.ne']
  have hp : Real.pi^(((d:ℝ)-1)/2+1) = (Real.sqrt Real.pi)^d * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le,← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [hp]
  have hg := Real.Gamma_pos_of_pos h2
  have hp' := Real.sqrt_pos_of_pos Real.pi_pos
  field_simp [hg.ne',hp'.ne',show (d:ℝ)-1≠0 by linarith]
  ring

#print axioms sphere_polar_integral
#print axioms sphereRieszConstant_gamma
end
end R248.Actual
