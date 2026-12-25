import R248.ActualSphereCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace R248.Actual
open Filter Set Finset
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

def sphereRadialPower {d:ℕ} (a:Space d) (p:ℝ) (x:Space d) : ℝ := (‖x-a‖^2)^(p/2)

lemma sphereRadialPower_contDiffAt {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (n:WithTop ℕ∞):
    ContDiffAt ℝ n (sphereRadialPower a p) x := by
  unfold sphereRadialPower
  have hs : ContDiff ℝ n (fun t:Space d=>‖t-a‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact hs.contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

lemma spherePartial_normSq_shift {d:ℕ} (a x:Space d) (i:Fin d):
    spherePartial (fun y=>‖y-a‖^2) i x=2*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq
  unfold spherePartial
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply]
  rw [sphereAxis_inner,PiLp.sub_apply,two_smul]
  ring

lemma spherePartial_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (sphereRadialPower a p) i x =
      p*(‖x-a‖^2) ^ (p/2-1)*(x i-a i) := by
  have hF : HasFDerivAt (fun y:Space d=>y-a) (ContinuousLinearMap.id ℝ (Space d)) x :=
    (hasFDerivAt_id x).sub_const a
  have h := hF.norm_sq.rpow_const (p:=p/2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  unfold spherePartial sphereRadialPower
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,smul_eq_mul,innerSL_apply]
  rw [sphereAxis_inner,PiLp.sub_apply]
  ring

lemma sphereGradient_radialPower {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereGradient (sphereRadialPower a p) x =
      (p*(‖x-a‖^2)^(p/2-1)) • (x-a) := by
  apply PiLp.ext
  intro i
  rw [sphereGradient_apply,spherePartial_radialPower hx p i]
  rfl

lemma spherePartial_eventually_eq {d:ℕ} {f g:Space d→ℝ} {x:Space d} (h:f=ᶠ[𝓝 x] g) (i:Fin d):
    spherePartial f i x=spherePartial g i x := by
  unfold spherePartial
  rw [h.fderiv_eq]

lemma sphereRadialPower_second {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ) (i:Fin d):
    spherePartial (spherePartial (sphereRadialPower a p) i) i x =
      p*(‖x-a‖^2)^(p/2-1)+p*(p-2)*(‖x-a‖^2)^(p/2-2)*(x i-a i)^2 := by
  have hEq : spherePartial (sphereRadialPower a p) i =ᶠ[𝓝 x]
      fun y=>p*sphereRadialPower a (p-2) y*(y i-a i) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [spherePartial_radialPower hy]
    unfold sphereRadialPower
    congr 2
    ring
  rw [spherePartial_eventually_eq hEq i]
  have hp : DifferentiableAt ℝ (sphereRadialPower a (p-2)) x :=
    (sphereRadialPower_contDiffAt hx (p-2) 1).differentiableAt le_rfl
  have hc : DifferentiableAt ℝ (fun y:Space d=>y i) x := (sphere_coord_proj_differentiable i).differentiableAt
  rw [spherePartial_mul (hp.const_mul p) (hc.sub_const (a i)),
    spherePartial_const_mul hp, spherePartial_radialPower hx (p-2) i]
  have hconst : spherePartial (fun y=>y i-a i) i x=1 := by
    rw [spherePartial_sub hc (differentiableAt_const _),spherePartial_coord]
    unfold spherePartial
    simp
  rw [hconst,mul_one]
  unfold sphereRadialPower
  rw [show (p-2)/2-1=p/2-2 by ring,show (p-2)/2=p/2-1 by ring]
  ring

lemma sphere_normSq_coords {d:ℕ} (x:Space d):
    ‖x‖^2=∑ i:Fin d,(x i)^2 := by
  simpa [Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) x

theorem sphereRadialPower_laplacian {d:ℕ} {a x:Space d} (hx:x≠a) (p:ℝ):
    sphereLaplacian (sphereRadialPower a p) x =
      p*(p+(d:ℝ)-2)*(‖x-a‖^2)^(p/2-1) := by
  unfold sphereLaplacian
  simp_rw [sphereRadialPower_second hx p,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum]
  have hsq : (∑ i:Fin d,(x i-a i)^2)=‖x-a‖^2 := by
    rw [sphere_normSq_coords]
    rfl
  rw [hsq]
  have hb:0<‖x-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hpr : (‖x-a‖^2)^(p/2-2)*‖x-a‖^2 = (‖x-a‖^2)^(p/2-1) := by
    calc
      _ = (‖x-a‖^2)^(p/2-2)*(‖x-a‖^2)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hb];congr 1;ring
  rw [mul_assoc (p*(p-2)),hpr]
  ring

theorem sphereFundamental_harmonic_off_pole {d:ℕ} {a x:Space d} (hx:x≠a):
    sphereLaplacian (sphereRadialPower a (2-(d:ℝ))) x=0 := by
  rw [sphereRadialPower_laplacian hx]
  ring

#print axioms sphereRadialPower_laplacian
#print axioms sphereFundamental_harmonic_off_pole
end
end R248.Actual
