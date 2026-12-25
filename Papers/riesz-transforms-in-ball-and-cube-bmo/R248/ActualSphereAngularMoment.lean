import R248.ActualSphereAngularMass
import R248.ActualSpherePotentialCS
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.SphereBetaAlgebra
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

def sphereAngularMeasureWeight {d:ℕ} (ρ:ℝ) (j:Fin d) (u:UnitSphere d):ℝ:=
  spherePotentialScalar d ρ (u.1 j)
lemma sphereAngularMeasureWeight_pos {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (j:Fin d) (u:UnitSphere d):
    0<sphereAngularMeasureWeight ρ j u :=
  Real.rpow_pos_of_pos (D_rho_pos hρ hρ1 (sphere_coord_abs_le j u)) _
lemma sphereAngularMeasureWeight_cont {d:ℕ} {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1) (j:Fin d):
    Continuous (sphereAngularMeasureWeight ρ j) :=by
  unfold sphereAngularMeasureWeight spherePotentialScalar
  simpa only [sphereAxisUnit_inner] using sphereZonalPower_cont hρ hρ1 (-((d:ℝ)-1)/2) (sphereAxisUnit j)
lemma sphereAngular_weight_mass {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,sphereAngularMeasureWeight ρ j u ∂sphereProb d)=sphereAngularA d ρ :=by
  unfold sphereAngularMeasureWeight
  simpa only [sphereAxisUnit_inner] using spherePotential_mass hd hρ hρ1 (sphereAxisUnit j)
lemma sphereAngular_weight_first {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,u.1 j*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=sphereTau d 1 ρ :=by
  unfold sphereAngularMeasureWeight
  simpa only [sphereAxisUnit_inner] using spherePotential_first_moment hd hρ hρ1 (sphereAxisUnit j)
lemma sphereAngular_weight_gap {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (j:Fin d):
    (∫ u:UnitSphere d,(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d) =
      sphereAngularA d ρ-sphereTau d 1 ρ :=by
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  simp_rw [sub_mul,one_mul]
  rw [integral_sub (sphereProb_integrable_cont (by omega) hw)
    (sphereProb_integrable_cont (by omega) ((sphere_coord_cont j).mul hw)),
    sphereAngular_weight_mass hd hρ hρ1,sphereAngular_weight_first hd hρ hρ1]

/-- All actual transverse coordinates have identical second moments after
the zonal weight. Reflection and permutation act on true surface measure. -/
lemma sphereAngular_transverse_eq {d:ℕ} {ρ:ℝ} (j i k:Fin d) (hij:i≠j) (hkj:k≠j):
    (∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      (∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) := by
  have h:=(sphereProb_invariant (swapCoordinate i k)).integral_comp
    (sphereIsometry (swapCoordinate i k)).measurableEmbedding
    (fun u:UnitSphere d=>(u.1 i)^2*sphereAngularMeasureWeight ρ j u)
  change (∫ u:UnitSphere d,((swapCoordinate i k) u.1 i)^2*
    spherePotentialScalar d ρ ((swapCoordinate i k) u.1 j) ∂sphereProb d)=_ at h
  have he (u:Space d):(swapCoordinate i k u) i=u k := by
    rw [swapCoordinate_apply,Equiv.swap_apply_left]
  have he2 (u:Space d):(swapCoordinate i k u) j=u j :=by
    rw [swapCoordinate_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj)]
  simp_rw [he,he2] at h
  exact h.symm

lemma sphereAngular_transverse_sum {d:ℕ} (hd:2≤d) {ρ:ℝ} (hρ:0≤ρ) (hρ1:ρ<1)
    (j i:Fin d) (hij:i≠j):
    ((d:ℝ)-1)*(∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) =
      ∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d := by
  classical
  let s:Finset (Fin d):=univ.erase j
  have hcard:s.card=d-1:=by simp [s]
  have hw:=sphereAngularMeasureWeight_cont hρ hρ1 j
  have hi (k:Fin d):Integrable (fun u:UnitSphere d=>(u.1 k)^2*sphereAngularMeasureWeight ρ j u)
    (sphereProb d):=sphereProb_integrable_cont (by omega) (((sphere_coord_cont k).pow 2).mul hw)
  have hsum :(∑ k∈s,∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      ∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    rw [←integral_finset_sum _ (fun k hk=>hi k)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    rw [←Finset.sum_mul]
    have h:=Finset.sum_erase_add _ (fun k:Fin d=>(u.1 k)^2) (mem_univ j)
    rw [sphere_coord_sq_sum u] at h
    dsimp only at h
    congr 1
    change (∑ k∈univ.erase j,(u.1 k)^2)=1-(u.1 j)^2
    linarith
  have he : (∑ k∈s,∫ u:UnitSphere d,(u.1 k)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d)=
      ∑ _k∈s,∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    apply Finset.sum_congr rfl
    intro k hk
    exact sphereAngular_transverse_eq j k i (Finset.mem_erase.mp hk).1 hij
  rw [he,Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_sub (by omega)] at hsum
  push_cast at hsum
  exact hsum

lemma sphereAngular_transverse_bound {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (j i:Fin d) (hij:i≠j):
    (∫ u:UnitSphere d,(u.1 i)^2*sphereAngularMeasureWeight ρ j u ∂sphereProb d) ≤
      2*(sphereAngularA d ρ-sphereTau d 1 ρ)/((d:ℝ)-1) :=by
  have h:=sphereAngular_transverse_sum (by omega) hρ.le hρ1 j i hij
  have hw:=sphereAngularMeasureWeight_cont hρ.le hρ1 j
  have h1:Integrable (fun u:UnitSphere d=>(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u) (sphereProb d):=
    sphereProb_integrable_cont (by omega) ((continuous_const.sub ((sphere_coord_cont j).pow 2)).mul hw)
  have h2:Integrable (fun u:UnitSphere d=>2*(1-u.1 j)*sphereAngularMeasureWeight ρ j u) (sphereProb d):=
    sphereProb_integrable_cont (by omega)
    ((continuous_const.mul (continuous_const.sub (sphere_coord_cont j))).mul hw)
  have hh:(∫ u:UnitSphere d,(1-(u.1 j)^2)*sphereAngularMeasureWeight ρ j u ∂sphereProb d)≤
      ∫ u:UnitSphere d,2*(1-u.1 j)*sphereAngularMeasureWeight ρ j u ∂sphereProb d :=by
    apply integral_mono h1 h2
    intro u
    apply mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1-u.1 j)]) (sphereAngularMeasureWeight_pos hρ.le hρ1 j u).le
  simp_rw [mul_assoc (2:ℝ),integral_const_mul,sphereAngular_weight_gap hd hρ hρ1] at hh
  have hd3:(3:ℝ)≤d:=by exact_mod_cast hd
  have hdR:0<(d:ℝ)-1:=by linarith
  apply (le_div_iff₀ hdR).mpr
  rw [mul_comm,h]
  exact hh

#print axioms sphereAngular_transverse_bound
end
end R248.Actual
