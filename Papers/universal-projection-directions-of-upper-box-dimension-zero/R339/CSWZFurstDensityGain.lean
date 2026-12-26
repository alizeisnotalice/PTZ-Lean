import R339.CSWZFurstDensitySplit
import R339.CSWZFurstPathState
import R339.CSWZActualBranchProfile
import R339.CSWZFurstGainArithmetic
import R339.CSWZGridDirectionStrict
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- An actual local normalized affine-cell gain, for every dense
subconfiguration of the specified genuine uniform point reference.
The exponent is measured in B-level log units. -/
def DenseFurstGain (B k m j:ℕ)(U:Finset (Param (k+m)))(γ C a:ℝ):Prop:=
  ∀P:Finset (Param (k+m)),P.Nonempty→P⊆U→(U.card:ℝ) ≤ C*P.card→
  ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
  (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
  (∀p∈P,directionGridSpread (B*j) (S p) γ C)→
  Real.exp (macroLog B*a)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

lemma denseGain_trivial (B k m j:ℕ)(U:Finset (Param (k+m)))(γ C:ℝ):
    DenseFurstGain B k m j U γ C 0:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  obtain ⟨p,hp⟩:=hP
  have H:=affineGridFamily_shading_lower (j:=B*j) (S:=S) hp
  rw [hS p hp] at H
  simpa only [mul_zero,Real.exp_zero,one_mul] using (show (M:ℝ) ≤ (affineGridFamily (B*j) P S).card by exact_mod_cast H)

lemma denseGain_mono_constant {B k m j:ℕ}{U:Finset (Param (k+m))}{γ C C' a:ℝ}
    (hC:C ≤ C')(H:DenseFurstGain B k m j U γ C' a):
    DenseFurstGain B k m j U γ C a:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  exact H P hP hPU (hDensity.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))) M hM S hS hDir
    (fun p hp=>directionGridSpread_mono_constant hC (hSp p hp))

lemma denseGain_mono_exponent {B k m j:ℕ}{U:Finset (Param (k+m))}{γ C a a':ℝ}
    (hB:0 < B)(ha:a ≤ a')(H:DenseFurstGain B k m j U γ C a'):
    DenseFurstGain B k m j U γ C a:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (macroLog_pos hB).le))
    (Nat.cast_nonneg _)).trans (H P hP hPU hDensity M hM S hS hDir hSp)

/-- Actual density-preserving geometric split receives the two
separate local estimates, with an explicit logarithmic loss. No
independence of shadings or approximate point-grid identity. -/
theorem actual_denseGain_split {B k m j n Jbase:ℕ}(hB:0 < B)(hn:n ≤ j)(hj:j ≤ Jbase)
    (U:Finset (Param (k+m)))(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C a b:ℝ)(hC:1 ≤ C):
    let N:=(B*Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    DenseFurstGain B k m n (cubeParent B n U) γ (K*C) a →
    (∀q∈cubeParent B n U,DenseFurstGain B k m (j-n) (uniformZoomLevel B n (j-n) U q) γ (K*C) b) →
    DenseFurstGain B k m j U γ C (a+b-Real.log (furstProductLoss k m N)/macroLog B):=by
  let N:=(B*Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  dsimp only
  intro HC HF P hPn hPU hDensity M hM S hS hDir hSp
  have hDirU:∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m):=fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg)
  obtain ⟨hN,hMN⟩:=actual_grid_configuration_bound (Nat.mul_le_mul_left B hj) P hPn
    (gridPoint_subset hUg hPU) (fun p hp=>hBox p (hPU hp)) S M hS hDirU
  obtain ⟨R⟩:=actual_furst_density_step hn U P hUg hU hBox hPU hPn S M N hM hMN hN γ C hC hDensity hS hDirU hSp
  let D:=R.split
  have hK:=regularStepLoss_bounds (k+m) N 0
  have hC0:0 ≤ C:=by linarith
  have hcSp:∀q∈D.Q,directionGridSpread (B*n) (D.T q) γ (K*C):=fun q hq=>
    directionGridSpread_mono_constant (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.1 hC0) (D.T_spread q hq)
  have hCoarseDir:∀q∈D.Q,∀g∈D.T q,StrictGridDirection (B*n) g:=by
    intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact strictGridDirection_parent v (hDir p (R.P0_sub (Finset.mem_filter.mp hp).1) v hv)
  have hCoarse:=HC D.Q R.Q_nonempty R.Q_sub R.Q_density D.Mc D.Mc_pos D.T D.T_card hCoarseDir hcSp
  obtain ⟨q,hq⟩:=R.Q_nonempty
  let Z:=zoomPoints (B*n) q (D.W q)
  let SZ:=zoomShadings (B*n) q (D.Z q)
  have hZpos:Z.Nonempty:=(R.zoom_nonempty q hq).image _
  have hZsub:Z⊆uniformZoomLevel B n (j-n) U q:=R.zoom_sub q hq
  have hZdensity:((uniformZoomLevel B n (j-n) U q).card:ℝ) ≤ K*C*Z.card:=by
    rw [show Z.card=(D.W q).card from zoomPoints_card _ _ _]
    exact R.zoom_density q hq
  have hZcard:∀x∈Z,(SZ x).card=D.Mz q:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings
    rw [zoomMap_inv]
    exact D.Z_card q hq p hp
  have hScale:B*j-B*n=B*(j-n):=(Nat.mul_sub_left_distrib _ _ _).symm
  have hZdir:∀x∈Z,∀g∈SZ x,StrictGridDirection (B*(j-n)) g:=by
    intro x hx g hg
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings at hg
    rw [zoomMap_inv] at hg
    rw [←hScale]
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact strictGridDirection_parent v (hDir p (R.P0_sub (Finset.mem_filter.mp (D.W_sub q hq hp)).1) v (D.fine_sub q hq p hp hv))
  have hzSp:∀x∈Z,directionGridSpread (B*(j-n)) (SZ x) γ (K*C):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings
    rw [zoomMap_inv,←hScale]
    exact directionGridSpread_mono_constant (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2 hC0) (D.Z_spread q hq p hp)
  have hFine:=HF q (R.Q_sub hq) Z hZpos hZsub hZdensity (D.Mz q) (D.Mz_pos q hq) SZ hZcard hZdir hzSp
  have hProd:=D.product q hq
  rw [hScale] at hProd
  have hMono:(affineGridFamily (B*j) R.P0 S).card ≤ (affineGridFamily (B*j) P S).card:=
    Finset.card_le_card (affineGridFamily_mono R.P0_sub (fun _ _=>Finset.Subset.refl _))
  have hP':(affineGridFamily (B*n) D.Q D.T).card*(affineGridFamily (B*(j-n)) Z SZ).card*M≤
      furstProductLoss k m N*(affineGridFamily (B*j) P S).card*D.Mc*D.Mz q:=
    hProd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMono)))
  exact denseGain_product_arith (macroLog_pos hB) (by unfold furstProductLoss furstLoss;positivity)
    (by exact_mod_cast hM) (by exact_mod_cast D.Mc_pos) (by exact_mod_cast D.Mz_pos q hq)
    (by positivity) (by positivity) hCoarse hFine (by exact_mod_cast hP')

end
end R339.CSWZ
