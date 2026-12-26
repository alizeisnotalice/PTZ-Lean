import R339.CSWZFurstDensityGain
import R339.CSWZPositiveKTTransfer
import R339.CSWZBranchProfileLocalGeometry
import R339.CSWZFurstUniformExponent
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma baseScale_macroExp (B n:ℕ)(a:ℝ):
    (baseScale B n)^a=Real.exp (macroLog B*(-a*(n:ℝ))):=by
  rw [Real.rpow_def_of_pos (baseScale_pos B n),baseScale_log]
  congr 1
  ring

lemma cubeBranchLog_cardExp {d B n:ℕ}{U:Finset (Param d)}(hB:0 < B)
    (hUg:GridPoints (baseScale B n) U)(hU:U.Nonempty):
    (U.card:ℝ)=Real.exp (macroLog B*cubeBranchLog B U n):=by
  rw [←cubeBranchLog_log_eq hB,cubeParent_id hUg,Real.exp_log (by exact_mod_cast hU.card_pos)]

/-- Fixed-scale actual positive-chart Katz–Tao gain, universally
quantified over the point and shading configurations. This interface
is supplied by KTFurst_positive, not an axiom. -/
def PositiveKTAt (B k m j:ℕ)(s ε loss:ℝ):Prop:=
  ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridKatzTao (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^loss*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

/-- Local actual branch tail => KT lower gain, retaining the
terminal cardinal exponent of the uniform reference and the full
loss for choosing a dense subconfiguration. -/
theorem actual_dense_branch_KT_gain {B k m j:ℕ}(hB:0 < B)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)
    (hU:CubeUniform B j U)(hHalf:∀p∈U,∀i,0 ≤ p i∧p i < 1)
    (s C ε ξ loss e:ℝ)
    (hC:0 < C)(hCSp:C ≤ (baseScale B j)^(-ε))
    (hDen:C ≤ Real.exp (macroLog B*e))
    (hKTconst:(baseScale B j)^(-ξ)*((2:ℝ)^B)^(k:ℝ) ≤ (baseScale B j)^(-ε))
    (hTail:∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+ξ*(j:ℝ))
    (H:PositiveKTAt B k m j s ε loss):
    DenseFurstGain B k m j U s C (cubeBranchLog B U j-e-loss*(j:ℝ)):=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  let δ:=baseScale B j
  have hδ:=baseScale_pos B j
  have hKT:=uniform_tail_literal_KT hB hUg hU hPU (Nat.cast_nonneg (α:=ℝ) k) hTail
  have hKT':LiteralGridKatzTao δ (k:ℝ) (δ^(-ε)) (B*j) P:=by
    intro i hi v
    exact (hKT i hi v).trans (mul_le_mul_of_nonneg_right hKTconst (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _))
  have hSp':∀p∈P,directionGridSpread (B*j) (S p) s (δ^(-ε)):=fun p hp=>
    directionGridSpread_mono_constant hCSp (hSp p hp)
  have hLoc:=H P hP (fun p hp=>hHalf p (hPU hp)) (gridPoint_subset hUg hPU) hKT' M hM S hS hDir hSp'
  have hpLow:Real.exp (macroLog B*(cubeBranchLog B U j-e)) ≤ (P.card:ℝ):=by
    rw [show macroLog B*(cubeBranchLog B U j-e)=macroLog B*cubeBranchLog B U j-macroLog B*e by ring,
      Real.exp_sub,←cubeBranchLog_cardExp hB hUg (cubeUniform_nonempty hU)]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hDensity.trans ((mul_le_mul_of_nonneg_right hDen (Nat.cast_nonneg _)).trans_eq (by ring)))
  have hExp:Real.exp (macroLog B*(cubeBranchLog B U j-e-loss*(j:ℝ)))=
      δ^loss*Real.exp (macroLog B*(cubeBranchLog B U j-e)):=by
    rw [baseScale_macroExp,←Real.exp_add]
    congr 1;ring
  rw [hExp]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpLow (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)).trans hLoc

/-- Actual dense near-linear block => the regular sticky estimate.
The loss and every comparison of point/concentration constants are
explicit; all point and direction quantifiers are the original ones. -/
theorem actual_dense_branch_regular_gain {B k m j:ℕ}(hB:0 < B)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)
    (hU:CubeUniform B j U)(hBox:∀p∈U,p∈unitCube (k+m))
    (s C ε ξ t η:ℝ)(ht:0 ≤ t)(hξ:0 ≤ ξ)(hC:0 ≤ C)
    (hCSp:C ≤ (baseScale B j)^(-ε))
    (hRegconst : max (C*(baseScale B j)^(-ξ))
      ((5:ℝ)^(2*(k+m))*((2:ℝ)^B)^(2*t)*(2:ℝ)^t*(baseScale B j)^(-2*ξ)) ≤ (baseScale B j)^(-ε))
    (hNear:∀i ≤ j,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(j:ℝ))
    (H:∀P:Finset (Param (k+m)),RegularGridSupport (B*j) P t ((baseScale B j)^(-ε))→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η-min t k)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card):
    DenseFurstGain B k m j U s C ((min t k-η)*(j:ℝ)):=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  have hReg:=regularGridSupport_mono hRegconst
    (uniform_nearlinear_dense_regular hB hUg hU hBox hPU hP ht hξ hC hDensity hNear)
  have hSp':∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)):=fun p hp=>
    directionGridSpread_mono_constant hCSp (hSp p hp)
  have hDir':∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m):=fun p hp g hg=>
    strictGridDirection_unit (hDir p hp g hg)
  have hLoc:=H P hReg M hM S hS hDir' hSp'
  rw [baseScale_macroExp] at hLoc
  convert hLoc using 2 <;> ring

end
end R339.CSWZ
