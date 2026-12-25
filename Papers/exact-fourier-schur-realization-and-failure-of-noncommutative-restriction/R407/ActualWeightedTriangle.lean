import R407.ActualSchattenNorm
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
variable {K I:Type*}[Fintype K][Fintype I]

def weightedSchattenNorm (p:ℝ)(w:K→ℝ)(A:K→Matrix I I ℂ):ℝ :=
  (∑k:K,w k*(finiteSchatten p (A k))^p)^(1/p)

lemma weightedSchattenNorm_nonneg (p:ℝ)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    0≤weightedSchattenNorm p w A :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))) _

lemma weightedSchattenNorm_pow {p:ℝ}(hp:0<p)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    (weightedSchattenNorm p w A)^p=∑k:K,w k*(finiteSchatten p (A k))^p := by
  unfold weightedSchattenNorm
  rw [←Real.rpow_mul (Finset.sum_nonneg (fun k _=>mul_nonneg (hw k) (Real.rpow_nonneg (finiteSchatten_nonneg p _) _))),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

lemma weightedSchattenNorm_eq_real {p:ℝ}(hp:0<p)(w:K→ℝ)(hw:∀k,0≤w k)(A:K→Matrix I I ℂ):
    weightedSchattenNorm p w A=finiteRealPNorm p (fun k=>w k^(1/p)*finiteSchatten p (A k)) := by
  unfold weightedSchattenNorm finiteRealPNorm
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)),
    Real.mul_rpow (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _),←Real.rpow_mul (hw k),
    show (1/p)*p=1 by field_simp,Real.rpow_one]

/-- Genuine weighted finite-cell Schatten Minkowski for arbitrary input
matrices, including zero-measure cells. -/
theorem weightedSchattenNorm_triangle {p:ℝ}(hp:1≤p)(w:K→ℝ)(hw:∀k,0≤w k)
    (A B:K→Matrix I I ℂ):
    weightedSchattenNorm p w (A+B)≤weightedSchattenNorm p w A+weightedSchattenNorm p w B := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let x:K→ℝ:=fun k=>w k^(1/p)*finiteSchatten p (A k)
  let y:K→ℝ:=fun k=>w k^(1/p)*finiteSchatten p (B k)
  rw [weightedSchattenNorm_eq_real hp0 w hw (A+B),weightedSchattenNorm_eq_real hp0 w hw A,
    weightedSchattenNorm_eq_real hp0 w hw B]
  change _≤finiteRealPNorm p x+finiteRealPNorm p y
  apply le_trans _ (finiteRealPNorm_triangle hp x y)
  unfold finiteRealPNorm
  apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) _
    (by positivity:0≤1/p)
  apply Finset.sum_le_sum
  intro k hk
  have hx:0≤x k:=mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)
  have hy:0≤y k:=mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)
  change |w k^(1/p)*finiteSchatten p ((A+B) k)|^p≤|x k+y k|^p
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)),
    abs_of_nonneg (add_nonneg hx hy)]
  apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (hw k) _) (finiteSchatten_nonneg _ _)) _
    hp0.le
  change w k^(1/p)*finiteSchatten p (A k+B k)≤x k+y k
  unfold x y
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (finiteSchatten_triangle _ _ hp) (Real.rpow_nonneg (hw k) _)

end
end R407
