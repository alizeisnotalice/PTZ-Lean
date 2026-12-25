import R411.ArrangementActual
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def vertexCoeff (d:ℕ):ℝ := 2^d
def wallCoeff (d W:ℕ):ℝ := (2:ℝ)^d*d*W*(max (W:ℝ) 1)^(d-1)

lemma wall_power {N W r:ℕ}:
    ((N:ℝ)+W)^r ≤ (max (W:ℝ) 1)^r*((N:ℝ)+1)^r:=by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have Z:(N:ℝ) ≤ max (W:ℝ) 1*N:=(le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right _ _))
  rw [mul_add,mul_one]
  linarith [le_max_left (W:ℝ) 1]

lemma vertexCoeff_pos (d:ℕ):0<vertexCoeff d:=by unfold vertexCoeff;positivity
lemma wallCoeff_nonneg (d W:ℕ):0≤wallCoeff d W:=by unfold wallCoeff;positivity

theorem actualArrangement_bound {d N W:ℕ}(hd:0<d)
    (A:Fin N→DVec d)(b:Fin N→ℝ)(P:Fin W→DVec d)(e:Fin W→ℝ)
    (pNonzero:∀ j,P j≠0)(hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R):
    ∃ (M:ℕ)(η:Fin M→Fin (d+1)→DVec d),
      (M:ℝ)≤vertexCoeff d*chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N)
        +wallCoeff d W*((N:ℝ)+1)^(d-1) ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i j,¬∃ x∈convexHull ℝ (range (η i)),∃ y∈convexHull ℝ (range (η i)),
         0<b j+inner ℝ (A j) x ∧ b j+inner ℝ (A j) y<0) :=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨M,η,bound,rest⟩:=actualArrangement_counted A b P e pNonzero hi R hb
  refine ⟨M,η,bound.trans ?_,rest⟩
  unfold vertexCoeff wallCoeff
  have eq:r+1-1=r:=by omega
  rw [eq,mul_add]
  apply add_le_add_left
  have H:=mul_le_mul_of_nonneg_left (wall_power (N:=N) (W:=W) (r:=r)) (show 0≤(2:ℝ)^(r+1)*((r+1:ℕ):ℝ)*W by positivity)
  push_cast at *
  simpa only [mul_assoc] using H

end
end R411.Arrangement
