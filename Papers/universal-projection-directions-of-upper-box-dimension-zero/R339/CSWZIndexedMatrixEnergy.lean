import R339.CSWZIndexedMatrixFlattening
import R339.CSWZDirectionEnergy
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def indexedMatrixDirectionEnergy {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m):ℕ := 
  (((A×ˢF)×ˢ(A×ˢF)).filter fun p=>
    dist (p.1.1+slopeApply (center p.1.2) b)
      (p.2.1+slopeApply (center p.2.2) b) ≤ (C:ℝ)*dyScale j).card

theorem indexed_matrix_energy_by_convolution {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)
    (b:Param m)(hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (dyScale j) A):
    (indexedMatrixDirectionEnergy j C center A F b:ℝ) ≤ 
      ((2*C+7:ℕ):ℝ)^k * ((A.card:ℝ)*(F.card:ℝ))^2 *
        (finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
          (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
            (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let R := fun x y:Param k=>dist x y ≤ ((C+2:ℕ):ℝ)*δ
  let Raw := fun p:Param k×I=>p.1+slopeApply (center p.2) b
  have hRaw:∀p,dist (f p) (Raw p) ≤ δ := by
    intro p
    unfold f Raw indexedOutput
    rw [dist_add_left,dist_comm]
    exact snap_dist (dyScale_pos _) _
  have hSub:(S×ˢS).filter (fun p=>dist (Raw p.1) (Raw p.2) ≤ (C:ℝ)*δ)⊆
      (S×ˢS).filter (fun p=>R (f p.1) (f p.2)) := by
    intro p hp
    obtain ⟨hp,hD⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    unfold R
    have H1 := dist_triangle (f p.1) (Raw p.1) (f p.2)
    have H2 := dist_triangle (Raw p.1) (Raw p.2) (f p.2)
    rw [dist_comm (Raw p.2)] at H2
    push_cast
    linarith only [H1,H2,hRaw p.1,hRaw p.2,hD]
  have hSym:∀x y,R x y↔R y x := fun x y=>by unfold R;rw [dist_comm]
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hDeg:∀z∈Z,((Z.filter fun y=>R z y).card:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k := by
    intro z hz
    have H := finite_grid_neighbor_degree (dyScale_pos j) Z hZ (C+2) z
    rw [show 2*(C+2)+3=2*C+7 by ring] at H
    unfold R
    simp_rw [dist_comm z]
    exact_mod_cast H
  have hCard := Finset.card_le_card hSub
  change indexedMatrixDirectionEnergy j C center A F b ≤ _ at hCard
  have HC: (indexedMatrixDirectionEnergy j C center A F b:ℝ) ≤ (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ) := by exact_mod_cast hCard
  rw [show (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ)=
    ∑_∈(S×ˢS).filter (fun p=>R (f p.1) (f p.2)),(1:ℝ) by simp,Finset.sum_filter,Finset.sum_product] at HC
  have H := finite_relation_transport S (fun _=>1) f R
  simp only [mul_one] at H
  have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
  rw [hDE] at H
  rw [H] at HC
  have hfEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  rw [hfEq] at HC
  have HBound := weighted_relation_degree_bound Z (pushWeight S (fun _=>1) f) R _ hSym hDeg
  have hEq:(∑z∈Z,(pushWeight S (fun _=>1) f z)^2)=
    ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := 
      sumMap_count_energy A F hA hF (indexedOutput (dyScale j) center b)
  rw [hEq] at HBound
  exact HC.trans (HBound.trans_eq (by ring))

end
end R339.CSWZ
