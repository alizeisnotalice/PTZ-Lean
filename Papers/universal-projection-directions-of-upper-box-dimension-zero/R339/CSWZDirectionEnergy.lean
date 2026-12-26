import R339.CSWZActualMatrixFlattening
import R339.CSWZFiniteRelationEnergy
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma finite_grid_neighbor_degree {d:ℕ}{δ:ℝ}(hδ:0 < δ)(Z:Finset (Param d))(hZ:GridPoints δ Z)
    (J:ℕ)(z:Param d):
    (Z.filter fun y=>dist y z ≤ (J:ℝ)*δ).card ≤ (2*J+3)^d := by
  let Q := Z.filter fun y=>dist y z ≤ (J:ℝ)*δ
  have hQg := gridPoint_subset hZ (Finset.filter_subset _ _ : Q⊆Z)
  have hSub:Q.image (gridIndex δ)⊆gridNeighbors ((J:ℤ)+1) (gridIndex δ z) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact gridNeighbors_mem (gridIndex_near hδ y z J (Finset.mem_filter.mp hy).2)
  have hC := Finset.card_le_card hSub
  change projectionCoverCount δ Q ≤ _ at hC
  rw [gridPoint_card hδ hQg,gridNeighbors_card (by positivity:0 ≤ (J:ℤ)+1)] at hC
  have he:(2*((J:ℤ)+1)+1).toNat=2*J+3 := by omega
  rwa [he] at hC

lemma grid_sum_closed {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}
    (hP:GridPoints δ P)(hQ:GridPoints δ Q):GridPoints δ (P+Q) := by
  intro x hx
  obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨u,rfl⟩ := hP p hp
  obtain ⟨v,rfl⟩ := hQ q hq
  exact ⟨u+v,gridCenter_add _ _ _⟩

lemma sumMap_image_eq {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(f:I→G):
    (A×ˢF).image (fun p=>p.1+f p.2)=A+F.image f := by
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨p.1,(Finset.mem_product.mp hp).1,f p.2,Finset.mem_image.mpr ⟨p.2,(Finset.mem_product.mp hp).2,rfl⟩,rfl⟩
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨(a,i),Finset.mem_product.mpr ⟨ha,hi⟩,rfl⟩

lemma sumMap_count {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)(f:I→G)(z:G):
    pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z=
      ∑i∈F,if z-f i∈A then (1:ℝ) else 0 := by
  unfold pushWeight
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [←eq_sub_iff_add_eq]
  rw [Finset.sum_ite_eq']

lemma normalized_sumMap_conv {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (f:I→G)(z:G):
    finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F (uniformFiniteWeight F) f) z =
      pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z*((A.card:ℝ)⁻¹*(F.card:ℝ)⁻¹) := by
  rw [sumMap_count]
  have hW := weighted_fiber_factor F (fun _=>1) f (fun b=>if z-b∈A then (1:ℝ) else 0)
  simp only [one_mul] at hW
  have hDE:(fun x y:G=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq G):=Subsingleton.elim _ _
  rw [hDE] at hW
  rw [hW,Finset.sum_mul]
  unfold finiteConv
  apply Finset.sum_congr rfl
  intro b hb
  by_cases h:z-b∈A
  · rw [if_pos h,if_pos h]
    unfold uniformFiniteWeight pushWeight
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    ring
  · simp [h]

lemma uniform_l2_square {I:Type*}(A:Finset I)(hA:A.Nonempty):
    (finiteL2 A (uniformFiniteWeight A))^2=(A.card:ℝ)⁻¹ := by
  rw [finiteL2_sq]
  unfold finiteL2Square uniformFiniteWeight
  rw [Finset.sum_const,nsmul_eq_mul]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring

/-- Exact weighted multiplicity identity specialized to
actual finite point sums. The hybrid coincidence count
is not replaced by an unweighted support size. -/
lemma sumMap_count_energy {G I:Type*}[AddCommGroup G][DecidableEq G](A:Finset G)(F:Finset I)
    (hA:A.Nonempty)(hF:F.Nonempty)(f:I→G):
    ∑z∈A+F.image f,(pushWeight (A×ˢF) (fun _=>1) (fun p=>p.1+f p.2) z)^2 =
      ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image f)
        (finiteConv A (F.image f) (uniformFiniteWeight A) (pushWeight F (uniformFiniteWeight F) f)))^2 := by
  rw [finiteL2_sq]
  unfold finiteL2Square
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [normalized_sumMap_conv]
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  field_simp [hA'.ne',hF'.ne']

def indexedDirectionEnergy {k m:ℕ}(B N C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))(b:Param m):ℕ := 
  (((A×ˢF)×ˢ(A×ˢF)).filter fun p=>
    dist (p.1.1+slopeApply (directionCenter B N p.1.2) b)
      (p.2.1+slopeApply (directionCenter B N p.2.2) b) ≤ (C:ℝ)*baseScale B N).card

/-- Genuine indexed approximate energy from actual
flattening. Each original pair coincidence maps to a
bounded-degree relation among actual snapped sums. Exact
multiplicities and symmetric finite energy give the bound. -/
theorem indexed_energy_by_convolution {k m B N:ℕ}(C:ℕ)(A:Finset (Param k))(F:Finset (Fin (k*m)→ℕ))
    (b:Param m)(hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (baseScale B N) A):
    (indexedDirectionEnergy B N C A F b:ℝ) ≤ 
      ((2*C+7:ℕ):ℝ)^k * ((A.card:ℝ)*(F.card:ℝ))^2 *
        (finiteL2 (A+F.image (directionOutput B N b))
          (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
            (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))))^2 := by
  let δ := baseScale B N
  let S := A×ˢF
  let f := fun p:Param k×(Fin (k*m)→ℕ)=>p.1+directionOutput B N b p.2
  let Z := A+F.image (directionOutput B N b)
  let R := fun x y:Param k=>dist x y ≤ ((C+2:ℕ):ℝ)*δ
  let Raw := fun p:Param k×(Fin (k*m)→ℕ)=>p.1+slopeApply (directionCenter B N p.2) b
  have hRaw:∀p,dist (f p) (Raw p) ≤ δ := by
    intro p
    unfold f Raw directionOutput
    rw [dist_add_left,dist_comm]
    exact snap_dist (baseScale_pos _ _) _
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
  have hZ:GridPoints δ Z := grid_sum_closed hAg (directionOutput_grid b F)
  have hDeg:∀z∈Z,((Z.filter fun y=>R z y).card:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k := by
    intro z hz
    have H := finite_grid_neighbor_degree (baseScale_pos B N) Z hZ (C+2) z
    rw [show 2*(C+2)+3=2*C+7 by ring] at H
    unfold R
    simp_rw [dist_comm z]
    exact_mod_cast H
  have hCard := Finset.card_le_card hSub
  change indexedDirectionEnergy B N C A F b ≤ _ at hCard
  have HC: (indexedDirectionEnergy B N C A F b:ℝ) ≤ (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ) := by exact_mod_cast hCard
  rw [show (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ)=
    ∑_∈(S×ˢS).filter (fun p=>R (f p.1) (f p.2)),(1:ℝ) by simp,Finset.sum_filter,Finset.sum_product] at HC
  have H := finite_relation_transport S (fun _=>1) f R
  simp only [mul_one] at H
  have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
  rw [hDE] at H
  rw [H] at HC
  have hfEq:S.image f=Z := sumMap_image_eq A F (directionOutput B N b)
  rw [hfEq] at HC
  have HBound := weighted_relation_degree_bound Z (pushWeight S (fun _=>1) f) R _ hSym hDeg
  have hEq:(∑z∈Z,(pushWeight S (fun _=>1) f z)^2)=
    ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (directionOutput B N b))
      (finiteConv A (F.image (directionOutput B N b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (directionOutput B N b))))^2 := 
      sumMap_count_energy A F hA hF (directionOutput B N b)
  rw [hEq] at HBound
  exact HC.trans (HBound.trans_eq (by ring))

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual indexed hybrid energy consequence (source
Theorem 3.2, (3.3)) in the R339 slope chart, with explicit
dimension-only constant depending on integer fudge C. -/
theorem actual_matrix_flattening_energy {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-ε))→
      ∀b:Param m,(∀i,|b i| ≤ 2)→(baseScale B N)^ε ≤ euclideanDist b 0→∀C:ℕ,
      (indexedDirectionEnergy B N C A F b:ℝ) ≤ 
        ((2*C+7:ℕ):ℝ)^k*(baseScale B N)^(2*ε)*(A.card:ℝ)*(F.card:ℝ)^2 := by
  obtain ⟨ε,hε,J,H⟩ := actual_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn C
  let δ := baseScale B N
  let P := F.image (directionOutput B N b)
  let u := uniformFiniteWeight A
  let v := pushWeight F (uniformFiniteWeight F) (directionOutput B N b)
  have hFlat := H B N hj A hA hAg hAb hAc F hF hFC hSpread b hb hbn
  change finiteL2 (A+P) (finiteConv A P u v) < δ^ε*finiteL2 A u at hFlat
  have hSq: (finiteL2 (A+P) (finiteConv A P u v))^2 ≤ δ^(2*ε)*(A.card:ℝ)⁻¹ := by
    have H' := (pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat.le 2)
    rw [mul_pow,←Real.rpow_mul_natCast (baseScale_pos B N).le] at H'
    norm_num only [Nat.cast_ofNat] at H'
    rwa [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at H' 
  have Hbound := indexed_energy_by_convolution C A F b hA hF hAg
  change (indexedDirectionEnergy B N C A F b:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k*((A.card:ℝ)*(F.card:ℝ))^2*
    (finiteL2 (A+P) (finiteConv A P u v))^2 at Hbound
  refine Hbound.trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq ?_)
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring
end
end R339.CSWZ
