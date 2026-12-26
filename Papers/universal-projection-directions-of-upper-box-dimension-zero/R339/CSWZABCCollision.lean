import R339.CSWZABCFirstMoment
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def collisionSum {I J:Type*}(S:Finset I)(f:I→J):ℝ := ∑i∈S,∑j∈S,if f i=f j then 1 else 0

lemma collisionSum_mono {I J:Type*}{P Q:Finset I}(h:P⊆Q)(f:I→J):
    collisionSum P f ≤ collisionSum Q f := by
  unfold collisionSum
  refine (Finset.sum_le_sum (s := P) (fun i hi=>Finset.sum_le_sum_of_subset_of_nonneg h
    (fun j hj hnj=>by split <;> norm_num))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi hni=>Finset.sum_nonneg fun j hj=>by split <;> norm_num))

/-- Exact fiber Cauchy--Schwarz for an arbitrary finite
selected subfamily. No regularity of the chosen G is
required for the collision lower bound. -/
theorem collisionSum_card_bound {I J:Type*}(P:Finset I)(f:I→J):
    (P.card:ℝ)^2 ≤ (P.image f).card*collisionSum P f := by
  let Z := P.image f
  let w := pushWeight P (fun _=>1) f
  have hW:∑z∈Z,w z=P.card := by
    have H := pushWeight_sum P (fun _=>(1:ℝ)) f
    simpa [Z,w] using H
  have hCol:collisionSum P f=∑z∈Z,(w z)^2 := by
    unfold collisionSum
    have H := finite_relation_transport P (fun _=>1) f (fun x y=>x=y)
    simp only [one_mul] at H
    rw [H]
    apply Finset.sum_congr rfl
    intro x hx
    have hEq:∑y∈Z,(if x=y then w x*w y else 0)=w x*w x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y hy hn;simp [Ne.symm hn]
      · exact fun H=>(H hx).elim
    change (∑y∈Z,if x=y then w x*w y else 0)=(w x)^2
    rw [hEq,pow_two]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Z w (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hCS
  rw [hW,←hCol] at hCS
  simpa [Z,mul_comm] using hCS

lemma slopeApply_sub_vec {k m:ℕ}(θ:Param (k*m))(b c:Param m):
    slopeApply θ (b-c)=slopeApply θ b-slopeApply θ c := by
  funext i
  unfold slopeApply
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma same_gridIndex_dist {d:ℕ}{δ:ℝ}(hδ:0 < δ){x y:Param d}(he:gridIndex δ x=gridIndex δ y):
    dist x y ≤ 2*δ := by
  let z := snap δ x
  have hz:snap δ y=z := by unfold z snap;rw [he]
  have h1:dist x z ≤ δ := snap_dist hδ x
  have h2:dist y z ≤ δ := by rw [←hz];exact snap_dist hδ y
  have H := dist_triangle x z y
  rw [dist_comm z] at H
  linarith

lemma real_collision_snap_difference {k m B N:ℕ}(g:Fin (k*m)→ℕ)(a a':Param k)(b b':Param m)
    (H:gridIndex (baseScale B N) (a+slopeApply (directionCenter B N g) b)=
      gridIndex (baseScale B N) (a'+slopeApply (directionCenter B N g) b')):
    dist (a+directionOutput B N (b-b') g) a' ≤ 3*baseScale B N := by
  let θ := directionCenter B N g
  let δ := baseScale B N
  have hD := same_gridIndex_dist (baseScale_pos B N) H
  have hD':dist (a+slopeApply θ (b-b')) a' ≤ 2*δ := by
    change dist (a+slopeApply θ b) (a'+slopeApply θ b') ≤ 2*δ at hD
    rw [dist_eq_norm, slopeApply_sub_vec, show a+(slopeApply θ b-slopeApply θ b')-a'=
      (a+slopeApply θ b)-(a'+slopeApply θ b') by abel,←dist_eq_norm]
    exact hD
  have hSnap:dist (a+directionOutput B N (b-b') g) (a+slopeApply θ (b-b')) ≤ δ := by
    rw [dist_add_left]
    unfold directionOutput θ
    rw [dist_comm]
    exact snap_dist (baseScale_pos B N) _
  have H2 := dist_triangle (a+directionOutput B N (b-b') g) (a+slopeApply θ (b-b')) a'
  linarith only [H2,hSnap,hD']

def directionSumCode {k m:ℕ}(B N:ℕ)(g:Fin (k*m)→ℕ)(p:Param k×Param m):Lattice k := 
  gridIndex (baseScale B N) (p.1+slopeApply (directionCenter B N g) p.2)

def fullDirectionCollisions {k m:ℕ}(B N:ℕ)(A:Finset (Param k))(T:Finset (Param m))(g:Fin (k*m)→ℕ):ℝ := 
  collisionSum (A×ˢT) (directionSumCode B N g)

lemma ABC_sum_reorder {I J K:Type*}(A:Finset I)(T:Finset J)(F:Finset K)
    (h:K→I→J→I→J→ℝ):
    ∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2=
      ∑b∈T,∑b'∈T,∑p∈A×ˢF,∑a'∈A,h p.2 p.1 b a' b' := by
  simp_rw [Finset.sum_product]
  calc
    _=∑g∈F,∑b∈T,∑a∈A,∑a'∈A,∑b'∈T,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
    _=∑b∈T,∑g∈F,∑a∈A,∑a'∈A,∑b'∈T,h g a b a' b' := Finset.sum_comm
    _=∑b∈T,∑g∈F,∑a∈A,∑b'∈T,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro g hg
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _=∑b∈T,∑g∈F,∑b'∈T,∑a∈A,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
    _=∑b∈T,∑b'∈T,∑g∈F,∑a∈A,∑a'∈A,h g a b a' b' := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_comm]
    _=_ := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro b' hb'
      rw [Finset.sum_comm]

/-- Exact finite reordering and pointwise actual rounding
bound, linking every equal-cell original sum collision
with a one-difference first-moment collision. -/
theorem ABC_total_collision_upper {k m B N:ℕ}(A:Finset (Param k))(T:Finset (Param m))(F:Finset (Fin (k*m)→ℕ)):
    ∑g∈F,fullDirectionCollisions B N A T g ≤ 
      ∑b∈T,∑b'∈T,firstMomentCollision B N 3 A F (b-b') := by
  unfold fullDirectionCollisions
  let h := fun (g:Fin (k*m)→ℕ)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if directionSumCode B N g (a,b)=directionSumCode B N g (a',b') then (1:ℝ) else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,collisionSum (A×ˢT) (directionSumCode B N g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    by_cases H:directionSumCode B N g p=directionSumCode B N g p'
    · simp [h,H]
    · simp [h,H]
  rw [←hEq]
  rw [ABC_sum_reorder A T F h]
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro b' hb'
  unfold firstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:directionSumCode B N p.2 (p.1,b)=directionSumCode B N p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast real_collision_snap_difference p.2 p.1 a' b b' H
  · rw [if_neg H]
    split <;> norm_num

lemma bad_restricted_direction_collision {k m B N:ℕ}(g:Fin (k*m)→ℕ)(A:Finset (Param k))(T:Finset (Param m))
    (hA:A.Nonempty)(hT:T.Nonempty)(χ:ℝ)
    (G:Finset (Param k×Param m))(hG:G⊆A×ˢT)
    (hLarge:(baseScale B N)^χ*(A.card:ℝ)*T.card ≤ G.card)
    (hSmall:(G.image (directionSumCode B N g)).card  <  (baseScale B N)^(-χ)*(A.card:ℝ)):
    (baseScale B N)^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ fullDirectionCollisions B N A T g := by
  let δ := baseScale B N
  have hδ:0 < δ := baseScale_pos _ _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hCol:0 ≤ collisionSum G (directionSumCode B N g) := by unfold collisionSum;positivity
  have hCS := collisionSum_card_bound G (directionSumCode B N g)
  have hDE:(fun x y:Lattice k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Lattice k)):=Subsingleton.elim _ _
  rw [hDE] at hCS
  have hC:collisionSum G (directionSumCode B N g) ≤ fullDirectionCollisions B N A T g := collisionSum_mono hG _
  have hF:0 ≤ fullDirectionCollisions B N A T g := hCol.trans hC
  have H: (δ^χ*(A.card:ℝ)*T.card)^2 ≤ δ^(-χ)*(A.card:ℝ)*fullDirectionCollisions B N A T g := by
    calc
      _ ≤ (G.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) hLarge 2
      _ ≤ _ := hCS
      _ ≤ δ^(-χ)*(A.card:ℝ)*collisionSum G (directionSumCode B N g) := mul_le_mul_of_nonneg_right hSmall.le hCol
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  apply (mul_le_mul_left (mul_pos (Real.rpow_pos_of_pos hδ (-χ)) hA')).mp
  refine le_trans ?_ H
  rw [show δ^(-χ)*(A.card:ℝ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2)=
    (δ^(-χ)*δ^(3*χ))*((A.card:ℝ)^2*(T.card:ℝ)^2) by ring,←Real.rpow_add hδ]
  rw [show -χ+3*χ=2*χ by ring,←show (δ^χ)^2=δ^(2*χ) by rw [←Real.rpow_mul_natCast hδ.le];congr 1;push_cast;ring]
  ring_nf <;> exact le_rfl
end
end R339.CSWZ
