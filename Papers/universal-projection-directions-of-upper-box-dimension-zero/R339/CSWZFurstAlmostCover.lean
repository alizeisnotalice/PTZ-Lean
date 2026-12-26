import R339.CSWZStickyProjectionConsequence
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Generic finite dyadic pigeonhole, with arbitrary nonnegative
weights. The logarithmic cost is an explicit integer, not an
asymptotic shorthand. -/
theorem dyadic_weighted_bin {I:Type*}(F:Finset I)(f:I→ℕ)(w:I→ℝ)
    (L:ℕ)(hF:∀i∈F,0 < f i∧f i ≤ 2^L):
    ∃q≤L, ∑i∈F,w i ≤ ((L:ℝ)+1)*∑i∈F.filter (fun i=>Nat.log 2 (f i)=q),w i:=by
  let Z:=Finset.range (L+1)
  let A:=fun q=>∑i∈F.filter (fun i=>Nat.log 2 (f i)=q),w i
  obtain ⟨q,hq,hM⟩:=Finset.exists_max_image Z A ⟨0,by simp [Z]⟩
  have hMaps:∀i∈F,Nat.log 2 (f i)∈Z:=by
    intro i hi
    apply Finset.mem_range.mpr
    have H:=Nat.log_monotone (b:=2) (hF i hi).2
    rw [Nat.log_pow (by norm_num)] at H
    omega
  refine ⟨q,by have H:=Finset.mem_range.mp hq;omega,?_⟩
  calc
    _=∑r∈Z,A r:=(Finset.sum_fiberwise_of_maps_to hMaps w).symm
    _ ≤ ∑r∈Z,A q:=Finset.sum_le_sum hM
    _=_:=by simp [Z,A]

/-- Every finite family of finite shadings has a genuine almost
cover under an arbitrary coarse label map, retaining a fixed
dyadic multiplicity profile. -/
theorem actual_almost_cover {I J H:Type*}(P:Finset I)(S:I→Finset J)(f:J→H)
    (N:ℕ)(hCount:∑p∈P,(S p).card ≤ 2^N):
    let F:=(P.biUnion S).image f
    let w:=fun h=>∑p∈P,((S p).filter fun j=>f j=h).card
    ∃T⊆F,∃q≤N,
      (∀h∈T,2^q ≤ w h∧w h < 2^(q+1))∧
      (∑p∈P,(S p).card:ℝ) ≤ (2*((N:ℝ)+1))*((2^q:ℕ):ℝ)*T.card:=by
  let F:=(P.biUnion S).image f
  let w:=fun h=>∑p∈P,((S p).filter fun j=>f j=h).card
  have hTotal:∑h∈F,w h=∑p∈P,(S p).card:=by
    unfold w
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    exact (Finset.card_eq_sum_card_fiberwise (fun j hj=>Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hj⟩))).symm
  have hW:∀h∈F,0 < w h∧w h ≤ 2^N:=by
    intro h hh
    obtain ⟨j,hj,hij⟩:=Finset.mem_image.mp hh
    obtain ⟨p,hp,hjp⟩:=Finset.mem_biUnion.mp hj
    have H:0<((S p).filter fun j=>f j=h).card:=Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hjp,hij⟩⟩
    exact ⟨H.trans_le (Finset.single_le_sum (f:=fun p=>((S p).filter fun j=>f j=h).card) (fun _ _=>Nat.zero_le _) hp),
      (Finset.single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) hh).trans (hTotal.trans_le hCount)⟩
  obtain ⟨q,hq,hBin⟩:=dyadic_weighted_bin F w (fun h=>(w h:ℝ)) N hW
  let T:=F.filter (fun h=>Nat.log 2 (w h)=q)
  have hT:T⊆F:=Finset.filter_subset _ _
  have hProf:∀h∈T,2^q ≤ w h∧w h < 2^(q+1):=by
    intro h hh
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num,(hW h (hT hh)).1.ne'⟩)).mp (Finset.mem_filter.mp hh).2
  refine ⟨T,hT,q,hq,hProf,?_⟩
  have hBin':(∑p∈P,(S p).card:ℝ) ≤ ((N:ℝ)+1)*∑h∈T,(w h:ℝ):=by
    rw [←Nat.cast_sum,←hTotal,Nat.cast_sum]
    exact hBin
  refine hBin'.trans ?_
  have H:∑h∈T,(w h:ℝ) ≤ ∑_h∈T,((2^(q+1):ℕ):ℝ):=
    Finset.sum_le_sum fun h hh=>by exact_mod_cast (hProf h hh).2.le
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by simp [pow_succ];ring)

def directionGridSpread {k m:ℕ}(j:ℕ)(S:Finset (Lattice (k*m)))(γ C:ℝ):Prop:=
  ∀T⊆S,∀l:ℕ,(∀θ∈indexedCellUnion (gridCell (dyScale j)) T,l≤(literalSingularScales (indexedCellUnion (gridCell (dyScale j)) T) θ j γ).card)→
    (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*S.card

def directionParent {d:ℕ}(j n:ℕ)(g:Lattice d):Lattice d:=gridIndex (dyScale n) (gridCenter (dyScale j) g)

lemma direction_cell_nested {d j n:ℕ}(hn:n≤j)(g:Lattice d):
    gridCell (dyScale j) g⊆gridCell (dyScale n) (directionParent j n g):=by
  intro x hx
  apply (gridCell_iff (dyScale_pos n) x _).mpr
  have H:=snap_nested hn x
  have hxj: gridIndex (dyScale j) x=g:=(gridCell_iff (dyScale_pos j) x g).mp hx
  unfold snap at H
  rw [hxj] at H
  exact (gridCenter_injective (dyScale_pos n) H).symm

lemma literalSingular_subset_set {k m:ℕ}{A B:Set (Param (k*m))}{θ:Param (k*m)}{r γ:ℝ}
    (h:A⊆B)(H:LiteralSingular B θ r γ):LiteralSingular A θ r γ:=by
  obtain ⟨a,b,u,ha,hb,hPlane⟩:=H
  exact ⟨a,b,u,ha,hb,fun x hx hx'=>hPlane x (h hx) hx'⟩

lemma literalSingularScales_subset_set {k m:ℕ}{A B:Set (Param (k*m))}(h:A⊆B)(θ:Param (k*m))(j n:ℕ)(hn:n≤j)(γ:ℝ):
    literalSingularScales B θ n γ⊆literalSingularScales A θ j γ:=by
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),literalSingular_subset_set h hS⟩

/-- CSWZ I §5.3 almost-cover inheritance, for the actual finite
dyadic direction cells and the complete literal rank-one tests. -/
theorem direction_almost_cover_spread {I:Type*}{k m j n:ℕ}(hn:n≤j)(P:Finset I)(S:I→Finset (Lattice (k*m)))
    (T:Finset (Lattice (k*m)))(H:ℕ)(hH:0 < H)(γ C a:ℝ)(ha:0 < a)(hC:0 ≤ C)
    (hS:∀p∈P,directionGridSpread j (S p) γ C)
    (hW:∀g∈T,H≤∑p∈P,((S p).filter fun u=>directionParent j n u=g).card)
    (hMass:a*(∑p∈P,(S p).card:ℝ) ≤ (H:ℝ)*T.card):
    directionGridSpread n T γ (C/a):=by
  intro U hU l hSing
  let R:=fun p=>(S p).filter fun u=>directionParent j n u∈U
  have hUnion:∀p∈P,indexedCellUnion (gridCell (dyScale j)) (R p)⊆indexedCellUnion (gridCell (dyScale n)) U:=by
    intro p hp θ hθ
    obtain ⟨g,hθg⟩:=Set.mem_iUnion.mp hθ
    obtain ⟨hg',hθg'⟩:=Set.mem_iUnion.mp hθg
    exact Set.mem_iUnion.mpr ⟨directionParent j n g,Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp hg').2,direction_cell_nested hn g hθg'⟩⟩
  have hB:∀p∈P,(R p).card≤C*(2:ℝ)^(-γ*(l:ℝ))*(S p).card:=by
    intro p hp
    exact hS p hp (R p) (Finset.filter_subset _ _) l (fun θ hθ=> (hSing θ (hUnion p hp hθ)).trans
      (Finset.card_le_card (literalSingularScales_subset_set (hUnion p hp) θ j n hn γ)))
  have hEq:∑p∈P,(R p).card=∑g∈U,∑p∈P,((S p).filter fun u=>directionParent j n u=g).card:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>(Finset.mem_filter.mp hg).2 : ∀g∈R p,directionParent j n g∈U)]
    apply Finset.sum_congr rfl
    intro g hg
    congr 1
    ext v
    simp [R,hg]
    aesop
  have hLow:(H:ℝ)*U.card ≤ ∑p∈P,((R p).card:ℝ):=by
    rw [←Nat.cast_sum,hEq,Nat.cast_sum]
    calc
      _=∑_g∈U,(H:ℝ):=by simp;ring
      _ ≤ _:=Finset.sum_le_sum (fun g hg=>by exact_mod_cast hW g (hU hg))
  have hUpper:∑p∈P,((R p).card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*∑p∈P,((S p).card:ℝ):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hB
  apply (mul_le_mul_left (show 0<(H:ℝ) by exact_mod_cast hH)).mp
  refine hLow.trans (hUpper.trans ?_)
  have hMass':(∑p∈P,(S p).card:ℝ) ≤ (H:ℝ)*T.card/a:=(le_div_iff₀ ha).mpr (by rw [mul_comm];exact hMass)
  exact (mul_le_mul_of_nonneg_left hMass' (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))).trans_eq (by ring)

end
end R339.CSWZ
