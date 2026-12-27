import Caloric.ActualJWStoppedNearby
/-! The exact nine neighboring coarse squares cover every real
Euclidean ball centered in the reference square and of radius no
greater than a coarse side. Physical scaling restores the grid
mesh. Source-only before independent kernel checking. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace Caloric.Actual
open Set MeasureTheory
namespace JWGridSquare
variable {N:ℕ}

/-- Nine same-level neighboring squares (including the square). -/
def neighbor (Q:JWGridSquare N)(e:Fin 2→Fin 3):JWGridSquare N where
  level:=Q.level
  index:=fun i=>Q.index i+(e i:ℕ)-1

def actualOpenBall (x:Fin 2→ℝ)(r:ℝ):Set (Fin 2→ℝ):=
  {y|‖WithLp.toLp 2 (y-x)‖<r}

theorem openBall_coord_diff {x y:Fin 2→ℝ}{r:ℝ}
    (hy:y∈actualOpenBall x r)(i:Fin 2):|y i-x i|<r:=by
  have hh:|y i-x i|≤‖WithLp.toLp 2 (y-x)‖:=by
    simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (p:=2) (WithLp.toLp 2 (y-x)) i)
  exact hh.trans_lt hy

theorem neighbor_same_side (Q:JWGridSquare N)(e:Fin 2→Fin 3):
    (Q.neighbor e).unitSide=Q.unitSide:=rfl

theorem neighbor_coord_close {Q:JWGridSquare N}{x y:Fin 2→ℝ}
    (hx:x∈Q.cell)(e:Fin 2→Fin 3)(hy:y∈(Q.neighbor e).cell):
    ∀i:Fin 2,|y i-x i|<2*(Q.unitSide:ℝ):=by
  intro i
  have hxi:=(mem_expanded_iff Q 0 x).mp hx i
  have hyi:=(mem_expanded_iff (Q.neighbor e) 0 y).mp hy i
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  have he:((e i:ℕ):ℝ)≤2:=by
    exact_mod_cast (by omega : (e i:ℕ)≤2)
  have he0:0≤((e i:ℕ):ℝ):=by positivity
  unfold lower upper at hxi hyi
  rw [neighbor_same_side] at hyi
  simp only [neighbor] at hyi
  push_cast at hxi hyi
  apply abs_lt.mpr
  constructor <;> nlinarith [hxi.1,hxi.2,hyi.1,hyi.2,
    mul_nonneg he0 hs.le,mul_nonneg (sub_nonneg.mpr he) hs.le]

theorem actual_ball_covered_neighbors
    {Q:JWGridSquare N}{x:Fin 2→ℝ}{r:ℝ}
    (hx:x∈Q.cell)(hr:r≤(Q.unitSide:ℝ)):
    actualOpenBall x r⊆⋃e:Fin 2→Fin 3,(Q.neighbor e).cell:=by
  intro y hy
  have hs:0<(Q.unitSide:ℝ):=by exact_mod_cast Q.unitSide_pos
  let j:Fin 2→ℤ:=fun i=>⌊y i/(Q.unitSide:ℝ)⌋
  have hBounds(i:Fin 2):
      Q.index i-1≤j i∧j i≤Q.index i+1:=by
    have hxi:=(mem_expanded_iff Q 0 x).mp hx i
    have hdist:=abs_lt.mp (openBall_coord_diff hy i)
    have hlo:((Q.index i:ℝ)-1)<y i/(Q.unitSide:ℝ):=by
      apply (lt_div_iff₀ hs).mpr
      unfold lower at hxi
      push_cast at hxi
      nlinarith [hxi.1,hdist.1]
    have hhi:y i/(Q.unitSide:ℝ)<(Q.index i:ℝ)+2:=by
      apply (div_lt_iff₀ hs).mpr
      unfold upper at hxi
      push_cast at hxi
      nlinarith [hxi.2,hdist.2]
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hlo.le
    · apply Int.floor_le_iff.mpr
      push_cast
      convert hhi using 1 <;> ring
  let e:Fin 2→Fin 3:=fun i=>⟨(j i-Q.index i+1).toNat,by
    have hi:=hBounds i
    omega⟩
  have hidx(i:Fin 2):(Q.neighbor e).index i=j i:=by
    change Q.index i+((j i-Q.index i+1).toNat:ℤ)-1=j i
    have hh:=hBounds i
    omega
  refine Set.mem_iUnion.mpr ⟨e,?_⟩
  apply (mem_expanded_iff (Q.neighbor e) 0 y).mpr
  intro i
  unfold lower upper
  rw [hidx,neighbor_same_side]
  simp only [Nat.cast_zero,sub_zero,zero_add]
  constructor
  · apply (le_div_iff₀ hs).mp
    change (j i:ℝ)≤y i/(Q.unitSide:ℝ)
    exact Int.floor_le _
  · apply (div_lt_iff₀ hs).mp
    simp only [add_zero]
    change y i/(Q.unitSide:ℝ)<(j i:ℝ)+1
    exact Int.lt_floor_add_one _

end JWGridSquare
open JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O:Finset (JWGridSquare N)}

/-- True measure of the Euclidean ball bounded by nine times the
linear mass bound at a strictly coarser dyadic scale. -/
theorem stopped_ball_at_coarse_level
    (C:JWStoppingState N k O (allAncestors O))
    (μ:Measure (Fin 2→ℝ))[IsFiniteMeasure μ](hSupp:μ C.actualObstacleᶜ=0)
    {M:ℝ}(hM:0<M)(hk:2≤k)(hStop:∀Q,¬C.heavy μ M Q)
    {P Q:JWGridSquare N}(hP:P∈C.active){x:Fin 2→ℝ}
    (hx:x∈P.cell)(hX:P.cell⊆Q.cell)
    (hL:Q.level<P.level){r:ℝ}(hr:r≤(Q.unitSide:ℝ)):
    μ (actualOpenBall x r)≤ENNReal.ofReal (9*M*Q.side):=by
  have hEach (e:Fin 2→Fin 3):μ (Q.neighbor e).cell≤
      ENNReal.ofReal (M*Q.side):=by
    have hNear:=C.near_cell_stopped_bound μ hSupp hM hk hStop hP hx
      (Q:=Q.neighbor e) hL
      (fun y hy=>by
        simpa only [neighbor_same_side] using neighbor_coord_close (hX hx) e hy)
    have hs:(Q.neighbor e).side=Q.side:=rfl
    rw [hs] at hNear
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hNear
  calc
    _≤μ (⋃e:Fin 2→Fin 3,(Q.neighbor e).cell):=
      measure_mono (actual_ball_covered_neighbors (hX hx) hr)
    _≤∑'e:Fin 2→Fin 3,μ (Q.neighbor e).cell:=measure_iUnion_le _
    _≤∑'e:Fin 2→Fin 3,ENNReal.ofReal (M*Q.side):=ENNReal.tsum_le_tsum hEach
    _=ENNReal.ofReal (9*M*Q.side):=by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun]
      norm_num
      rw [show (9:ℝ≥0∞)=ENNReal.ofReal 9 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(9:ℝ))]
      congr 1
      ring

end JWStoppingState
#print axioms JWGridSquare.neighbor_coord_close
#print axioms JWGridSquare.actual_ball_covered_neighbors
#print axioms JWStoppingState.stopped_ball_at_coarse_level
end Caloric.Actual
