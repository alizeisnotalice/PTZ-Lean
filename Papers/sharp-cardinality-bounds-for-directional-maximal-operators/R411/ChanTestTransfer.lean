import R411.ChanGlobalRefine
import R411.GeometryTestFamily
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma geometryGeneralPosition_injective {d:ℕ}(hd:0<d){Q:Type}(y:Q→DVec d)
    (hy:geometryGeneralPosition y):Function.Injective y:=by
  intro a b e
  by_contra ne
  let f:Fin 2↪Q:=⟨![a,b],by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_one]⟩
  have H:AffineIndependent ℝ (y∘f):=hy 2 (by omega) f
  have D:(y∘f) 0=(y∘f) 1:=e
  have E:=H.injective D
  contradiction

/-- Conversion from every finite general-position test-plane bound to
the actual arbitrary affine hyperplane crossing bound on a full level,
including the case of very small label sets. Every occupied cell has a
distinct representative selected by its surjective assignment. -/
theorem chanMaxCross_actual {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    (P:ChanPartitionCells d F Q y)(hy:geometryGeneralPosition y)(ξ:DVec (d+1)):
    chanCrossCount P.cell ξ≤(d+2)*(chanMaxCross P (geometryTestFamily y hy)+d):=by
  by_cases hc:d+1≤Fintype.card Q
  · have eC:Fintype.card (Fin (d+1))≤Fintype.card Q:=by simpa using hc
    obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le eC
    choose p hp using P.hSurj
    let g:P.I↪Q:=⟨p,fun i j he=>(hp i).symm.trans ((congrArg P.path he).trans (hp j))⟩
    have mem(i:P.I): y (g i)∈closure (interior (P.cell i)):=by
      have H:=P.hMem (g i)
      have Hp:P.path (g i)=i:=hp i
      rw [Hp] at H
      change y (g i)∈closure (interior (geometryPolytope (P.a i) (P.c i)))
      rw [(geometryPolytope_convex _ _).closure_interior_eq_closure_of_nonempty_interior (P.hInt i),
        (geometryPolytope_closed _ _).closure_eq]
      exact H
    exact geometryTestFamily_bound y hy e P.cell g mem (chanMaxCross P (geometryTestFamily y hy))
      (fun h=>Finset.le_sup (f:=fun h=>chanCrossCount P.cell (geometryTestFamily y hy h)) (Finset.mem_univ h)) ξ
  · have cP:Fintype.card P.I≤Fintype.card Q:=Fintype.card_le_of_surjective P.path P.hSurj
    have c:= (Finset.card_le_univ (Finset.univ.filter (fun i:P.I=>ξ∈actualCrossMask (P.cell i)))).trans cP
    change chanCrossCount P.cell ξ≤Fintype.card Q at c
    have dQ:Fintype.card Q≤d:=by omega
    have E:d≤(d+2)*(chanMaxCross P (geometryTestFamily y hy)+d):=by
      calc
        d≤(1:ℕ)*(chanMaxCross P (geometryTestFamily y hy)+d):=by omega
        _≤_ :=Nat.mul_le_mul_right _ (by omega)
    exact c.trans (dQ.trans E)

def chanTestTail {d:ℕ}(ξ:DVec (d+1)):DVec d:=
  (WithLp.equiv 2 _).symm (fun i=>ξ i.succ)

@[simp] lemma chanTestFreq_tail {d:ℕ}(ξ:DVec (d+1)):
    actualChartFrequency (ξ 0) (chanTestTail ξ)=ξ :=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl

/-- Every test direction is supplied as an actual affine hyperplane in
the coordinates required by the weighted cutting receiver. -/
theorem chanMaxCross_actual_frequency {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    (P:ChanPartitionCells d F Q y)(hy:geometryGeneralPosition y)(ξ:DVec (d+1)):
    chanCrossCount P.cell ξ≤(d+2)*(chanMaxCross P (fun h=>actualChartFrequency (geometryTestFamily y hy h 0)
      (chanTestTail (geometryTestFamily y hy h)))+d):=by
  simpa only [chanTestFreq_tail] using chanMaxCross_actual P hy ξ
#print axioms chanMaxCross_actual
#print axioms geometryGeneralPosition_injective
end
end R411
