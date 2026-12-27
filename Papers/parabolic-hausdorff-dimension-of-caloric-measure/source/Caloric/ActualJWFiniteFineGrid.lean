import Caloric.ActualJWPeriodicGrid
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Floor.Ring

/-! True finite grid coverage in the actual normalized minimum-cell
coordinates used by the stopping construction. All points get a
canonical floor cell. Separate finite palette has B² classes,
independent of the mesh depth. Source-only. -/
noncomputable section
open scoped Classical BigOperators
namespace Caloric.Actual
open Set Metric
namespace JWGridSquare

def fine (N:ℕ)(a:Fin 2→ℤ):JWGridSquare N:=⟨Fin.last N,a⟩
def anchor (N:ℕ):JWGridSquare N:=fine N (fun _=>0)
theorem fine_level (N:ℕ)(a:Fin 2→ℤ):(fine N a).level.val=N:=rfl
theorem fine_side (N:ℕ)(a:Fin 2→ℤ):(fine N a).unitSide=1:=by
  simp [unitSide,fine]
theorem side_of_level_max {N:ℕ}(Q:JWGridSquare N)(h:Q.level.val=N):
    Q.unitSide=1:=by simp [unitSide,h]
theorem anchor_center (N:ℕ)(i:Fin 2):(anchor N).center i=1/2:=by
  unfold anchor center
  rw [fine_side]
  simp [fine]

/-- Exact half-open fine grid cover, using the real floor in each
coordinate. -/
theorem fine_floor_cell (N:ℕ)(x:Fin 2→ℝ):
    x∈(fine N (fun i=>Int.floor (x i))).cell:=by
  intro i
  change (((Int.floor (x i)-((0:ℕ):ℤ))*(fine N (fun j=>Int.floor (x j))).unitSide:ℤ):ℝ)≤x i∧
    x i<(((Int.floor (x i)+(0:ℤ)+1)*(fine N (fun j=>Int.floor (x j))).unitSide:ℤ):ℝ)
  simp only [fine_side,Int.ofNat_zero,sub_zero,add_zero,mul_one,Int.cast_add,Int.cast_one]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

/-- A finite integer rectangle contains the exact floor cells of
a bounded actual carrier. -/
theorem finite_fine_cover {E:Set (Fin 2→ℝ)}(hE:Bornology.IsBounded E)(N:ℕ):
    ∃S:Finset (JWGridSquare N), (∀Q∈S,Q.level.val=N)∧E⊆⋃Q∈S,Q.cell:=by
  classical
  obtain ⟨R,hR,hB⟩:=hE.exists_pos_norm_lt
  obtain ⟨L,hL⟩:=exists_nat_gt (R+2)
  let J:Finset ℤ:=Finset.Icc (-(L:ℤ)) (L:ℤ)
  let S:Finset (JWGridSquare N):=Finset.univ.image
    (fun a:Fin 2→↥J=>fine N (fun i=>(a i).val))
  refine ⟨S,?_,?_⟩
  · intro Q hQ
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hQ
    exact fine_level _ _
  · intro x hx
    have hb(i:Fin 2):|x i|<R:=by
      have H:‖x i‖≤‖x‖:=norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at H
      exact H.trans_lt (hB _ hx)
    have hFloor(i:Fin 2):Int.floor (x i)∈J:=by
      rw [Finset.mem_Icc]
      have hAbs:=abs_lt.mp (hb i)
      have h1:=Int.floor_le (x i)
      have h2:=Int.lt_floor_add_one (x i)
      constructor
      · have hl:-(L:ℝ)≤(Int.floor (x i):ℝ):=by linarith only [hAbs.1,h2,hL]
        exact_mod_cast hl
      · have hl:(Int.floor (x i):ℝ)≤(L:ℝ):=by linarith only [hAbs.2,h1,hL]
        exact_mod_cast hl
    let a:Fin 2→↥J:=fun i=>⟨Int.floor (x i),hFloor i⟩
    refine mem_iUnion.mpr ⟨fine N (fun i=>Int.floor (x i)),mem_iUnion.mpr ⟨?_,fine_floor_cell N x⟩⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

/-- Finite B² periodic color, exact equality implies equality of the
original integer remainder vector. -/
def colorFin {N B:ℕ}(hB:0<B)(Q:JWGridSquare N):Fin 2→Fin B:=
  fun i=>⟨(Q.index i % (B:ℤ)).toNat,by
    have H:0<(B:ℤ):=by exact_mod_cast hB
    have hp:=Int.emod_nonneg (Q.index i) H.ne'
    have hLt:=Int.emod_lt_of_pos (Q.index i) H
    exact_mod_cast (show ((Q.index i % (B:ℤ)).toNat:ℤ)<(B:ℤ) by
      rwa [Int.toNat_of_nonneg hp])⟩

theorem colorFin_equal {N B:ℕ}(hB:0<B){P Q:JWGridSquare N}
    (h:P.colorFin hB=Q.colorFin hB):P.color B=Q.color B:=by
  ext i
  have hP:0≤P.index i % (B:ℤ):=Int.emod_nonneg _ (by positivity)
  have hQ:0≤Q.index i % (B:ℤ):=Int.emod_nonneg _ (by positivity)
  have hh:=congrArg Fin.val (congrFun h i)
  change (P.index i % (B:ℤ)).toNat=(Q.index i % (B:ℤ)).toNat at hh
  have H:=congrArg (fun n:ℕ=>(n:ℤ)) hh
  simpa [color,Int.toNat_of_nonneg hP,Int.toNat_of_nonneg hQ] using H

end JWGridSquare
end Caloric.Actual
