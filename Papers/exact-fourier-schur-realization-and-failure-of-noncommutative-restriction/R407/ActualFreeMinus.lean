import R407.ActualFreeEmbedding
import R407.ActualOverlapUpper
namespace R407
open Matrix Set
noncomputable section

def modFourRep : FreeRankTwo →* SpecialLinearGroup (Fin 2) (ZMod 4) :=
  (SpecialLinearGroup.map (Int.castRingHom (ZMod 4))).comp rankTwoEmbedding

def even4 (x:ZMod 4) : Prop := x=0∨x=2

lemma even4_mul_zero (x y:ZMod 4) (hx:even4 x) (hy:even4 y) : x*y=0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | (unfold even4; decide) | decide

lemma even4_add (x y:ZMod 4) (hx:even4 x) (hy:even4 y) : even4 (x+y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | (unfold even4; decide) | decide

lemma even4_neg (x:ZMod 4) (hx:even4 x) : even4 (-x) := by
  rcases hx with rfl | rfl <;> unfold even4 <;> decide

def diagOdd (M:Matrix (Fin 2) (Fin 2) (ZMod 4)) : Prop :=
  M 0 0=1 ∧ M 1 1=1 ∧ even4 (M 0 1) ∧ even4 (M 1 0)

lemma diagOdd_mul (M N:Matrix (Fin 2) (Fin 2) (ZMod 4)) (hM:diagOdd M) (hN:diagOdd N) :
    diagOdd (M*N) := by
  rcases hM with ⟨h1,h2,h3,h4⟩
  rcases hN with ⟨k1,k2,k3,k4⟩
  unfold diagOdd
  simp only [Matrix.mul_apply,Fin.sum_univ_two,h1,h2,k1,k2,one_mul,mul_one,
    even4_mul_zero _ _ h3 k4,even4_mul_zero _ _ h4 k3,add_zero,zero_add]
  exact ⟨trivial,trivial,even4_add _ _ k3 h3,even4_add _ _ h4 k4⟩

lemma modFourRep_diagOdd (g:FreeRankTwo) : diagOdd (modFourRep g).val := by
  refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
  · rw [map_one]
    unfold diagOdd even4
    decide
  · intro i
    fin_cases i
    · change diagOdd (modFourRep (FreeGroup.of 0)).val
      simp [modFourRep,rankTwoEmbedding,rankTwoGen,diagOdd,slA,matA,even4]
    · change diagOdd (modFourRep (FreeGroup.of 1)).val
      simp [modFourRep,rankTwoEmbedding,rankTwoGen,diagOdd,slB,matB,even4]
  · intro i hi
    rw [map_inv,SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    rcases hi with ⟨h1,h2,h3,h4⟩
    unfold diagOdd
    simp [h1,h2,even4_neg _ h3,even4_neg _ h4]
  · intro x y hx hy
    rw [map_mul,SpecialLinearGroup.coe_mul]
    exact diagOdd_mul _ _ hx hy

theorem rankTwo_not_minus_identity (g:FreeRankTwo) :
    (realRankTwoEmbedding g).val ≠ -(1:Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 := congrArg (fun A:Matrix (Fin 2) (Fin 2) ℝ=>A 0 0) h
  change ((rankTwoEmbedding g).val 0 0:ℝ)=(-1:ℝ) at h00
  have hint : (rankTwoEmbedding g).val 0 0=(-1:ℤ) := by exact_mod_cast h00
  have hmod := (modFourRep_diagOdd g).1
  change ((rankTwoEmbedding g).val 0 0:ZMod 4)=1 at hmod
  rw [hint] at hmod
  exact (by decide : (-1:ZMod 4)≠1) hmod

lemma explicit_rep_range_discrete :
    DiscreteTopology (Set.range (matRep realRankTwoEmbedding)) := by
  apply singletons_open_iff_discrete.mp
  intro x
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨1,by norm_num,?_⟩
  intro y hy
  have hx : x.val∈Set.range rankTwoRealCoordinates := by
    obtain ⟨g,hg⟩:=x.property
    exact ⟨g,by simpa [matRep,rankTwoRealCoordinates_eq] using hg⟩
  have hy' : y.val∈Set.range rankTwoRealCoordinates := by
    obtain ⟨g,hg⟩:=y.property
    exact ⟨g,by simpa [matRep,rankTwoRealCoordinates_eq] using hg⟩
  obtain ⟨g,hg⟩ := hx
  apply Subtype.ext
  exact rankTwoRealCoordinates_isolated g _ hy' (by rw [hg]; exact hy) |>.trans hg

end
end R407
