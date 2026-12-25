import R17.GridPartition
import R17.HatLipschitz

namespace R17
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

def gridCenter (s:ℝ) (p:Fin d→ℤ):X d:=fun i=>s*(p i:ℝ)

def interpolationCoeff (s:ℝ) (p q:Fin d→ℤ):ℝ :=
    tensorHat s p (gridCenter (s/2) q)

lemma interpolationCoeff_nonneg (s:ℝ) (p q:Fin d→ℤ):
    0≤ interpolationCoeff s p q:=tensorHat_nonneg _ _ _

lemma childShift_injective : Function.Injective childShift := by
  intro j k
  fin_cases j <;> fin_cases k <;> norm_num [childShift]

lemma fineChild_injective (p:Fin d→ℤ):Function.Injective (fineChild p) := by
  intro a b h
  funext i
  apply childShift_injective
  have H:=congrFun h i
  exact add_left_cancel H

lemma interpolationCoeff_fineChild {s:ℝ} (hs:s≠0) (p:Fin d→ℤ)
    (j:Fin d→Fin 3):
    interpolationCoeff s p (fineChild p j)=fineWeight j := by
  unfold interpolationCoeff tensorHat fineWeight
  apply prod_congr rfl
  intro i hi
  have he: gridCenter (s/2) (fineChild p j) i/s-(p i:ℝ)=(childShift (j i):ℝ)/2:=by
    simp only [gridCenter,fineChild,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    field_simp [hs]
    ring
  rw [he]
  generalize h:j i=b
  fin_cases b <;> norm_num [hat,childShift,childWeight,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),max_eq_right (by norm_num : (0:ℝ)≤1/2)]

lemma nonzero_interpolation_child {s:ℝ} (hs:0<s) {p q:Fin d→ℤ}
    (h:interpolationCoeff s p q≠0):
    ∃j:Fin d→Fin 3,fineChild p j=q := by
  have hbound:=tensorHat_support_coordinate hs h
  have hr (i:Fin d): |(q i:ℝ)-2*(p i:ℝ)|<2:=by
    have H:=hbound i
    have he:gridCenter (s/2) q i-s*(p i:ℝ)=(s/2)*((q i:ℝ)-2*(p i:ℝ)):=by
      unfold gridCenter
      ring
    rw [he,abs_mul,abs_of_pos (by positivity : 0<s/2)] at H
    exact ((mul_lt_mul_left (by positivity:0<s/2)).mp (by linarith only [H,hs]:s/2*|(q i:ℝ)-2*(p i:ℝ)|<s/2*2))
  have hInt (i:Fin d): -1≤q i-2*p i ∧ q i-2*p i≤1:=by
    have HH:=abs_lt.mp (hr i)
    have hA : (-2:ℤ)<q i-2*p i:=by exact_mod_cast HH.1
    have hB : q i-2*p i<(2:ℤ):=by exact_mod_cast HH.2
    omega
  let j:Fin d→Fin 3:=fun i=>if q i-2*p i= -1 then 0 else if q i-2*p i=0 then 1 else 2
  refine ⟨j,?_⟩
  funext i
  unfold fineChild j
  have H:=hInt i
  split_ifs with h1 h2
  · norm_num [childShift];omega
  · norm_num [childShift];omega
  · norm_num [childShift];omega

lemma interpolationCoeff_of_not_child {s:ℝ} (hs:0<s) {p q:Fin d→ℤ}
    (h:∀j:Fin d→Fin 3,fineChild p j≠q):
    interpolationCoeff s p q=0:=by
  by_contra hh
  obtain ⟨j,hj⟩:=nonzero_interpolation_child hs hh
  exact h j hj

/-- Finite-grid actual refinement at every point where omitted fine
hats vanish. This allows one generously padded fixed lattice index
box at all scales without artificial boundary mass. -/
theorem actual_finite_refinement {s:ℝ} (hs:0<s) (p:Fin d→ℤ)
    (F:Finset (Fin d→ℤ)) (x:X d)
    (hF:∀q, q∉F→ tensorHat (s/2) q x=0):
    tensorHat s p x=∑q∈F,interpolationCoeff s p q*tensorHat (s/2) q x := by
  rw [tensorHat_refine hs.ne']
  let D:Finset (Fin d→ℤ):=Finset.univ.image (fineChild p)
  have H1 : (∑j:Fin d→Fin 3,fineWeight j*tensorHat (s/2) (fineChild p j) x)=
      ∑q∈D,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    unfold D
    rw [sum_image (fun a _ b _ h=>fineChild_injective p h)]
    exact sum_congr rfl (fun j _=>by rw [interpolationCoeff_fineChild hs.ne'])
  rw [H1]
  have H2 : (∑q∈D,interpolationCoeff s p q*tensorHat (s/2) q x)=
      ∑q∈D∪F,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    apply sum_subset (subset_union_left)
    intro q _ hq
    rw [interpolationCoeff_of_not_child hs (fun j hj=>hq (mem_image.mpr ⟨j,mem_univ _,hj⟩)),zero_mul]
  have H3 : (∑q∈F,interpolationCoeff s p q*tensorHat (s/2) q x)=
      ∑q∈D∪F,interpolationCoeff s p q*tensorHat (s/2) q x:=by
    apply sum_subset (subset_union_right)
    intro q _ hq
    rw [hF q hq,mul_zero]
  exact H2.trans H3.symm

end
end R17
