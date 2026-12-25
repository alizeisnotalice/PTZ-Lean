import Gilbert.FlowMin
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)
def independentOn (w : Fin G.n → ℝ) : Prop := ∀ z : Fin G.n→ℝ,
  (∀ j,w j=0 → z j=0) → G.divergence z=0 → ∀ j,z j=0

lemma divergence_mul (c : ℝ) (w : Fin G.n → ℝ) :
    G.divergence (fun i => c*w i)=c • G.divergence w := by simp only [divergence,mul_smul,Finset.smul_sum]

private lemma strict_midpoint {p x y : ℝ} (hp : 0<p) (hp' : p<1) (xpos : 0≤x) (ypos : 0≤y)
    (ne : x≠y) : x^p+y^p<2*((x+y)/2)^p := by
  have h := (Real.strictConcaveOn_rpow hp hp').2 xpos ypos ne
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have eq : (1/2:ℝ)*x+1/2*y=(x+y)/2 := by ring
  rw [eq] at h; linarith
private lemma weak_midpoint {p x y : ℝ} (hp : 0<p) (hp' : p<1) (xpos : 0≤x) (ypos : 0≤y) :
    x^p+y^p≤2*((x+y)/2)^p := by
  by_cases h : x=y
  · subst y; rw [show (x+x)/2=x by ring]; ring_nf; rfl
  · exact (strict_midpoint hp hp' xpos ypos h).le

/-- The support of a fixed-topology minimizer is a forest in the algebraic
sense: no nonzero signed circulation on its positive edges. The strict
midpoint inequality is for the true m^p-weighted geometric costs. -/
theorem minimizer_independent {p : ℝ} (hp : 0<p) (hp' : p<1) (w : Fin G.n→ℝ)
    (wn : ∀ i,0≤w i) (wb : G.divergence w=G.boundary)
    (minimal : ∀ u : Fin G.n → ℝ, (∀ j,0≤u j) → G.divergence u=G.boundary → G.weightedCost p w ≤ G.weightedCost p u) :
    G.independentOn w := by
  classical
  intro z supp zd i
  by_contra hne
  let A := 1+∑ j, |z j|/(w j)
  have Zsum := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => div_nonneg (abs_nonneg (z j)) (wn j))
  have AP : 0<A := by dsimp only [A]; linarith
  let v (j : Fin G.n) := A⁻¹*z j
  have small (j : Fin G.n) : |v j| ≤ w j := by
    by_cases zero : w j=0
    · simp [v,supp j zero,zero]
    · have P : 0<w j := lt_of_le_of_ne (wn j) (Ne.symm zero)
      have h := Finset.single_le_sum (s:=Finset.univ) (fun k _ => div_nonneg (abs_nonneg (z k)) (wn k)) (Finset.mem_univ j)
      have h' : |z j|/w j ≤ A := by dsimp only [A]; linarith
      rw [show v j=z j/A by dsimp only [v]; ring,abs_div,abs_of_pos AP]
      apply (div_le_iff₀ AP).mpr
      linarith [(div_le_iff₀ P).mp h']
  have Z : G.divergence v=0 := by rw [G.divergence_mul,zd,smul_zero]
  have wp (j : Fin G.n) : 0≤w j+v j := by have b := (abs_le.mp (small j)).1; linarith
  have wm (j : Fin G.n) : 0≤w j-v j := sub_nonneg.mpr (abs_le.mp (small j)).2
  have plus := minimal (fun j=>w j+v j) wp (by rw [G.divergence_add,Z,add_zero,wb])
  have minus := minimal (fun j=>w j-v j) wm (by rw [G.divergence_sub,Z,sub_zero,wb])
  have middle (j : Fin G.n) : ((w j+v j)+(w j-v j))/2 = w j := by ring
  have strict : G.weightedCost p (fun j=>w j+v j)+ G.weightedCost p (fun j=>w j-v j) < 2*G.weightedCost p w := by
    unfold weightedCost; rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro j _; rw [←add_mul,←mul_assoc]; apply mul_le_mul_of_nonneg_right _ (G.edgeLength_pos j).le
      simpa only [middle j] using weak_midpoint hp hp' (wp j) (wm j)
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [←add_mul,←mul_assoc]; apply mul_lt_mul_of_pos_right _ (G.edgeLength_pos i)
      have NZ : v i≠0 := mul_ne_zero (inv_ne_zero AP.ne') hne
      have ne : w i+v i≠w i-v i := by intro h; apply NZ; linarith
      simpa only [middle i] using strict_midpoint hp hp' (wp i) (wm i) ne
  linarith only [plus,minus,strict]
end GS.Network
