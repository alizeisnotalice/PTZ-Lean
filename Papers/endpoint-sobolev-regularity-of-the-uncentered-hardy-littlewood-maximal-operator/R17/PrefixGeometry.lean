import R17.PrefixBirth
import R17.GridSpatialGeometry

namespace R17
open Finset Real Metric
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {d:ℕ}

lemma prefixCoeff_nonzero_init (w:ℕ→I→I→ℝ) (k:ℕ) (p:Fin (k+2)→I)
    (h:prefixCoeff w (k+1) p≠0):
    prefixCoeff w k (Fin.init p)≠0:=by
  rw [prefixCoeff] at h
  exact left_ne_zero_of_mul h

lemma prefixCoeff_edge_nonzero (w:ℕ→I→I→ℝ):
    ∀k (p:Fin (k+1)→I),prefixCoeff w k p≠0→∀l (hl:l<k),
      w l (p ⟨l,by omega⟩) (p ⟨l+1,by omega⟩)≠0:=by
  intro k
  induction k with
  | zero=>intro p h l hl;omega
  | succ k ih=>
    intro p hp l hl
    by_cases h:l=k
    · subst l
      rw [prefixCoeff] at hp
      have H:=right_ne_zero_of_mul hp
      exact H
    · have H:=ih (Fin.init p) (prefixCoeff_nonzero_init w k p hp) l (by omega)
      exact H

lemma interpolation_center_close {s:ℝ} (hs:0<s) {p q:Fin d→ℤ}
    (h:interpolationCoeff s p q≠0) (i:Fin d):
    |gridCenter s p i-gridCenter (s/2) q i|≤s/2:=by
  obtain ⟨j,rfl⟩:=nonzero_interpolation_child hs h
  have H:gridCenter s p i-gridCenter (s/2) (fineChild p j) i=
      -(s/2)*(childShift (j i):ℝ):=by
    simp only [gridCenter,fineChild,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [H,abs_mul,abs_neg,abs_of_pos (by positivity:0<s/2)]
  have H':|(childShift (j i):ℝ)|≤1:=by
    generalize hj:j i=z
    fin_cases z <;> norm_num [childShift]
  simpa using mul_le_mul_of_nonneg_left H' (by positivity:0≤s/2)

/-- The exact source geometric bound: across a real nonzero refinement
path, adjacent centre shifts are at most half a coarse scale; the
total distance to a terminal prefix is bounded by the scale drop. -/
theorem refinementPath_center_drop {M:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2):
    ∀k (p:Fin (k+1)→LatticeIndex d M),
      prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) k p≠0→
      ∀l (hl:l≤k) (i:Fin d),
      |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p (Fin.last k)).1 i|≤s l-s k:=by
  intro k
  induction k with
  | zero=>
    intro p hp l hl i
    have h:l=0:=by omega
    subst l
    simp
  | succ k ih=>
    intro p hp l hl i
    by_cases h:l=k+1
    · subst l
      simp [Fin.last]
    · have hk:l≤k:=by omega
      have H:=ih (Fin.init p) (prefixCoeff_nonzero_init _ k p hp) l hk i
      change |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤s l-s k at H
      have hn:=prefixCoeff_edge_nonzero (fun l (p q:LatticeIndex d M)=>interpolationCoeff (s l) p.1 q.1)
        (k+1) p hp k (by omega)
      have Ha:=interpolation_center_close (hs k) hn i
      rw [←hhalf k] at Ha
      have Htri:=abs_sub_le (gridCenter (s l) (p ⟨l,by omega⟩).1 i)
        (gridCenter (s k) (p ⟨k,by omega⟩).1 i)
        (gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i)
      change |gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i|≤s (k+1) at Ha
      rw [hhalf k] at Ha ⊢ Htri
      linarith

/-- Every active hat at the terminal endpoint or in a level-k receiver
cube is within the honest comparison neighborhood of its ancestor.
The exact bound 51 is smaller than the source's radius 80. -/
theorem refinementPath_active_near {M N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤k) (hk:k≤N) (x:X d) (z:LatticeIndex d M)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hz:tensorHat (s l) z.1 x≠0):
    ∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
  have hmono:∀a b,a≤b→s b≤ s a:=by
    intro a b h
    induction b,h using Nat.le_induction with
    | base=>rfl
    | succ b hb ih=>
      rw [hhalf b]
      linarith [hs b]
  intro i
  let y:=gridCenter (s N) (p (Fin.last N)).1 i
  let a:=gridCenter (s l) (p ⟨l,by omega⟩).1 i
  let b:=gridCenter (s k) (p ⟨k,by omega⟩).1 i
  have H1:|a-y|≤s l-s N:=refinementPath_center_drop s hs hhalf N p hp l (hl.trans hk) i
  have H2:|b-y|≤s k-s N:=refinementPath_center_drop s hs hhalf N p hp k hk i
  have H3:|x i-b|≤24*s k:=hx i
  have H4:=tensorHat_support_coordinate (hs l) hz i
  have H5:|gridCenter (s l) z.1 i-x i|<s l:=by
    rw [abs_sub_comm]
    exact H4
  have H6:=abs_sub_le (gridCenter (s l) z.1 i) (x i) a
  have H7:=abs_sub_le (x i) b a
  have H8:=abs_sub_le b y a
  rw [abs_sub_comm y a] at H8
  have H9:|gridCenter (s l) z.1 i-a|≤51*s l:=by
    calc
      _ ≤ |gridCenter (s l) z.1 i-x i|+(|x i-b|+(|b-y|+|a-y|)):=H6.trans (add_le_add_left (H7.trans (add_le_add_left H8 _)) _)
      _ ≤ s l+(24*s k+(s k-s N+(s l-s N))):=add_le_add H5.le (add_le_add H3 (add_le_add H2 H1))
      _ ≤ 51*s l:=by linarith only [hmono l k hl,hs N,hs l]
  dsimp [a,gridCenter] at H9
  rw [←mul_sub,abs_mul,abs_of_pos (hs l)] at H9
  apply (mul_le_mul_left (hs l)).mp
  simpa [mul_comm] using H9

end
end R17
