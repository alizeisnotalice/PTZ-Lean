import Gilbert.PhysicalMajority
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def keep {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (g:ℝ→Prop) [DecidablePred g] :=
  I.filter (fun i=>g i.1)
theorem row_keep {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(g:ℝ→Prop)[DecidablePred g] (r:ℝ) :
    row (keep I g) r=if g r then row I r else ∅ := by
  classical
  by_cases h:g r <;> ext j <;> simp [row,keep,h]
theorem occupancy_keep {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(g:ℝ→Prop)[DecidablePred g] (r:ℝ) :
    occupancy (keep I g) r = if g r then occupancy I r else 0 := by
  unfold occupancy;rw [row_keep];split_ifs <;>simp
theorem low_mass_powers {k n:ℕ}{x p s₀ W:ℝ} (pp:0<p) (xp:0<x) (Wp:0<W) (sp:0≤s₀)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (budget:∀ i∈I,i.1≤W) :
    ∑ i∈keep I (fun r=>((row I r).card:ℝ)<s₀),i.1^p≤s₀*W^p/(1-(1/2:ℝ)^p) := by
  classical
  let g:=fun r=>((row I r).card:ℝ)<s₀
  have F (r:ℝ)(_hr:r∈ladder n x): ((row I r).card:ℝ)=0 ∨ r≤W := by
    by_cases h:(row I r).Nonempty
    · obtain ⟨j,hj⟩:=h; exact Or.inr (budget (r,j) (Finset.mem_filter.mp hj).2)
    · exact Or.inl (by rw [Finset.not_nonempty_iff_eq_empty.mp h];simp)
  have lh:=low_level_count pp xp Wp sp n (fun r=>(row I r).card) F
  rw [map_sum_finset _ (ladder_nodup _ xp)] at lh
  rw [sum_rows (ladder n x).toFinset (keep I g) (fun i hi=>List.mem_toFinset.mpr (inside _ (Finset.mem_filter.mp hi).1)) (fun i=>i.1^p)]
  apply le_trans (le_of_eq ?_) lh
  apply Finset.sum_congr rfl; intro r hr
  rw [row_keep];by_cases h:g r <;> simp [h,g,Finset.sum_const,nsmul_eq_mul,mul_comm] at *

def ax {k:ℕ} (p l:ℝ)(I:Finset (ℝ×(Fin k×Bool))) : ℝ :=
  ∑ i∈I,i.1^p*(coeff p l i.1*(2*(k:ℝ))^(p-1))
def trn {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) : Space q :=
  ∑ i∈I,(i.1^p*scale (k:=k) p l i.1) • anti (E i.1) i.2
theorem actual_parts {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) :
    ∑ i∈I,i.1^p • dir p l E i=cat (ax p l I) (trn p l E I) := by
  simp only [ax,trn,dir,latitude,cat_smul,cat_sum,smul_smul];rfl
theorem parts_eq {q k n:ℕ} {p x:ℝ} (k0:0<k) (pp:0<p) (xp:0<x)
    (E:ℝ→Fin k→Space q) (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x) :
    let l:=floorScale n x
    ax p l I=(2*(k:ℝ))^p*axial p (occupancy I) (ladder n x) ∧
    trn p l E I=(∑ r∈(ladder n x).toFinset,(r^p*scale (k:=k) p l r) • ∑ j∈row I r,anti (E r) j) := by
  have both:=(actual_parts p (floorScale n x) E I).symm.trans (actual_components k0 xp pp E I inside)
  constructor
  · exact congrArg (fun v:Space (q+1)=>v 0) both
  · ext j;exact congrArg (fun v:Space (q+1)=>v j.succ) both

theorem sparse_axial {k n:ℕ} {p x T:ℝ} (kp:0<k) (hp:0<p) (p1:p≤1) (xp:0<x)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (powers:(∑ i∈I,i.1^p)≤T) :
    ax p (floorScale n x) I ≤ (2*(k:ℝ))^(p-1)*T := by
  let b:=(2*(k:ℝ))^(p-1)
  have b0:0≤b := by dsimp only [b];positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left powers b0)
  rw [Finset.mul_sum];apply Finset.sum_le_sum;intro i hi
  have mpos:=positive_levels _ (ladder_admissible n x xp).1 _ (inside _ hi)
  have h:=coeff_bounds hp p1 mpos (ladder_range xp (inside _ hi)).1
  have W:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 b0) (Real.rpow_nonneg mpos.le p)
  simpa only [one_mul,mul_comm b (i.1^p)] using W

theorem split_parts {q k:ℕ}(p l:ℝ)(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))
    (g:ℝ→Prop)[DecidablePred g] :
    ax p l I = ax p l (keep I g)+ax p l (keep I (fun r=>¬g r)) ∧
    trn p l E I = trn p l E (keep I g)+trn p l E (keep I (fun r=>¬g r)) := by
  constructor <;> apply Eq.symm <;> apply Finset.sum_filter_add_sum_filter_not
end GS.Multiscale
