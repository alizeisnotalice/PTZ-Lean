import Gilbert.PhysicalDominant
import Gilbert.PhysicalLight
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
/-- All subsets of the actual multilevel ladder. Inputs consist only of frame
properties and explicit scalar parameter restrictions, not candidate cuts. -/
theorem all_subsets {k q n:ℕ} {p x s₀ μ δ η β L:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k)
    (xp:0<x)(sp:0<s₀)(μ0:0≤μ)(β0:0<β)(β1:β≤1)(δ0:0≤δ)(δ1:δ≤1)(η0:0≤η)(ηδ:η≤δ)(L0:0≤L)
    (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (coh:∀ {a b:ℝ×(Fin k×Bool)},a.1∈ladder n x → b.1∈ladder n x → a≠b →
      ⟪anti (E a.1) a.2,anti (E b.1) b.2⟫≤μ)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (frame:∀ r∈ladder n x,∀ w:Word k,
       ‖∑ j,wordCoeff w j • E r j‖≤4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((2*k)/w.1.card))/Real.sqrt q))
    (choice:4*η^2≤p*Levels.δ p/(2*(1+Levels.δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*(2*k)≤((2*(k:ℝ))^p)^2*(floorScale n x/2)^p*Levels.δ p)
    (margin:max (((2:ℝ)^(p-1))^2) (β^(2*p-1))+9*δ≤1)
    (error_ax:(2*(k:ℝ))^(p-1)*(s₀/(1-(1/2:ℝ)^p))≤δ)
    (error_tr:μ*(s₀/(1-(1/2:ℝ)^p))^2≤δ^2)
    (scale: (floorScale n x)^(p-1)≤L*x^(p-1))
    (small:2*(μ+((2*(k:ℝ))^(p-1))^2)*L≤p/2) (tiny:((1-β)/β)^(2*p-1)≤p/2) :
    ∀ I:Finset (ℝ×(Fin k×Bool)),(∀ i∈I,i.1∈ladder n x) →
       ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr p1
  have dp:0<Levels.δ p:=by unfold Levels.δ;positivity
  intro I
  induction I using Finset.strongInductionOn
  rename_i I ih
  intro inside
  by_cases empty:I=∅
  · subst I;simp [Real.zero_rpow pp.ne']
  have frame' r (hr:r∈ladder n x) : rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q) := by
    unfold rowNorm count; rw [mask_sum];exact frame _ hr _
  by_cases big:∃ r∈ladder n x,1/2<occupancy I r
  · obtain ⟨r,hr,occ⟩:=big
    have fl:=floorScale_positive n xp
    have f: floorScale n x/2≤selected (occupancy I) (ladder n x) := by
      have mx:=mul_le_mul (ladder_range xp hr).1 occ.le (by norm_num : 0≤(1/2:ℝ)) (positive_levels _ (ladder_admissible _ _ xp).1 _ hr).le
      exact (by simpa [div_eq_mul_inv] using mx : floorScale n x/2≤r*occupancy I r).trans (individual_budget xp _ (fun a _=>(occupancy_range k0 I a).1) hr)
    apply physical_majority hp p1 k0 xp sp η0 E unit I inside recv (fun r hr _=>frame' r hr) choice
    exact size.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) f pp.le) (sq_nonneg _)) dp.le)
  · push_neg at big
    by_cases dom:∃ u∈I,β*(∑ j∈I,j.1)<u.1
    · obtain ⟨u,hu,dm⟩:=dom
      exact physical_dominant hp p1 k0 xp μ0 β0 β1 tiny E I u hu inside unit dm
        (fun j hj=>coh (inside u hu) (inside j hj)) scale L0 small
        (ih _ (Finset.erase_ssubset hu) (fun j hj=>inside j (Finset.mem_erase.mp hj).2))
    · push_neg at dom
      exact physical_light hp p1 k0 xp sp μ0 β0.le β1 δ0 δ1 ηδ E unit I (Finset.nonempty_iff_ne_empty.mpr empty) inside big dom
        (fun i hi j hj=>coh (inside i hi) (inside j hj)) recv frame' margin error_ax error_tr
end GS.Multiscale
