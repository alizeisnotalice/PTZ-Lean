import Gilbert.LayerGeometry
noncomputable section
namespace GS.Multiscale
open GS.Levels
def Receiver (p x K q C η s₀:ℝ)(n:ℕ) : Prop :=
    ∀ Y:ℝ,0<Y  →  ∀ s Z:ℝ → ℝ,
    (∀ r∈ladder n x,s r∈Set.Icc (0:ℝ) K)  → 
    (∀ r∈ladder n x,s r=0 ∨ s₀≤s r)  → 
    (∀ r∈ladder n x,r*s r≤Y)  → 
    (∀ r∈ladder n x,Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q))  → 
    ((ladder n x).map (fun r => r^p*Z r)).sum ≤ η*Y^p
/-- Apply Lemma 3.2 after masking a subset of levels, including the case
where that subset carries zero mass. -/
theorem receive_mask {p x K q C η s₀ Y:ℝ} {n:ℕ} (pp:0<p) (xp:0<x) (kp:0<K) (yp:0≤Y)
    (recv:Receiver p x K q C η s₀ n) (g:ℝ → Prop)[DecidablePred g] (s Z:ℝ → ℝ)
    (range:∀ r∈ladder n x,g r → s r∈Set.Icc (0:ℝ) K)
    (big:∀ r∈ladder n x,g r → s₀≤s r) (budget:∀ r∈ladder n x,g r → r*s r≤Y)
    (cap:∀ r∈ladder n x,g r → Z r≤C*(Real.sqrt (s r)+s r*Real.sqrt (1+Real.log (K/s r))/Real.sqrt q)) :
    ((ladder n x).map (fun r=>r^p*(if g r then Z r else 0))).sum≤η*Y^p := by
  classical
  let f:=fun r=>if g r then s r else 0
  let z:=fun r=>if g r then Z r else 0
  have range' r (hr:r∈ladder n x) : f r∈Set.Icc (0:ℝ) K := by
    dsimp only [f];split_ifs with h;exact range _ hr h;exact ⟨le_rfl,kp.le⟩
  have big' r (hr:r∈ladder n x) : f r=0 ∨ s₀≤f r := by
    dsimp only [f];split_ifs with h;exact Or.inr (big _ hr h);exact Or.inl rfl
  have budget' r (hr:r∈ladder n x) : r*f r≤Y := by
    dsimp only [f];split_ifs with h;exact budget _ hr h;simpa using yp
  have cap' r (hr:r∈ladder n x) : z r≤C*(Real.sqrt (f r)+f r*Real.sqrt (1+Real.log (K/f r))/Real.sqrt q) := by
    dsimp only [f,z];split_ifs with h;exact cap _ hr h;simp
  rcases yp.eq_or_lt with hh|hyp
  · subst Y
    rw [Real.zero_rpow pp.ne',mul_zero]
    rw [map_sum_finset _ (ladder_nodup n xp)]
    apply Finset.sum_nonpos
    intro r hn;have hr:=List.mem_toFinset.mp hn
    have r0:= positive_levels _ (ladder_admissible _ _ xp).1 _ hr
    have e : f r=0 := le_antisymm (by by_contra bad;exact (not_lt.mpr (budget' r hr)) (mul_pos r0 (lt_of_not_ge bad))) (range' _ hr).1
    have cap0:=cap' r hr;rw [e] at cap0;simp at cap0
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg r0.le _) cap0
  · exact recv Y hyp f z range' big' budget' cap'
theorem individual_budget {x:ℝ} {n:ℕ} (xp:0<x) (g:ℝ → ℝ) (gn:∀ r∈ladder n x,0≤g r)
    {r:ℝ}(hr:r∈ladder n x) : r*g r≤selected g (ladder n x) := by
  rw [selected_finset _ xp]
  exact Finset.single_le_sum (fun k hk=>mul_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ (List.mem_toFinset.mp hk)).le (gn _ (List.mem_toFinset.mp hk))) (List.mem_toFinset.mpr hr)
end GS.Multiscale
