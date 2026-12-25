import Gilbert.Majority
noncomputable section
namespace GS.Levels
/-- Actual two-gap bound on the sum of the small signed residues and the
large-residue contribution.  The explicit scale condition is the second part
of (3.6) before passage to large dimension. -/
theorem majority_levels {p x K s₀ η Q:ℝ} (hp:1/2<p) (hp':p<1) (xp:0<x)
    (kp:0<K) (sp:0<s₀) (eta:0≤η) (Q0:0≤Q)
    (n:ℕ) (φ s:ℝ→ℝ) (fr:∀ r∈ladder n x,φ r∈Set.Icc (0:ℝ) 1)
    (s0:∀ r∈ladder n x,0≤s r) (sm:∀ r∈ladder n x,s r≤K*min (φ r) (1-φ r))
    (choice:4*η^2≤p*δ p/(2*(1+δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*K ≤ (K^p)^2*(selected φ (ladder n x))^p*δ p)
    (high:Q≤η*(K*selected (fun r=>min (φ r) (1-φ r)) (ladder n x))^p) :
    let xs:=ladder n x
    let X:=(xs.map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum
    (X+Q)^2≤(K^p)^2*((selected φ xs)^(2*p)-(axial p φ xs)^2) := by
  let xs:=ladder n x
  let ψ:=fun r=>min (φ r) (1-φ r)
  let F:=selected φ xs
  let M:=selected ψ xs
  let P:=axial p φ xs
  let D:=defect p φ xs
  let X:=(xs.map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum
  let U:=s₀*x^p/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have ap:0<1-p:=sub_pos.mpr hp'
  have adm:= (ladder_admissible n x xp).1
  have pos r (hr:r∈xs) := (positive_levels _ adm r hr).le
  have pf r (hr:r∈xs) : ψ r∈Set.Icc (0:ℝ) 1 := ⟨le_min (fr r hr).1 (sub_nonneg.mpr (fr r hr).2), (min_le_left _ _).trans (fr r hr).2⟩
  have M0:0≤M := (selected_bounds ψ xs adm pf).1
  have F0:0≤F := (selected_bounds φ xs adm fr).1
  have dp:0<δ p := by unfold δ;positivity
  have d0:0≤D := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (pos r hr) _) (pf _ hr).1
  have W0:0≤X := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
    apply mul_nonneg (Real.rpow_nonneg (pos r hr) _);split_ifs;exact s0 _ hr;rfl
  have P0:0≤P := axial_nonneg pp.le φ xs adm (fun r hr=>(fr _ hr).1)
  have gap:=first_gap p pp hp' φ xs adm fr
  change P+δ p*D≤F^p at gap
  have gap2:=second_gap hp hp' φ xs adm fr
  have power (y:ℝ)(y0:0≤y) : y^(2*p)=(y^p)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul y0,Real.rpow_two]
  change (p*δ p/(2*(1+δ p)))*M^(2*p) ≤ F^(2*p)-P^2 at gap2
  rw [power M M0,power F F0] at gap2
  have S:=small_populations pp xp kp.le sp.le n φ s s0 sm
  change X^2≤U*(K*D) at S
  have S':4*X^2≤(K^p)^2*F^p*(δ p*D) := by
    have m:=mul_le_mul_of_nonneg_right size d0
    change 4*U*K*D≤(K^p)^2*F^p*δ p*D at m
    linarith only [S,m]
  change Q≤η*(K*M)^p at high
  rw [Real.mul_rpow kp.le M0] at high
  change (X+Q)^2≤(K^p)^2*(F^(2*p)-P^2)
  rw [power F F0]
  exact majority_combine P0 (axial_le_selected pp hp' xs adm φ fr) d0 W0 Q0
    (by positivity : 0<p*δ p/(2*(1+δ p))) dp (Real.rpow_nonneg kp.le p)
    (Real.rpow_nonneg M0 p) (by linarith only [gap]) gap2 S' (by simpa only [mul_assoc] using high) eta choice

/-- On sparsely occupied dyadic levels, the weighted count is controlled by
the largest occupied mass, not by the number of levels. -/
theorem low_level_count {p x W s₀:ℝ} (pp:0<p) (xp:0<x) (Wp:0<W) (sp:0≤s₀)
    (n:ℕ)(k:ℝ→ℝ) (size:∀ r∈ladder n x,k r=0 ∨ r≤W) :
    ((ladder n x).map (fun r=> r^p*(if k r<s₀ then k r else 0))).sum
      ≤ s₀*W^p/(1-(1/2:ℝ)^p) := by
  let f:=fun r:ℝ => if r≤W then r^p else 0
  have cmp:=sum_cmp (ladder n x) (fun r=>r^p*(if k r<s₀ then k r else 0)) (fun r=>s₀*f r) (fun r hr=>by
    dsimp only
    have rr:=Real.rpow_nonneg (positive_levels _ (ladder_admissible n x xp).1 _ hr).le p
    by_cases rW:r≤W
    · dsimp only [f];rw [if_pos rW,mul_comm s₀];apply mul_le_mul_of_nonneg_left _ rr;split_ifs with h;exact h.le;exact sp
    · dsimp only [f];rw [if_neg rW,(size _ hr).resolve_right rW];simp)
  rw [sum_scal] at cmp
  apply (cmp.trans (mul_le_mul_of_nonneg_left (dyadic_small pp n x W xp Wp) sp)).trans_eq
  ring
end GS.Levels
