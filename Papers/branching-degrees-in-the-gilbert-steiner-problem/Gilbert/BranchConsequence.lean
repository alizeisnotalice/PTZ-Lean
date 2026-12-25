import Gilbert.JointSequenceScope

noncomputable section
open Set Filter
open scoped Topology
namespace GS
/-- A count contributed by an optimal equal-mass star is one less than
an attained branch degree. No upper bound on unrestricted masses is asserted. -/
theorem succ_mem_branchDegrees {d n:ℕ}{p:ℝ}
    (hn:n∈equalMassCounts d p):n+1∈branchDegrees d p:=by
  obtain ⟨G,z,v,op,star,_,val⟩:=hn
  exact ⟨G,v,op,star.2.1,val⟩

/-- The paragraph following Theorem 1.2: an unrestricted bound depending
only on d cannot grow slower than exp((1/2−o(1))d). This exhibits actual
finite optimal networks and does not presume that a dimension-only upper
bound on unequal masses exists. -/
theorem exponential_branch_witnesses_of_joint (J:fullJointStatement) :
    ∀ ε:ℝ,0<ε → ∀ᶠ d:ℕ in atTop,∃ p∈Ioo (1/2:ℝ) 1,∃ n∈branchDegrees d p,
      Real.exp ((1/2-ε)*(d:ℝ)) ≤ (n:ℝ) := by
  obtain ⟨N,Nmax,_,D,Dmax,limit⟩:=J
  intro ε ep
  filter_upwards [limit.eventually (eventually_gt_nhds (by linarith : (1/2:ℝ)-ε<1/2)),
    eventually_ge_atTop (2:ℕ)] with d bound dh
  obtain ⟨p,hp,pval⟩:=(Dmax d dh).1
  have hpos:(0:ℝ)<d:=by exact_mod_cast (by omega:0<d)
  have cnt:D d∈equalMassCounts d p:=by rw [←pval];exact (Nmax d dh p hp).1
  have two:=GS.pair_realized d dh (show 0<p by linarith only [hp.1]) hp.2
  have atLeast:2≤D d:=by rw [←pval];exact (Nmax d dh p hp).2 two
  have dpos:(0:ℝ)<D d:=by exact_mod_cast (by omega:0<D d)
  refine ⟨p,hp,D d+1,succ_mem_branchDegrees cnt,?_⟩
  have E: (1/2-ε)*(d:ℝ)<Real.log (D d):=(lt_div_iff₀ hpos).mp bound
  calc
    _ ≤ Real.exp (Real.log (D d)) := (Real.exp_le_exp.mpr E.le)
    _ = (D d:ℝ) := Real.exp_log dpos
    _ ≤ ((D d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ _
end GS
