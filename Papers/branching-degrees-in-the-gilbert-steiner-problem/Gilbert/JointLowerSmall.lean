import Gilbert.JointLowerScalarCriteria
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointLower
/-- Every bounded size eventually passes the genuine pair-coherence bound.
Computed for the target, not the larger sample used for expurgation. -/
theorem all_small (n p:ℕ→ℝ)(nt:Tendsto n atTop atTop)(pt:Tendsto p atTop (𝓝 1))
    (p1:∀ i,p i<1)(s₀:ℕ) :
    ∀ᶠ i in atTop,∀ s∈Finset.Icc 2 s₀,1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (n i) (p i) s := by
  apply (eventually_all_finset (Finset.Icc 2 s₀)).mpr
  intro s hs
  have s2:(2:ℝ)≤s:=by exact_mod_cast (Finset.mem_Icc.mp hs).1
  have sp:(0:ℝ)<s:=by linarith
  have G:Tendsto (fun i=>2*p i-1) atTop (𝓝 1):=by convert (pt.const_mul 2).sub_const 1 using 1 <;> norm_num
  have T:Tendsto (fun i=>(s:ℝ)^(2*p i-1)) atTop (𝓝 (s:ℝ)):=by simpa using (Real.continuousAt_const_rpow sp.ne').tendsto.comp G
  have ln:Tendsto (fun i=>Real.log (n i)) atTop atTop:=Real.tendsto_log_atTop.comp nt
  have ratio:Tendsto (fun i=>1-Real.log s*(Real.log (n i))⁻¹) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_inv_atTop_zero.comp ln).const_mul (Real.log s))
  have U:Tendsto (fun i=>(s:ℝ)^(2*p i-1)*(1-Real.log s*(Real.log (n i))⁻¹)) atTop (𝓝 (s:ℝ)):=by simpa using T.mul ratio
  have gap:1+(99/100:ℝ)*((s:ℝ)-1)<s:=by linarith
  filter_upwards [(tendsto_order.mp U).1 _ gap,nt.eventually (eventually_ge_atTop (s:ℝ))] with i H ns
  have n1:1<n i:=by linarith
  have ln0:(Real.log (n i))≠0:=(Real.log_pos n1).ne'
  have low:=lambda_power_lower n1 (p1 i) (show 1≤(s:ℝ) by linarith) ns
  have eq:1-Real.log s*(Real.log (n i))⁻¹=Real.log (n i/s)/Real.log (n i):=by
    rw [Real.log_div (by linarith: n i≠0) sp.ne'];field_simp [ln0] <;> ring
  rw [eq] at H;exact H.le.trans low

/-- Assemble the exact disjunction required by the finite stochastic
construction. S is any superset of the indicated intermediate sparse sizes. -/
theorem size_criteria {q k m M s₀:ℕ}{p c L₀:ℝ} (hq:0<q)(hk:0<k)(hp:p<1)(c0:0<c)(c1:c<1)
    (pow:(2*(k:ℝ))^(2*(1-p))-1≤c*(1-p)*(q:ℝ))
    (S:Finset ℕ)(sparse:∀ s:ℕ,2≤s → s≤k → s₀≤s → L₀≤Real.log ((2*(k:ℝ))/s) → s∈S)
    (small:∀ s∈Finset.Icc 2 s₀,1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (2*(k:ℝ)) p s)
    (ovs:(m:ℝ)/k≤1+gapRatio c/4)(two:(m:ℝ)/k≤2)(mesh:2*(q:ℝ)/M≤denseXi c L₀):
    ∀ s:ℕ,2≤s → s≤k →
      1+(99/100:ℝ)*((s:ℝ)-1)≤lambda (2*(k:ℝ)) p s ∨ s∈S ∨
       (∃ t:ℝ,0<t ∧ 0≤denseShift (2*(k:ℝ)) L₀ s ∧ 0≤lambda (2*(k:ℝ)) p s ∧
         (s:ℝ)*denseShift (2*(k:ℝ)) L₀ s+2*(m:ℝ)*(Real.exp (t^2/2-t*denseShift (2*(k:ℝ)) L₀ s)/(Real.exp 1*t)+denseXi c L₀+2*(q:ℝ)/M)≤Real.sqrt ((q:ℝ)*(s:ℝ)*lambda (2*(k:ℝ)) p s)):=by
  intro s h2 sk
  by_cases h:s≤s₀
  · exact Or.inl (small s (Finset.mem_Icc.mpr ⟨h2,h⟩))
  by_cases l:L₀≤Real.log ((2*(k:ℝ))/s)
  · exact Or.inr (Or.inl (sparse s h2 sk (by omega) l))
  · exact Or.inr (Or.inr (dense_scalar hq hk (by omega) sk c0 c1 hp pow (le_of_not_ge l) ovs two mesh))
end GS.JointLower
