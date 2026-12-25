import Gilbert.JointAssemble
import Gilbert.JointLowerSize
open Set Filter
open scoped Topology
noncomputable section
namespace GS.JointRate
/-- Explicit remaining construction interface, with no asymptotic estimates or
rounding losses for the integration author to assume. -/
def targetRealized:Prop:=∀ (q:ℕ→ℕ)(a:ℕ→ℝ),Tendsto q atTop atTop →
    (∀ j,a j∈Ioo (0:ℝ) (1/2)) → Tendsto a atTop (𝓝 0) →
    ∀ c:ℝ,0<c → c<1 → ∀ᶠ i in atTop,
      GS.JointLower.targetN (q i) c (a i)∈equalMassCounts (q i+1) (1-a i)
theorem target_to_witnesses (optimal:targetRealized):jointLowerWitnesses:=by
  intro d p hd hp hp1 ε εp
  let q:=fun j=>d j-1
  let a:=fun j=>1-p j
  let e:=min (ε/2) (1/2:ℝ);let c:=1-e
  have e0:0<e:=lt_min (half_pos εp) (by norm_num)
  have e1:e≤1/2:=min_le_right _ _
  have he:e≤ε/2:=min_le_left _ _
  have c0:0<c:=by dsimp only [c];linarith
  have c1:c<1:=by dsimp only [c];linarith
  have cg:1-ε<c:=by dsimp only [c];linarith
  have aa(j:ℕ):a j∈Ioo (0:ℝ) (1/2):=by
    refine ⟨sub_pos.mpr (hp j).2,?_⟩
    change 1-p j<1/2;linarith only [(hp j).1]
  have at0:Tendsto a atTop (𝓝 0):=by simpa [a] using (tendsto_const_nhds (x:=(1:ℝ))).sub hp1
  have qt:Tendsto q atTop atTop:=tendsto_atTop.2 fun m=>(hd.eventually (eventually_ge_atTop (m+1))).mono fun j h=>by dsimp only [q];omega
  have bound:=optimal q a qt aa at0 c c0 c1
  have large:=JointLower.target_superpoly q a qt (fun j=>(aa j).1) at0 c0 0 1 (by norm_num)
  have it:Tendsto (fun j=>(d j:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hd)
  have et:Tendsto (fun j=>c-(c+4)*(d j:ℝ)⁻¹) atTop (𝓝 c):=by simpa using (tendsto_const_nhds (x:=c)).sub (it.const_mul (c+4))
  filter_upwards [bound,large,(tendsto_order.mp et).1 (1-ε) cg,hd.eventually (eventually_ge_atTop 2)] with j mem sz discount dj
  have qd:q j+1=d j:=by dsimp only [q];omega
  have pa:1-a j=p j:=by dsimp only [a];ring
  rw [qd,pa] at mem
  let n:=JointLower.targetN (q j) c (a j)
  have szn:1≤n:=by exact_mod_cast (by simpa using sz : (1:ℝ)≤(n:ℝ))
  have ap:0<a j:=(aa j).1
  have aj2:a j<1/2:=(aa j).2
  have ar:2*a j≤1:=by rw [mul_comm];exact ((lt_div_iff₀ (by norm_num:(0:ℝ)<2)).mp aj2).le
  have lo: c*(a j)*(q j:ℝ)-4*(a j)≤(n:ℝ)^(2*(a j))-1:=(JointLower.target_power_bounds (Nat.cast_nonneg _) c0 ap ar szn).1
  have dp:(0:ℝ)<d j:=by exact_mod_cast (show 0<d j by omega)
  have subdim: (q j:ℝ)=(d j:ℝ)-1:=by exact_mod_cast (show ((q j:ℕ):ℝ)=(d j:ℝ)-1 by exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast qd)))
  refine ⟨n,mem,?_⟩
  change 1-ε≤((n:ℝ)^(2*(a j))-1)/((a j)*(d j:ℝ))
  apply discount.le.trans
  apply (le_div_iff₀ (mul_pos ap dp)).mpr
  apply le_trans _ lo
  rw [subdim];apply le_of_eq;field_simp [dp.ne'] <;> ring
theorem of_target_realized (optimal:targetRealized):GS.jointTarget :=
  assemble (target_to_witnesses optimal)
end GS.JointRate
