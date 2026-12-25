import R17.ActualDyadicLocalOscillation
import R17.RealWeightedLevelSum

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma forward_mesh_padding {s₀:ℝ} (hs:0<s₀) {B N:ℕ}
    (hM:(B:ℝ)+30*(2:ℝ)^N<M) {k:ℕ} (hk:k≤N):
    s₀*(B:ℝ)+8*forwardScale s₀ N k < forwardScale s₀ N k*(M:ℝ):=by
  let s:=forwardScale s₀ N k
  have hs':0<s:=forwardScale_pos hs N k
  have hlow:s₀≤s:=by
    change s₀≤forwardScale s₀ N k
    rw [forwardScale_physical s₀ hk]
    unfold physicalScale
    exact (le_mul_iff_one_le_right hs).mpr (one_le_pow₀ (by norm_num))
  have hupper:s≤s₀*(2:ℝ)^N:=by
    have H:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
    simpa [forwardScale] using H
  have HH:=mul_lt_mul_of_pos_left hM hs
  have H1:=mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg M)
  have H2:=mul_le_mul_of_nonneg_left hupper (by norm_num:(0:ℝ)≤8)
  nlinarith [hs',H1,H2,show 0≤s₀*(2:ℝ)^N by positivity]

def spatialBudgetConstant (d:ℕ) (A τ:ℝ):ℝ:=
  localOscillationRealConstant d A*((d+1)^d:ℕ)*
    ((2*rowCap d)*(4*(11:ℝ)^d*(d:ℝ))+(11^d:ℕ)*(d:ℝ)*historyGridConstant d τ)

lemma spatialBudgetConstant_nonneg (d:ℕ) (A τ:ℝ):
    0 ≤ spatialBudgetConstant d A τ:=by
  unfold spatialBudgetConstant historyGridConstant rowCap
  have h0:=localOscillationRealConstant_nonneg d A
  have h1:=rowCompareConstant_nonneg d τ
  have h2:=angularGridConstant_nonneg d
  positivity

/-- Complete actual source (5.7) spatial receiver bound, including both
the baseline gradient and all finer oscillations. The weight is the true
past-decay row-cost weight, not a freely assumed scalar majorant. -/
theorem actualDyadicSpatialBudget {s₀ L A α:ℝ} (hs:0<s₀) (hLp:0<L)
    (hL:2*A+4≤L) (hα:0≤α) (ha:α≤A) (hd:0<d)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (N B:ℕ) (hS:Function.support g⊆coordinateBox d (s₀*(B:ℝ)))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
    (e₀:X d) (he₀:‖e₀‖=1)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
      (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N (gradient g)
    let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν u k x*
        dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
      ENNReal.ofReal (spatialBudgetConstant d A τ*(∫x,‖gradient g x‖ ∂volume)):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let D:=fun k (p:LatticeIndex d M)=>coordinateLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p)
  let V:=∫x,‖gradient g x‖ ∂volume
  let W:=gridSpatialWeight s τ z₀ lab Θ ν u
  let F:=dyadicOscillationDensity s₀ N L α g
  have hV:0 ≤ V:=integral_nonneg (fun _=>norm_nonneg _)
  have hD:∀k p,0 ≤ D k p:=fun k p=>coordinateLocalCharge_nonneg hg hgc hs M (N-k) _
  have ha0:∀k q,0 ≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hψ:∀k q,0 ≤ ψ k q:=fun k q=>spatialReceiverCharge_nonneg s τ z₀ lab Θ ν u N k q
  have hm:0<M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤N,s₀*(B:ℝ)+8*s k<s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤N,s₀*(B:ℝ)+4*s k<s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have H:=realWeightedLevelSum s (forwardScale_pos hs N) hd N hpad' F W
    (dyadicOscillationDensity_measurable hs hLp hα N hLip hgc)
    (gridSpatialWeight_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u)
    (dyadicOscillationDensity_nonneg hs N L α g)
    (gridSpatialWeight_nonneg s (forwardScale_pos hs N) hτ z₀ lab Θ ν u hu)
    (fun k _=>dyadicOscillationDensity_support hs hLp hL hα ha N hg.continuous hS k)
    (C:=localOscillationRealConstant d A) (R:=2*rowCap d)
    (localOscillationRealConstant_nonneg d A) (by unfold rowCap;positivity)
    D (fun k q=>(d:ℝ)*a k q) ψ hD (fun k q=>mul_nonneg (Nat.cast_nonneg _) (ha0 k q)) hψ
    (by
      intro k hk p hp j
      have HH:=dyadicOscillation_local_cost hs hLp hL hα ha hd N k hk hg hgc hLip hbox (hpad k hk) hp j
      simpa only [←mul_sum] using HH)
    (fun k hk p hp j=>gridSpatialWeight_local s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab Θ ν u hu hum N k hk hd
      (hpad' k hk) hp j)
  have hDtot:(∑k∈range (N+1),∑p,D k p)≤4*(11:ℝ)^d*(d:ℝ)*V:=by
    unfold D coordinateLocalCharge
    rw [sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑i:Fin d,directionalLocalCharge hg hgc
      (EuclideanSpace.single i 1) hs M k (gridNeighborhood 5 p)) N]
    have HH:=actualLocalCharge_total hg hgc hs M hm N 5 (fun i:Fin d=>EuclideanSpace.single i 1)
    norm_num [V,EuclideanSpace.norm_single,nsmul_eq_mul] at HH ⊢
    exact HH
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have hA:(∑k∈range (N+1),∑q,a k q*ψ k q)≤historyGridConstant d τ*V:=Hforward.1
  have hA':(∑k∈range (N+1),∑q,ψ k q*((d:ℝ)*a k q))≤(d:ℝ)*(historyGridConstant d τ*V):=by
    have he:∀k q,ψ k q*((d:ℝ)*a k q)=(d:ℝ)*(a k q*ψ k q):=by intro k q;ring
    simp_rw [he,←mul_sum]
    exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  refine H.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC:=localOscillationRealConstant_nonneg d A
  have hR:0 ≤ 2*rowCap d:=by unfold rowCap;positivity
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hDtot hR)
    (mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold spatialBudgetConstant
  ring

end
end R17
