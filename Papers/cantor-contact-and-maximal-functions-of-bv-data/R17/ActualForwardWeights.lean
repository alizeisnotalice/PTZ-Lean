import R17.ActualForwardGrid
import R17.GridBadSup

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def angularGridConstant (d:ℕ):ℝ:=(8*(2048^d:ℝ)/(1/3)^d)*11
def historyGridConstant (d:ℕ) (τ:ℝ):ℝ:=
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  K*(52+4*(1+2/(τ/16)^2)*angularGridConstant d+8*(1+2/(τ/8)^2))

lemma angularGridConstant_nonneg (d:ℕ):0≤angularGridConstant d:=by unfold angularGridConstant;positivity

/-- Literal complete source (4.5) and (4.6) for the actual finite
grid and smooth-gradient vector moments (indeed arbitrary integrable
vector field). The constants are independent of its support, the
number of scales, and the lattice box. -/
theorem actualForward_weights {v:X d→X d} (hv:Integrable v volume) (e:X d) (he:‖e‖=1)
    {s₀:ℝ} (hs:0<s₀) (N B:ℕ) (hbox:∀y,v y≠0→∀i,|y i|≤s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N v k) (forwardDirection e s₀ N v k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N v
    let θ:=forwardDirection (M:=M) e s₀ N v
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
        historyGridConstant d τ*(∫y,‖v y‖ ∂volume) ∧
    (∑k∈range (N+1),∑q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n))≤
        ((Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d)*(∫y,‖v y‖ ∂volume):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N v
  let θ:=forwardDirection (M:=M) e s₀ N v
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let w:=forwardWeight (d:=d) (M:=M) s₀ N
  let V:=∫y,‖v y‖ ∂volume
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  have hC:0≤C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hM0:0<M:=by
    have H:(0:ℝ)<(M:ℝ):=lt_of_le_of_lt (by positivity : 0≤(B:ℝ)+30*(2:ℝ)^N) hM
    exact_mod_cast H
  have hbox':∀y,v y≠0→∀i,|y i|≤s₀*(M:ℝ):=fun y hy i=>
    (hbox y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hA:∀k,∑q,a k q≤V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs (N-k)) M
  have hA0:∀k q,0≤a k q:=fun k q=>gridMass_nonneg _ _ _
  have hθ:∀k q,‖θ k q‖=1:=fun k q=>gridDirection_unit e he _ _ _
  have hAng:(∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)≤angularGridConstant d*V:=by
    have H:=actual_global_angular_charge hv e he hs hM0 hbox' (N+1)
    have Hrev:=sum_reverse_levels (fun k=>∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q) N
    change _≤angularGridConstant d*V at H
    change (∑k∈range (N+1),∑q:LatticeIndex d M,gridMass (physicalScale s₀ (N-k)) q.1 v*
      gridAngularDefect e s₀ M (N-k) v q)≤_
    rw [Hrev]
    exact H
  constructor
  · have H:=gridReceiver_global s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab w a θ
      (forwardWeight_nonneg s₀ N) hA0 (forwardWeight_column hs hM0 N)
      (fun k hk p q=>by unfold w forwardWeight;rw [if_pos hk]) hθ
      (fun k p=>forwardGrid_vector hv e hs N k hbox' p) ν hν u hu hum
      (fun p hp hm=>actualForward_padding hs N B hbox hM p hp hm)
    change _≤historyGridConstant d τ*V
    refine H.trans ?_
    have H1:=mul_le_mul_of_nonneg_left (hA N) (mul_nonneg (by norm_num : 0≤(52:ℝ)) hK)
    have H2:=mul_le_mul_of_nonneg_left hAng (mul_nonneg (by positivity : 0≤4*(1+2/(τ/16)^2)) hK)
    have H3:=mul_le_mul_of_nonneg_left (add_le_add (hA 0) (mul_le_mul_of_nonneg_left (hA N)
      (by positivity : 0≤2/(τ/8)^2))) (mul_nonneg (by norm_num:0≤(8:ℝ)) hK)
    refine (add_le_add (add_le_add H1 H2) H3).trans_eq ?_
    unfold historyGridConstant K C
    ring
  · have hterm:∀k∈range (N+1),∀q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
          (Fintype.card I:ℝ)/(τ/16)^2*(a k q*spatialDefect (a k) (θ k) q):=by
      intro k hk q
      have hkN:k≤N:=by have H:=mem_range.mp hk;omega
      by_cases h:a k q=0
      · simp [h]
      · have hpos:0<a k q:=lt_of_le_of_ne (hA0 k q) (Ne.symm h)
        have hpad:∀x∈receiverCube (s k) q,∀i,|x i|<s k*(M:ℝ):=by
          intro x hx i
          have hs':0<s k:=forwardScale_pos hs N k
          have hsc:s₀≤s k:=by
            dsimp [s]
            rw [forwardScale_physical s₀ hkN]
            exact by
              simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=N-k) (Nat.zero_le _))
          have hsc2:s k≤s₀*(2:ℝ)^N:=by
            have H:=halvingScale_mono s (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
            simpa [s,forwardScale] using H
          have hcenter:|gridCenter (s k) q.1 i|≤s k+s₀*(B:ℝ):=by
            have H:0<gridMass (s k) q.1 v:=by dsimp [s];rw [forwardScale_physical s₀ hkN];exact hpos
            exact gridMass_centerBound hs' hbox H i
          have Htri:=abs_add_le (x i-gridCenter (s k) q.1 i) (gridCenter (s k) q.1 i)
          rw [sub_add_cancel] at Htri
          have Hx:|x i-gridCenter (s k) q.1 i|≤24*s k:=hx i
          have Hmargin:=mul_lt_mul_of_pos_left hM hs
          exact (show |x i|<s₀*(M:ℝ) by nlinarith only [Htri,Hx,hcenter,hsc,hsc2,Hmargin,hs']).trans_le
            (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg _))
        have H:=gridBadLabelSup_charge s (forwardScale_pos hs N) hτ hτmax z₀ lab a θ ν hν u hu hum k q hpad
        refine (mul_le_mul_of_nonneg_left H hpos.le).trans_eq ?_
        ring
    refine (sum_le_sum (fun k hk=>sum_le_sum (fun q _=>hterm k hk q))).trans ?_
    simp_rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hAng (by positivity :0≤(Fintype.card I:ℝ)/(τ/16)^2)).trans_eq (by ring)

end
end R17
