import R17.GeneralBadLocalCost
import R17.GeneralDyadicSpatialBudget

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2800000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Complete actual source (5.6), uniform in all grid sizes and
levels. The finite direction-family cardinality is fixed before g. -/
theorem generalDyadicBadBudget (n:ℕ) (hd:2≤n+1) {B0 ρ δ L:ℝ}
    (hB0:0≤B0) (hρ:0<ρ) (hδ:0<δ) (hL:1≤L) (hL':6≤L)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40):
    ∃Cbad:ℝ,0 ≤ Cbad ∧ ∀{I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M N B:ℕ) (sch:GeneralBandSchedule s₀ N L) (_:Function.support g⊆coordinateBox (n+1) (s₀*(B:ℝ)))
      (_:(B:ℝ)+30*(2:ℝ)^N<M)
      (e₀:X (n+1)) (_:‖e₀‖=1) (z₀:LatticeIndex (n+1) M)
      (lab:I→X (n+1)) (u:I→ℝ) (_:∀i,0≤u i) (_:∑i,u i=1)
      (ν:ℕ→LatticeIndex (n+1) M→I)
      (_:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
        (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16)
      (e:I→OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (_:∀i,e i i0=lab i),
      let s:=forwardScale s₀ N
      let a:=forwardMass (M:=M) s₀ N (gradient g)
      let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
      let Θ:=fun k=>preferredDirection (a k) (θ k)
      (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
        (gridLabelMarginal s τ z₀ lab Θ ν u k i x*
         reverseConeError (lab i) (gradient (generalDyadicG F0 sch g k) x) (generalEta (n+1))) ∂volume)≤
         ENNReal.ofReal (Cbad*(∫x,‖gradient g x‖ ∂volume)):=by
  obtain ⟨C,hC,H⟩:=generalDyadicBadError_local_cost n hd hB0 hρ hδ hL hL'
  let d:=n+1
  let Cd:ℝ:=4*(11:ℝ)^d*(2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ))
  let Ca:ℝ:=(Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d
  let Cbad:=C*((d+1)^d:ℕ)*(Cd+(11^d:ℕ)*Ca)
  have hCd:0 ≤ Cd:=by unfold Cd;positivity
  have hCa:0 ≤ Ca:=mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (angularGridConstant_nonneg d)
  have hCbad:0 ≤ Cbad:=mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (add_nonneg hCd (mul_nonneg (Nat.cast_nonneg _) hCa))
  refine ⟨Cbad,hCbad,?_⟩
  intro I0 _ _ _ F0 g hg hgc K hLip s₀ hs M N B sch hS hM e₀ he₀ z₀ lab u hu hum ν hν e i0 he
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun (i:I) k q=>gridBadLabelSup s τ z₀ lab Θ ν u k q i
  let D:=fun (i:I) k (p:LatticeIndex d M)=>coneLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p) (e i) i0
  let A':=fun (i:I) k (q:LatticeIndex d M)=>badGridMass (s k) g (lab i) e₀ q
  let V:=∫x,‖gradient g x‖ ∂volume
  let E:=fun (i:I) k (x:X d)=>reverseConeError (lab i) (gradient (generalDyadicG F0 sch g k) x) (generalEta d)
  let W:=fun (i:I) k=>gridLabelMarginal s τ z₀ lab Θ ν u k i
  have hd0:0<d:=by dsimp [d];omega
  have hLp:0<L:=by linarith
  have hD:∀i k p,0 ≤ D i k p:=fun i k p=>coneLocalCharge_nonneg hg hgc hs M (N-k) _ (e i) i0
  have hA':∀i k q,0 ≤ A' i k q:=fun i k q=>badGridMass_nonneg _ _ _ _ _
  have hψ:∀i k q,0 ≤ ψ i k q:=by
    intro i k q
    let x:=gridCenter (s k) q.1
    have hx:x∈receiverCube (s k) q:=by intro j;change |x j-gridCenter (s k) q.1 j|≤24*s k;simp only [x,sub_self,abs_zero];exact mul_nonneg (by norm_num) (forwardScale_pos hs N k).le
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1.trans
      (gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i hx)
  have hM0:0<M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤N,s₀*(B:ℝ)+8*s k<s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤N,s₀*(B:ℝ)+4*s k<s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have hEs:∀i k,Function.support (E i k)⊆coordinateBox d (s₀*(B:ℝ)+s k):=by
    intro i k
    apply reverseConeError_support
    exact generalFiniteBand_coordinate_support F0 hρ.le hg.continuous hS hLp hL' (forwardScale_pos hs N k)
      (sch.compact k) (sch.nonempty k)
      (fun r hr=>⟨sch.positive hs hLp k hr,(sch.upper k hr).trans_eq (by unfold dyadicRadius;ring)⟩)
  have Hloc:∀i:I,(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*((∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q))) :=by
    intro i
    have HH:=realWeightedLevelSum s (forwardScale_pos hs N) hd0 N hpad' (E i) (W i)
      (fun k=>reverseConeError_measurable _ _ _) (fun k=>gridLabelMarginal_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u k i)
      (fun k x=>reverseConeError_nonneg _ _ _) (fun k x=>(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1)
      (fun k _=>hEs i k) (C:=C) (R:=1) hC zero_le_one (D i) (A' i) (ψ i) (hD i) (hA' i) (hψ i)
      (by
        intro k hk p hp j
        have Hloc:=H F0 hg hgc hLip hs M N k hk sch hbox (e i) i0 e₀ (hpad k hk) p hp j
        simpa only [he i] using Hloc)
      (by
        intro k hk p hp j
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact ⟨(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).2,
          fun q hq=>gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i (validMesh_receiverCube (forwardScale_pos hs N k) hd0 hq j hx)⟩)
    simpa only [one_mul] using HH
  have HDtot:(∑i:I,∑k∈range (N+1),∑p,D i k p)≤Cd*V:=by
    unfold D coneLocalCharge
    have Hrev:∀i:I,(∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M (N-k) (gridNeighborhood 5 p))=
        ∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
          directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p):=fun i=>
      sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p)) N
    refine (le_of_eq (sum_congr rfl (fun i _=>Hrev i))).trans ?_
    have Hsum:(∑i:I,∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
      directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p))=
      ∑k∈range (N+1),∑p:LatticeIndex d M,∑ij:I×ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e ij.1) i0 ij.2) hs M k (gridNeighborhood 5 p):=by
      rw [sum_comm]
      apply sum_congr rfl;intro k _
      rw [sum_comm]
      apply sum_congr rfl;intro p _
      rw [Fintype.sum_prod_type]
    rw [Hsum]
    have Htot:=actualLocalCharge_total hg hgc hs M hM0 N 5 (fun ij:I×ConeIndex d=>coneVec (e ij.1) i0 ij.2)
    refine Htot.trans ?_
    have Hv:(∑ij:I×ConeIndex d,‖coneVec (e ij.1) i0 ij.2‖)≤2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ):=by
      calc
        _≤∑ij:I×ConeIndex d,(2:ℝ):=sum_le_sum fun ij _=>coneVec_norm_le_two _ _ _
        _=_:=by rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul];ring
    have H3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hv (show 0≤(4:ℝ)*(2*5+1)^d by positivity))
      (show 0 ≤ V from integral_nonneg fun _=>norm_nonneg _)
    norm_num [V,Cd,d] at H3 ⊢
    exact H3
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have HAtot:(∑i:I,∑k∈range (N+1),∑q,ψ i k q*A' i k q)≤Ca*V:=by
    rw [sum_comm]
    have Hsum:∀k∈range (N+1),(∑i:I,∑q,ψ i k q*A' i k q)=
        ∑q,a k q*(∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),ψ i k q):=by
      intro k hk
      have hk':k≤N:=by have H:=mem_range.mp hk;omega
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have H:∀i,ψ i k q*A' i k q=if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=by
        intro i
        unfold A' badGridMass a θ forwardMass forwardDirection s
        rw [forwardScale_physical s₀ hk']
        split_ifs <;> simp [mul_comm]
      calc
        _=∑i:I,if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=sum_congr rfl (fun i _=>H i)
        _=∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),a k q*ψ i k q:=by rw [sum_filter]
        _=_:=by rw [←mul_sum]
    rw [sum_congr rfl Hsum]
    exact Hforward.2
  change (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤_
  rw [sum_comm]
  refine (sum_le_sum fun i _=>Hloc i).trans ?_
  have hInner:∀i,0 ≤ (∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q):=fun i=>
    add_nonneg (sum_nonneg fun k _=>sum_nonneg fun p _=>hD i k p)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ i k q) (hA' i k q)))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (hInner i)),←mul_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [sum_add_distrib,←mul_sum]
  have HH:=add_le_add HDtot (mul_le_mul_of_nonneg_left HAtot (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left HH (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold Cbad
  ring

end
end R17
