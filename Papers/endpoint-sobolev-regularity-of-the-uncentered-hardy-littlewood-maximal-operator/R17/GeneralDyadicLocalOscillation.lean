import R17.GeneralBandSchedule
import R17.GeneralGridOscillation
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d M N:ℕ} [Nonempty (Fin d)] {s₀ L B0 ρ δ:ℝ}
variable {I0:Type*} [Fintype I0] [Nonempty I0] [DecidableEq I0]
def generalDyadicOscillationDensity (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (g:X d→ℝ) (k:ℕ) (x:X d):ℝ:=
  ‖gradient (dyadicH s₀ N g k) x‖+
    finerDiameter (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k x/(forwardScale s₀ N k)

lemma generalDyadicOscillationDensity_nonneg (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hs:0<s₀) (g:X d→ℝ) (k:ℕ) (x:X d):
    0 ≤ generalDyadicOscillationDensity F0 sch g k x:=
  add_nonneg (norm_nonneg _) (div_nonneg (finerDiameter_nonneg _ _ _ _ _ _) (forwardScale_pos hs N k).le)

lemma generalDyadicOscillationDensity_measurable (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hρ:0≤ρ) {g:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K g) (hgc:HasCompactSupport g) (k:ℕ):
    Measurable (generalDyadicOscillationDensity F0 sch g k):=by
  unfold generalDyadicOscillationDensity
  apply Measurable.add
  · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  · apply Measurable.div_const
    exact finerDiameter_measurable _ _ _ _ _
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hG (sch.compact l) (sch.nonempty l)).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hG hgc).continuous.measurable)
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hG isCompact_singleton (singleton_nonempty _)).continuous.measurable)

/-- All finer actual sampled balls and bump supports stay inside the
same physical padded receiver envelope. -/
lemma generalDyadicOscillationDensity_support (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hs:0<s₀) (hLp:0<L)
    (hL:6≤L) (hρ:0≤ρ) {g:X d→ℝ} (hg:Continuous g) {B:ℝ} (hS:Function.support g⊆coordinateBox d B)
    (k:ℕ):
    Function.support (generalDyadicOscillationDensity F0 sch g k)⊆coordinateBox d (B+forwardScale s₀ N k):=by
  intro x hx
  by_contra hbad
  have hH:gradient (dyadicH s₀ N g k) x=0:=by
    by_contra hn
    exact hbad (coordinateBox_bound_gradient (bumpAverage_coordinate_support
      (r:=forwardScale s₀ N k) (s:=forwardScale s₀ N k) hS (forwardScale_pos hs N k).le le_rfl) hn)
  have hD:finerDiameter (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k x=0:=by
    apply finerDiameter_eq_zero
    intro l hkl hlN
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) hkl
    have H:∀r∈sch.J l,0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      refine ⟨sch.positive hs hLp l hr,(sch.upper l hr).trans ?_⟩
      change 2*(forwardScale s₀ N l/L)≤2*forwardScale s₀ N k/L
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    have H':∀r∈({sch.w l}:Set ℝ),0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      apply H
      exact sch.current l
    refine ⟨?_,?_,?_⟩
    · apply not_not.mp
      intro hn
      exact hbad (generalFiniteBand_coordinate_support F0 hρ hg hS hLp hL (forwardScale_pos hs N k) (sch.compact l)
        (sch.nonempty l) H hn)
    · apply not_not.mp
      intro hn
      exact hbad (bumpAverage_coordinate_support hS (forwardScale_pos hs N l).le hm hn)
    · apply not_not.mp
      intro hn
      exact hbad (generalFiniteBand_coordinate_support F0 hρ hg hS hLp hL (forwardScale_pos hs N k) isCompact_singleton
        (singleton_nonempty _) H' hn)
  exact hx (by simp [generalDyadicOscillationDensity,hH,hD])

def generalLocalOscillationRealConstant (d:ℕ) (B0:ℝ):ℝ:=
  actualBumpCostConstant d+(generalGridOscillationConstant d B0 6).toReal

lemma generalLocalOscillationRealConstant_nonneg (d:ℕ) (B0:ℝ):
    0 ≤ generalLocalOscillationRealConstant d B0:=add_nonneg (actualBumpCostConstant_nonneg d) ENNReal.toReal_nonneg

/-- Complete actual source (5.5), both gradient H and oscillation v,
on every valid physical mesh subcell, uniformly over the aperture. -/
theorem generalDyadicOscillation_local_cost (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hB0:0≤B0) (hs:0<s₀) (hLp:0<L)
    (hL:6≤L) (hρ:0≤ρ) (hd:0<d) (k:ℕ) (hk:k≤N)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ)) {B:ℝ}
    (hpad:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell d):
    let s:=forwardScale s₀ N k
    let l:=N-k
    let S:=gridNeighborhood 5 p
    (∫⁻x in closedBall (subcellCenter s p j) s,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x) ∂volume)≤
       ENNReal.ofReal (generalLocalOscillationRealConstant d B0*
         (coordinateLocalCharge hg hgc hs M l S+(d:ℝ)*∑q∈S,forwardMass s₀ N (gradient g) k q)):=by
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let Q:=closedBall c s
  let U:=closedBall c (3*s)
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hs':0<s:=forwardScale_pos hs N k
  have hpart:∀x∈U,∑q∈S,tensorHat s q.1 x=1:=validMesh_local_partition hs' hd hpad hp j
  have hball:∀x∈Q,ball x s⊆U:=by
    intro x hx z hz
    have H:=dist_triangle z x c
    change dist x c≤s at hx
    change dist z x<s at hz
    change dist z c≤3*s
    linarith
  have hcenter:∀q∈S,∀i,|gridCenter s q.1 i-c i|≤6*s:=fun q hq=>validMesh_neighborhood_center hs' hd hq j
  let D:=coordinateLocalCharge hg hgc hs M l S
  let m:=∑q∈S,forwardMass s₀ N (gradient g) k q
  have hD:0≤D:=coordinateLocalCharge_nonneg hg hgc hs M l S
  have hm:0 ≤ m:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have H1:=grid_bump_gradient_L1 hg hgc hs M l S hbox (Q:=Q) (U:=U)
      measurableSet_closedBall (by simpa only [←hscale] using hpart) (by simpa only [←hscale] using hball)
  have H1':(∫⁻x in Q,ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(D+(d:ℝ)*m)):=by
    rw [dyadicH,forwardScale_physical s₀ hk]
    simpa [D,m,forwardMass,l,add_comm] using H1
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let F:=finerSample (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k
  have hFm:∀i,Measurable (F i):=finerSample_measurable _ _ _ _ _
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hLip (sch.compact l) (sch.nonempty l)).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hLip hgc).continuous.measurable)
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hLip isCompact_singleton (singleton_nonempty _)).continuous.measurable)
  have hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0<r ∧ r≤2*physicalScale s₀ l/L) ∧ F i=generalFiniteBand F0 g J) ∨
      (∃r:ℝ,0<r ∧ r≤physicalScale s₀ l ∧ F i=bumpAverage r g):=by
    intro i
    let t:=k+i.1.val
    have ht:k≤t:=by dsimp [t];omega
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) ht
    have H:∀r∈sch.J t,0<r∧r≤2*physicalScale s₀ l/L:=by
      intro r hr
      refine ⟨sch.positive hs hLp t hr,(sch.upper t hr).trans ?_⟩
      change 2*(forwardScale s₀ N t/L)≤2*physicalScale s₀ l/L
      rw [←hscale]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    unfold F finerSample
    split_ifs with h0 h1
    · left
      exact ⟨_,sch.compact t,sch.nonempty t,H,rfl⟩
    · right
      exact ⟨_,forwardScale_pos hs N t,hm.trans_eq hscale,rfl⟩
    · left
      refine ⟨_,isCompact_singleton,singleton_nonempty _,?_,rfl⟩
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact H _ (sch.current t)
  have HO:=generalGrid_localOscillation F0 hB0 hρ hg hgc hs M l S hbox c (H:=6) (by norm_num) hd hLp hL
    (by simpa only [←hscale] using hcenter) (by simpa only [←hscale] using hpart) F hFm hFam
  have hd1:1≤d:=hd
  have hCfinite:=generalGridOscillationConstant_finite (A:=B0) d hd1 B0 6
  have hcost:=coordinatePacketCost_bound hg hgc hs M l S hbox
  have H2:(∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
      ENNReal.ofReal ((generalGridOscillationConstant d B0 6).toReal*(D+(d:ℝ)*m)):=by
    refine (by simpa only [←hscale] using HO :
      (∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
        generalGridOscillationConstant d B0 6*ENNReal.ofReal (coordinatePacketCost hg hgc hs M l S)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCfinite.ne]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by simpa [D,m,forwardMass,add_comm] using hcost)) _
  change (∫⁻x in Q,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x) ∂volume)≤_
  have he:∀x,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x)=
      ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖+ENNReal.ofReal (finiteSampleDiameter F x/s):=by
    intro x
    unfold generalDyadicOscillationDensity
    exact ENNReal.ofReal_add (norm_nonneg _) (div_nonneg (finiteSampleDiameter_nonneg F x) hs'.le)
  simp_rw [he]
  have hA:Measurable (fun x=>ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖):=
    ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ (dyadicH s₀ N g k))).norm.ennreal_ofReal
  rw [lintegral_add_left hA]
  refine (add_le_add H1' H2).trans_eq ?_
  rw [←ENNReal.ofReal_add (mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm)))
    (mul_nonneg ENNReal.toReal_nonneg (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm))),←add_mul]
  rfl

end
end R17
