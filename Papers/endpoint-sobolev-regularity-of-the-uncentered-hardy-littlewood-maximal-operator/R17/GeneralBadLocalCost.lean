import R17.GeneralBandSchedule
import R17.GeneralGridMeshReverse
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
theorem generalDyadicBadError_local_cost (n:ℕ) (hd:2≤n+1) {B0 ρ δ L:ℝ}
    (hB0:0≤B0) (hρ:0<ρ) (hδ:0<δ) (hL:1≤L) (hL':6≤L):
    ∃C:ℝ,0 ≤ C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M N k:ℕ) (_:k≤N) (sch:GeneralBandSchedule s₀ N L)
      (_:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (e₀:X (n+1))
      {B:ℝ} (_:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
      (p:LatticeIndex (n+1) M) (_:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell (n+1)),
      let s:=forwardScale s₀ N k
      let l:=N-k
      let S:=gridNeighborhood 5 p
      (∫⁻x in closedBall (subcellCenter s p j) s,
        ENNReal.ofReal (reverseConeError (e i0) (gradient (generalDyadicG F0 sch g k) x) (generalEta (n+1))) ∂volume)≤
        ENNReal.ofReal (C*(coneLocalCharge hg hgc hs M l S e i0+∑q∈S,badGridMass s g (e i0) e₀ q)):=by
  obtain ⟨C,hC,H⟩:=general_grid_reverse_mesh_bound (n:=n) hd hB0 hρ hδ hL hL'
  let C':ℝ:=C*(2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)
  have hC':0 ≤ C':=mul_nonneg hC (by positivity)
  refine ⟨C',hC',?_⟩
  intro I0 _ _ _ F0 g hg hgc K hLip s₀ hs M N k hk sch hbox e i0 e₀ B hpad p hp j
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let G:=generalDyadicG F0 sch g k
  have hs':0<s:=forwardScale_pos hs N k
  have hLp:0<L:=by linarith
  have hd0:0<n+1:=by omega
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hpart:∀x∈closedBall c (2*physicalScale s₀ l),∑q∈S,tensorHat (physicalScale s₀ l) q.1 x=1:=by
    intro x hx
    rw [←hscale]
    apply validMesh_local_partition hs' hd0 hpad hp j x
    exact (show closedBall c (2*s)⊆closedBall c (3*s) from closedBall_subset_closedBall (by linarith only [hs'])) (by simpa only [←hscale] using hx)
  have hBand:sch.J k⊆Set.Icc (physicalScale s₀ l/L) (2*(physicalScale s₀ l/L)):=by
    rw [←hscale]
    exact sch.sub k
  have H1:=H F0 g hg hgc hLip hs M l hbox (sch.J k) (sch.compact k)
    (sch.nonempty k) hBand e i0 c S hpart
  have hGL:LipschitzWith K G:=generalFiniteBand_lipschitz F0 hρ.le hLip (sch.compact k) (sch.nonempty k)
  have hGC:HasCompactSupport G:=generalFiniteBand_compactSupport F0 hρ.le (Rmax:=2*dyadicRadius s₀ N L k) hLip.continuous hgc (sch.compact k) (sch.nonempty k)
    (by linarith [dyadicRadius_pos hs hLp N k]) (by intro r hr;exact ⟨sch.positive hs hLp k hr,sch.upper k hr⟩)
  change (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError (e i0) (gradient G x) (generalEta (n+1))) ∂volume)≤_
  rw [reverseConeError_lintegral n hGL hGC c (e i0) s _]
  apply ENNReal.ofReal_le_ofReal
  refine (by simpa only [←hscale] using H1 : (∫x in reverseConeSet G c (e i0) s (generalEta (n+1)),
    ‖gradient G x‖ ∂volume)≤C*directionalErrorCost hg hgc hs M l S e i0).trans ?_
  have H2:=directionalErrorCost_bound hg hgc hs M l S e i0 hbox
  rw [goodLabel_badMass_eq _ g e i0 e₀ S] at H2
  let D:=coneLocalCharge hg hgc hs M l S e i0
  let A':ℝ:=∑q∈S,badGridMass s g (e i0) e₀ q
  have hD:0 ≤ D:=coneLocalCharge_nonneg hg hgc hs M l S e i0
  have hA':0 ≤ A':=sum_nonneg fun q _=>badGridMass_nonneg _ _ _ _ _
  have h2:directionalErrorCost hg hgc hs M l S e i0≤2*(Fintype.card (ConeIndex (n+1)):ℝ)*A'+D:=by
    simpa [D,A',hscale,coneLocalCharge,directionalLocalCharge] using H2
  refine (mul_le_mul_of_nonneg_left h2 hC).trans ?_
  change _≤C'*(D+A')
  unfold C'
  calc
    _≤C*((2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)*(D+A')):=mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg hD (show 0≤2*(Fintype.card (ConeIndex (n+1)):ℝ) by positivity)]) hC
    _=_:=by ring

end
end R17
