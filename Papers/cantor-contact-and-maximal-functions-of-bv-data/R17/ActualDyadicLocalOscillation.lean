import R17.DyadicSamples
import R17.ActualLocalCosts
import R17.ActualSpatialWeights

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma finerSample_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    ∀i,Measurable (finerSample G H W N k i):=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerSample_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Integrable (G l) volume) (hH:∀l,Integrable (H l) volume) (hW:∀l,Integrable (W l) volume):
    ∀i,Integrable (finerSample G H W N k i) volume:=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerDiameter_empty (G H W:ℕ→X d→ℝ) {N k:ℕ} (hk:N<k):
    finerDiameter G H W N k=0:=by
  have he:N+1-k=0:=by omega
  unfold finerDiameter finiteSampleDiameter
  funext x
  letI:IsEmpty (Fin (N+1-k)):=⟨fun i=>by have H:=i.isLt;omega⟩
  rw [Set.range_eq_empty]
  simp

lemma finerDiameter_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    Measurable (finerDiameter G H W N k):=by
  by_cases hk:k≤N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact sampleDiameter_measurable (finerSample_measurable G H W N k hG hH hW)
  · rw [finerDiameter_empty G H W (by omega)]
    exact measurable_const

lemma finerDiameter_nonneg (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d):
    0 ≤ finerDiameter G H W N k x:=by
  by_cases hk:k≤N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_nonneg _ x
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

lemma finerDiameter_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l))
    (hGi:∀l,Integrable (G l) volume) (hHi:∀l,Integrable (H l) volume) (hWi:∀l,Integrable (W l) volume):
    Integrable (finerDiameter G H W N k) volume:=by
  by_cases hk:k≤N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_integrable (finerSample_measurable G H W N k hG hH hW)
      (finerSample_integrable G H W N k hGi hHi hWi)
  · rw [finerDiameter_empty G H W (by omega)]
    exact integrable_zero _ _ _

/-- If every actual finer sample is zero at x the diameter is exactly
zero, not merely an upper bound involving the number of samples. -/
lemma finerDiameter_eq_zero (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d)
    (h:∀l,k≤l→l≤N→G l x=0∧H l x=0∧W l x=0):
    finerDiameter G H W N k x=0:=by
  by_cases hk:k≤N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    apply le_antisymm _ (finerDiameter_nonneg _ _ _ _ _ _)
    refine (finiteSampleDiameter_le (c:=0) (M:=0) (x:=x) ?_).trans_eq (by norm_num)
    intro i
    have hi:k+i.1.val≤N:=by have H:=i.1.isLt;omega
    have H:=h (k+i.1.val) (by omega) hi
    unfold finerSample
    split_ifs <;> simp_all
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

def dyadicOscillationDensity (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):ℝ:=
  ‖gradient (dyadicH s₀ N g k) x‖+
    finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x/(forwardScale s₀ N k)

lemma dyadicOscillationDensity_nonneg {s₀:ℝ} (hs:0<s₀) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):
    0 ≤ dyadicOscillationDensity s₀ N L α g k x:=
  add_nonneg (norm_nonneg _) (div_nonneg (finerDiameter_nonneg _ _ _ _ _ _) (forwardScale_pos hs N k).le)

lemma dyadicOscillationDensity_measurable {s₀ L α:ℝ} (hs:0<s₀) (hLp:0<L) (hα:0≤α)
    (N:ℕ) {g:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K g) (hgc:HasCompactSupport g) (k:ℕ):
    Measurable (dyadicOscillationDensity s₀ N L α g k):=by
  unfold dyadicOscillationDensity
  apply Measurable.add
  · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  · apply Measurable.div_const
    exact finerDiameter_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hG isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hG hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hG isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)

/-- All finer actual sampled balls and bump supports stay inside the
same physical padded receiver envelope. -/
lemma dyadicOscillationDensity_support {s₀ L A α:ℝ} (hs:0<s₀) (hLp:0<L)
    (hL:2*A+4≤L) (hα:0≤α) (ha:α≤A)
    (N:ℕ) {g:X d→ℝ} (hg:Continuous g) {B:ℝ} (hS:Function.support g⊆coordinateBox d B)
    (k:ℕ):
    Function.support (dyadicOscillationDensity s₀ N L α g k)⊆coordinateBox d (B+forwardScale s₀ N k):=by
  intro x hx
  by_contra hbad
  have hH:gradient (dyadicH s₀ N g k) x=0:=by
    by_contra hn
    exact hbad (coordinateBox_bound_gradient (bumpAverage_coordinate_support
      (r:=forwardScale s₀ N k) (s:=forwardScale s₀ N k) hS (forwardScale_pos hs N k).le le_rfl) hn)
  have hD:finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x=0:=by
    apply finerDiameter_eq_zero
    intro l hkl hlN
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) hkl
    have H:∀r∈dyadicBand s₀ N L l,0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N l).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N l/L)≤2*forwardScale s₀ N k/L
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    have H':∀r∈({2*dyadicRadius s₀ N L l}:Set ℝ),0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      apply H
      exact ⟨by linarith [dyadicRadius_pos hs hLp N l],le_rfl⟩
    refine ⟨?_,?_,?_⟩
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_Icc
        (dyadicBand_nonempty hs hLp N l) H hn)
    · apply not_not.mp
      intro hn
      exact hbad (bumpAverage_coordinate_support hS (forwardScale_pos hs N l).le hm hn)
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_singleton
        (singleton_nonempty _) H' hn)
  exact hx (by simp [dyadicOscillationDensity,hH,hD])

def localOscillationRealConstant (d:ℕ) (A:ℝ):ℝ:=
  actualBumpCostConstant d+(gridOscillationConstant d A 6).toReal

lemma localOscillationRealConstant_nonneg (d:ℕ) (A:ℝ):
    0 ≤ localOscillationRealConstant d A:=add_nonneg (actualBumpCostConstant_nonneg d) ENNReal.toReal_nonneg

/-- Complete actual source (5.5), both gradient H and oscillation v,
on every valid physical mesh subcell, uniformly over the aperture. -/
theorem dyadicOscillation_local_cost {s₀ L A α:ℝ} (hs:0<s₀) (hLp:0<L)
    (hL:2*A+4≤L) (hα:0≤α) (ha:α≤A) (hd:0<d) (N k:ℕ) (hk:k≤N)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ)) {B:ℝ}
    (hpad:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell d):
    let s:=forwardScale s₀ N k
    let l:=N-k
    let S:=gridNeighborhood 5 p
    (∫⁻x in closedBall (subcellCenter s p j) s,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
       ENNReal.ofReal (localOscillationRealConstant d A*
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
  let F:=finerSample (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k
  have hFm:∀i,Measurable (F i):=finerSample_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hLip hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hLip isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)
  have hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0<r ∧ r≤2*physicalScale s₀ l/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0<r ∧ r≤physicalScale s₀ l ∧ F i=bumpAverage r g):=by
    intro i
    let t:=k+i.1.val
    have ht:k≤t:=by dsimp [t];omega
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) ht
    have H:∀r∈dyadicBand s₀ N L t,0<r∧r≤2*physicalScale s₀ l/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N t).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N t/L)≤2*physicalScale s₀ l/L
      rw [←hscale]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    unfold F finerSample
    split_ifs with h0 h1
    · left
      exact ⟨_,isCompact_Icc,dyadicBand_nonempty hs hLp N t,H,rfl⟩
    · right
      exact ⟨_,forwardScale_pos hs N t,hm.trans_eq hscale,rfl⟩
    · left
      refine ⟨_,isCompact_singleton,singleton_nonempty _,?_,rfl⟩
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact H _ ⟨by linarith [dyadicRadius_pos hs hLp N t],le_rfl⟩
  have HO:=actualGrid_localOscillation hg hgc hs M l S hbox c (H:=6) (by norm_num) hd hα ha hLp hL
    (by simpa only [←hscale] using hcenter) (by simpa only [←hscale] using hpart) F hFm hFam
  have hd1:1≤d:=hd
  have hCfinite:=gridOscillationConstant_finite d hd1 A 6
  have hcost:=coordinatePacketCost_bound hg hgc hs M l S hbox
  have H2:(∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
      ENNReal.ofReal ((gridOscillationConstant d A 6).toReal*(D+(d:ℝ)*m)):=by
    refine (by simpa only [←hscale] using HO :
      (∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
        gridOscillationConstant d A 6*ENNReal.ofReal (coordinatePacketCost hg hgc hs M l S)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCfinite.ne]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by simpa [D,m,forwardMass,add_comm] using hcost)) _
  change (∫⁻x in Q,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤_
  have he:∀x,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x)=
      ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖+ENNReal.ofReal (finiteSampleDiameter F x/s):=by
    intro x
    unfold dyadicOscillationDensity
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
