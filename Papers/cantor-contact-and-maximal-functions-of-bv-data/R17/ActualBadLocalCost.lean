import R17.ActualDyadicLocalOscillation
import R17.HistoryIBPReceiver

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma reverseConeError_measurable (G:X d→ℝ) (n:X d) (γ:ℝ):
    Measurable (fun x=>reverseConeError n (gradient G x) γ):=by
  have hm:Measurable (gradient G):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ G)
  unfold reverseConeError
  exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const

lemma reverseConeError_support {G:X d→ℝ} {n:X d} {γ R:ℝ}
    (hS:Function.support G⊆coordinateBox d R):
    Function.support (fun x=>reverseConeError n (gradient G x) γ)⊆coordinateBox d R:=by
  intro x hx
  apply coordinateBox_bound_gradient hS
  intro H
  exact hx (by simp [reverseConeError,H])

def coneLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):ℝ:=
  ∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec e i0 j) hs M k S

lemma coneLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):
    0 ≤ coneLocalCharge hg hgc hs M k S e i0:=
  sum_nonneg fun j _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

def badGridMass (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):ℝ:=
  if 1/4<‖n-gridDirection e₀ s q.1 (gradient g)‖ then gridMass s q.1 (gradient g) else 0

lemma badGridMass_nonneg (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):
    0 ≤ badGridMass s g n e₀ q:=by
  unfold badGridMass
  split_ifs <;> first | exact gridMass_nonneg _ _ _ | exact le_rfl

/-- Changing the direction used at zero vector mass cannot artificially
charge a bad cell. At nonzero mass both actual direction definitions
coincide; this is the exact receiver for the global angular budget. -/
lemma goodLabel_badMass_eq (s:ℝ) (g:X d→ℝ) (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (e₀:X d) (S:Finset (LatticeIndex d M)):
    (∑q∈S.filter (fun q=>goodGridLabel e i0 s g q=false),gridMass s q.1 (gradient g))=
      ∑q∈S,badGridMass s g (e i0) e₀ q:=by
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  unfold goodGridLabel badGridMass
  by_cases h:gridMass s q.1 (gradient g)=0
  · simp [h]
  · have he:gridDirection (e i0) s q.1 (gradient g)=gridDirection e₀ s q.1 (gradient g):=by simp [gridDirection,h]
    rw [he,norm_sub_rev]
    by_cases hu:‖e i0-gridDirection e₀ s q.1 (gradient g)‖≤1/4
    · simp [hu,not_lt_of_ge hu]
    · have HH:1/4<‖e i0-gridDirection e₀ s q.1 (gradient g)‖:=lt_of_not_ge hu
      simp [hu,HH]

lemma reverseConeError_lintegral (n:ℕ) {G:X (n+1)→ℝ} {K:ℝ≥0}
    (hG:LipschitzWith K G) (hGC:HasCompactSupport G) (c w:X (n+1)) (s γ:ℝ):
    (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError w (gradient G x) γ) ∂volume)=
      ENNReal.ofReal (∫x in reverseConeSet G c w s γ,‖gradient G x‖ ∂volume):=by
  let Q:=closedBall c s
  let E:=reverseConeSet G c w s γ
  have hE:MeasurableSet E:=reverseConeSet_measurable G c w s γ
  have hQ:MeasurableSet Q:=measurableSet_closedBall
  rw [←lintegral_indicator hQ,ofReal_integral_eq_lintegral_ofReal
      ((lipschitz_compact_gradient_norm_integrable hG hGC).integrableOn)
      (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈Q
  · rw [indicator_of_mem hx]
    by_cases h:@inner ℝ _ _ w (gradient G x)≤γ*‖gradient G x‖
    · have hx':x∈E:=⟨hx,h⟩
      rw [indicator_of_mem hx',reverseConeError,if_pos h]
    · have hx':x∉E:=fun H=>h H.2
      rw [indicator_of_notMem hx',reverseConeError,if_neg h,ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x∉E from fun H=>hx H.1)]

/-- Complete actual source cone-error local charge. All possible
input directions are literal finite cone vectors, and zero-mass
directions are removed exactly rather than compared by an arbitrary
fallback normalization. -/
theorem dyadicBadError_local_cost (n:ℕ) (hd:2≤n+1) {amin A L:ℝ}
    (hamin:0<amin) (hA:amin≤A) (hL:1≤L) (hL':2*A+4≤L):
    ∃C:ℝ,0 ≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤A)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M N k:ℕ) (_:k≤N)
      (_:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (e₀:X (n+1))
      {B:ℝ} (_:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
      (p:LatticeIndex (n+1) M) (_:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell (n+1)),
      let s:=forwardScale s₀ N k
      let l:=N-k
      let S:=gridNeighborhood 5 p
      (∫⁻x in closedBall (subcellCenter s p j) s,
        ENNReal.ofReal (reverseConeError (e i0) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma (n+1))) ∂volume)≤
        ENNReal.ofReal (C*(coneLocalCharge hg hgc hs M l S e i0+∑q∈S,badGridMass s g (e i0) e₀ q)):=by
  obtain ⟨C,hC,H⟩:=grid_reverse_mesh_bound (n:=n) hd hamin hA hL hL'
  let C':ℝ:=C*(2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)
  have hC':0 ≤ C':=mul_nonneg hC (by positivity)
  refine ⟨C',hC',?_⟩
  intro α hamin' hαA g hg hgc K hLip s₀ hs M N k hk hbox e i0 e₀ B hpad p hp j
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let G:=dyadicG s₀ N L α g k
  have hs':0<s:=forwardScale_pos hs N k
  have hLp:0<L:=by linarith
  have hα:0 ≤ α:=hamin.le.trans hamin'
  have hd0:0<n+1:=by omega
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hpart:∀x∈closedBall c (2*physicalScale s₀ l),∑q∈S,tensorHat (physicalScale s₀ l) q.1 x=1:=by
    intro x hx
    rw [←hscale]
    apply validMesh_local_partition hs' hd0 hpad hp j x
    exact (show closedBall c (2*s)⊆closedBall c (3*s) from closedBall_subset_closedBall (by linarith only [hs'])) (by simpa only [←hscale] using hx)
  have hBand:dyadicBand s₀ N L k⊆Set.Icc (physicalScale s₀ l/L) (2*(physicalScale s₀ l/L)):=by
    rw [←hscale]
    exact subset_rfl
  have H1:=H α hamin' hαA g hg hgc hLip hs M l hbox (dyadicBand s₀ N L k) isCompact_Icc
    (dyadicBand_nonempty hs hLp N k) hBand e i0 c S hpart
  have hGL:LipschitzWith K G:=signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hGC:HasCompactSupport G:=signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hLip.continuous hgc (dyadicBand_nonempty hs hLp N k) hα
    (by linarith [dyadicRadius_pos hs hLp N k]) (by intro r hr;exact ⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  change (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError (e i0) (gradient G x) (apertureConeGamma (n+1))) ∂volume)≤_
  rw [reverseConeError_lintegral n hGL hGC c (e i0) s _]
  apply ENNReal.ofReal_le_ofReal
  refine (by simpa only [←hscale] using H1 : (∫x in reverseConeSet G c (e i0) s (apertureConeGamma (n+1)),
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
