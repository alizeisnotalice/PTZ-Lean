import R17.ActualGridReverse
import R17.GeneralSingleScaleAllRadii

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000

/-- Mesh enlargement for arbitrary compact aperture ranges. A small
receiver ball has physical radius s, while maximizing radii are in
[s/L,2s/L]. The local partition is required only in B(a,2s). -/
theorem general_grid_reverse_mesh_bound {n:ℕ} (hd:2≤n+1) {B ρ δ L:ℝ}
    (hB:0≤B) (hρ:0<ρ) (hδ:0<δ) (hL:1≤L) (hL':6≤L) :
    ∃C:ℝ,0≤C ∧ ∀ {I:Type} [Fintype I] [Nonempty I] [DecidableEq I] (F:I→GeneralPair (n+1) B ρ δ)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k/L) (2*(physicalScale s₀ k/L)))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (2*physicalScale s₀ k),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) (physicalScale s₀ k) (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=general_singleScale_all_scales hd hB hρ hδ (R:=L) (by linarith)
    (D:=L*((n+1:ℕ):ℝ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro I _ _ _ F g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
  let r:=s/L
  have hLp:0<L:=by linarith
  have hR:0<r:=div_pos (physicalScale_pos hs k) hLp
  let f:=fun j:ConeIndex (n+1)=>fun y=>fderiv ℝ g y (coneVec e i0 j)
  have hm:∀j,Measurable (f j):=fun j=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hI:∀j,Integrable (f j) volume:=fun j=>scalar_directional_integrable hg hgc (coneVec e i0 j)
  let good:LatticeIndex (n+1) M→Bool:=goodGridLabel e i0 s g
  let σ:=fun j=>localPositiveDensity (hm j) (hI j) hs M k S good
  let β:=fun j=>localErrorPacket (hm j) (hI j) hs M k S good
  let E:∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (s*((n+1:ℕ):ℝ)):=
    fun j i=>localErrorWitness (hm j) (hI j) hs M k S good i
  have hσn:∀j x,0≤σ j x:=by
    intro j
    apply localPositive_nonneg
    intro q hq hgood
    have hθ:‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4:=by
      simpa [good,goodGridLabel] using hgood
    exact directional_residual_nonnegative hg hgc hs M hbox (e i0) (coneVec e i0 j) k q
      (coneVec_close_nonneg e i0 _ hθ j)
  have hσI:∀j,Integrable (σ j) volume:=fun j=>localPositive_integrable (hm j) (hI j) hs M k S good
  have hdec:∀j,∀x∈closedBall a (r*(L+6)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x (closedBall_subset_closedBall (by
        change r*(L+6)≤2*s
        have H:r*L=s:=div_mul_cancel₀ _ hLp.ne'
        nlinarith [mul_le_mul_of_nonneg_left hL' hR.le]) hx))
  have hD:r*(L*((n+1:ℕ):ℝ))=s*((n+1:ℕ):ℝ):=by unfold r;field_simp [hLp.ne'];ring
  let E':∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (r*(L*((n+1:ℕ):ℝ))):=
    fun j i=>⟨(E j i).integrable,(E j i).scale,(E j i).scale_pos,(E j i).scale_le,(E j i).anchor,
      (fun x hx=>by rw [hD];exact (E j i).support_diameter x hx),(E j i).zero_mass⟩
  have hcost:∀j i,errorCost (E' j i)=errorCost (E j i):=by
    intro j i
    rfl
  have H0:=H F r hR g hg hgc hLip J hJ hJn hJsub e i0 a σ β E' hσn hσI hdec
  simp_rw [hcost] at H0
  have heq:r*L=s:=div_mul_cancel₀ _ hLp.ne'
  rw [heq] at H0
  exact H0


end
end R17
