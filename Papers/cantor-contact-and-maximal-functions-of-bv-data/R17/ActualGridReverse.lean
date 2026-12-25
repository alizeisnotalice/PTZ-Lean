import R17.GridPacketWitness
import R17.SingleScaleAllRadii

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma near_direction_inner_nonneg {v n θ:X d} (hv:‖v‖≤2)
    (hn:1≤@inner ℝ _ _ v n) (hθ:‖θ-n‖≤1/4):
    0≤@inner ℝ _ _ v θ := by
  have H:=abs_real_inner_le_norm v (θ-n)
  rw [inner_sub_right] at H
  have H': ‖v‖*‖θ-n‖≤(2:ℝ)*(1/4):=mul_le_mul hv hθ (norm_nonneg _) (by norm_num)
  linarith [(abs_le.mp (H.trans H')).1]

theorem coneVec_close_nonneg (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (θ:X d) (hθ:‖θ-e i0‖≤1/4) (j:ConeIndex d):
    0≤@inner ℝ _ _ (coneVec e i0 j) θ := by
  have hself:@inner ℝ _ _ (e i0) (e i0)=1:=by
    rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one];norm_num
  cases j with
  | none =>
    apply near_direction_inner_nonneg _ _ hθ
    · simp [coneVec,e.orthonormal.norm_eq_one]
    · simp [coneVec,hself]
  | some j =>
    rcases j with ⟨i,b⟩
    cases b
    · by_cases h:i=i0
      · subst i
        simp [coneVec]
      · have hinner:=e.orthonormal.inner_eq_zero h
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,Bool.false_eq_true,if_false]
          exact (norm_sub_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_sub_left,hself,hinner]
    · by_cases h:i=i0
      · subst i
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,if_true]
          exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_add_left,hself] <;> norm_num
      · have hinner:=e.orthonormal.inner_eq_zero h
        apply near_direction_inner_nonneg _ _ hθ
        · simp only [coneVec,if_true]
          exact (norm_add_le _ _).trans_eq (by simp [e.orthonormal.norm_eq_one];norm_num)
        · simp [coneVec,inner_add_left,hself,hinner]

def goodGridLabel (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (s:ℝ) {M:ℕ}
    (g:X d→ℝ) (q:LatticeIndex d M):Bool :=
  decide (‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4)

def directionalErrorCost {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):ℝ :=
  ∑j:ConeIndex d,∑i:GridPacketIndex d M k,
    errorCost (localErrorWitness
      (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
        Measurable (fun y=>fderiv ℝ g y (coneVec e i0 j)))
      (scalar_directional_integrable hg hgc (coneVec e i0 j)) hs M k S
      (goodGridLabel e i0 (physicalScale s₀ k) g) i)

/-- The source local reverse-gradient lemma is now applied to the actual
finite grid derivative decomposition, with the good-cell sign obtained
from the genuine vector direction. The only remaining geometric input
is the local hat partition on the necessary receiver ball. -/
theorem grid_reverse_bound {n:ℕ} (hd:2≤n+1) {amin A R:ℝ}
    (hamin:0<amin) (hA:amin≤A) (hR:0≤R) :
    ∃C:ℝ,0≤C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤A)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k) (2*physicalScale s₀ k))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (physicalScale s₀ k*(R+2*A+4)),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) (physicalScale s₀ k*R) (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=actual_singleScale_reverse_all_scales hd hamin hA hR
    (D:=(n+1:ℕ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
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
  have hdec:∀j,∀x∈closedBall a (s*(R+2*A+4)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x hx)
  exact H α hαmin hαA s (physicalScale_pos hs k) g hg hgc hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdec

end
end R17
