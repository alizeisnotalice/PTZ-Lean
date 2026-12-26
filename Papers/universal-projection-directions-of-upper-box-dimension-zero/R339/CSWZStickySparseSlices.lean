import R339.CSWZStickyRegular
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def projectionSlab {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(z:Param k)(r:ℝ):Finset (Param (k+m)):=
  P.filter fun p=> dist (coordinateProjection θ p) z ≤ r

lemma projectionSlab_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{z:Param k}{r:ℝ}{p:Param (k+m)}:
    p∈projectionSlab P θ z r↔p∈P∧dist (coordinateProjection θ p) z ≤ r:=Finset.mem_filter

lemma unit_right_dist {k m:ℕ}{P:Finset (Param (k+m))}(hBox:∀p∈P,p∈unitCube (k+m)){p q:Param (k+m)}(hp:p∈P)(hq:q∈P):
    dist (rightCoord p:Param m) (rightCoord q) ≤ 1:=by
  apply (dist_pi_le_iff (by norm_num:0 ≤ (1:ℝ))).mpr
  intro i
  change dist (p (Fin.natAdd k i)) (q (Fin.natAdd k i)) ≤ 1
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [(hBox p hp (Fin.natAdd k i)).1,(hBox q hq (Fin.natAdd k i)).2],
    by linarith [(hBox p hp (Fin.natAdd k i)).2,(hBox q hq (Fin.natAdd k i)).1]⟩

lemma unit_closedPart_eq {d:ℕ}{P:Finset (Param d)}(hBox:∀p∈P,p∈unitCube d):
    closedPart P 0 1=P:=by
  ext p
  constructor
  · exact fun hp=> (closedPart_mem.mp hp).1
  · intro hp
    refine closedPart_mem.mpr ⟨hp,?_⟩
    apply (dist_pi_le_iff (by norm_num:0 ≤ (1:ℝ))).mpr
    intro i
    rw [Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_nonneg (hBox p hp i).1]
    exact (hBox p hp i).2

theorem global_high_sparse_projection {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C M:ℝ}(hδ:0 < δ)(hδ1:δ ≤ 1)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*C*(δ⁻¹)^t:=by
  have H:=high_fiber_projection_count P Q P θ hθ hδ M hHigh (fun _ _=> fiberCandidate_subset)
  have hC:=hReg.2.2 0 δ 1 le_rfl hδ1
  rw [unit_closedPart_eq hBox,one_div] at hC
  exact H.trans ((mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq (by ring))

/-- Actual narrow-slab estimate (source (4.8)), stated with an
explicit coarse reference and geometric constants. Width r/4, r ≥ 2δ
ensures all high fibers lie in the chosen reference's coarse tube. -/
theorem high_low_sparse_slab {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(θ:Param (k*m))
    (hθ:∀i,|θ i| ≤ 1){δ t C M r L:ℝ}(hδ:0 < δ)(hr:2*δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)(z:Param k)
    (hSlab:∀p∈Q,dist (coordinateProjection θ p) z ≤ r/4)
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)(hLow:∀p∈Q,(fiberCount P θ p r 1:ℝ) ≤ L):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C*(r/δ)^t:=by
  have hr0:0<r:=by linarith
  by_cases hQN:Q.Nonempty
  · obtain ⟨p0,hp0⟩:=hQN
    let W:=fiberCandidate P θ p0 r 1
    have hW:∀p∈Q,fiberCandidate P θ p δ 1⊆W:=by
      intro p hp q hq
      obtain ⟨hqP,hq1,hq2⟩:=fiberCandidate_mem.mp hq
      have H1:=dist_triangle (coordinateProjection θ q) (coordinateProjection θ p) (coordinateProjection θ p0)
      have H2:=dist_triangle (coordinateProjection θ p) z (coordinateProjection θ p0)
      have H3:dist z (coordinateProjection θ p0) ≤ r/4:=by rw [dist_comm];exact hSlab p0 hp0
      exact fiberCandidate_mem.mpr ⟨hqP,by linarith only [H1,H2,H3,hq1,hSlab p hp,hr],unit_right_dist hBox hqP (hQ hp0)⟩
    have hHighCount:=high_fiber_projection_count P Q W θ hθ hδ M hHigh hW
    have hWcoarse:projectionCoverCount r W ≤ (4*m+11)^(k+m)*5^k*fiberCount P θ p0 r 1:=
      low_fiber_slab_cover P W θ hθ p0 (by linarith) (fun _ h=> h)
    have hWcoarse':(projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L:=
      (by exact_mod_cast hWcoarse : (projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*(fiberCount P θ p0 r 1:ℝ)).trans
        (mul_le_mul_of_nonneg_left (hLow p0 hp0) (by positivity))
    have hFine:=fine_cover_from_coarse_cells hδ hReg W fiberCandidate_subset le_rfl (show δ ≤ r by linarith)
    exact hHighCount.trans ((mul_le_mul_of_nonneg_left
      (hFine.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWcoarse' hC) (Real.rpow_nonneg (by positivity) _)))
      (by positivity)).trans_eq (by ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQN]
    simp [projectionCoverCount]
    positivity

/-- Actual local mass upper bound (source (4.23) mechanism),
from a witnessed low local vertical count. Keeps both coarse
cover and fine Frostman mass factors explicitly. -/
theorem low_fiber_local_mass {k m:ℕ}(P W:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    (p:Param (k+m)){δ t C r R L:ℝ}(hδ:0 < δ)(hr:δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hW:W⊆fiberCandidate P θ p r R)
    (hLow:(fiberCount P θ p r R:ℝ) ≤ L):
    finiteMass W μ ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C^2*δ^t*(r/δ)^t:=by
  have hr0:=hδ.trans_le hr
  have hP:W⊆P:=hW.trans fiberCandidate_subset
  have hM:=finite_regular_mass_cover hδ hReg W hP
  have hFine:=fine_cover_from_coarse_cells hδ hReg W hP le_rfl hr
  have hCoarse:=low_fiber_slab_cover P W θ hθ p (hδ.trans_le hr) hW
  have hCoarse':(projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L:=
    (by exact_mod_cast hCoarse : (projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*(fiberCount P θ p r R:ℝ)).trans
      (mul_le_mul_of_nonneg_left hLow (by positivity))
  exact hM.trans ((mul_le_mul_of_nonneg_left (hFine.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoarse' hC) (Real.rpow_nonneg (by positivity) _))) (by positivity)).trans_eq (by ring))

end
end R339.CSWZ
