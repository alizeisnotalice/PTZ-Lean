import R17.CancellationPairing

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {d:ℕ}

structure DensityError (β:X d→ℝ) (D:ℝ) where
  integrable : Integrable β volume
  scale : ℝ
  scale_pos : 0<scale
  scale_le : scale≤1
  anchor : X d
  support_diameter : ∀x∈Function.support β,dist x anchor≤D*scale
  zero_mass : scale<1 → ∫x,β x ∂volume=0

def errorCost {β:X d→ℝ} {D:ℝ} (E:DensityError β D):ℝ :=
  Real.sqrt E.scale*(∫x,|β x| ∂volume)

/-- True error pairing against a real bounded Hölder kernel. The
scale-one errors pay the size bound, and all smaller errors use their
actual zero integral. -/
theorem density_error_cost {T β:X d→ℝ} {D L B:ℝ}
    (E:DensityError β D) (hD:0≤D) (hL:0≤L) (hB:0≤B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤B)
    (hhold:∀x y,|T x-T y|≤L*Real.sqrt (dist x y)) :
    Integrable (fun x=>T x*β x) volume ∧
      |∫x,T x*β x ∂volume|≤ max B (L*Real.sqrt D)*errorCost E := by
  have hI:=bounded_density_pair hTm E.integrable (S:=Set.univ)
    (fun _ _=>mem_univ _) hB (fun x _=>hsize x)
  refine ⟨hI.1,?_⟩
  have hmass:0≤∫x,|β x| ∂volume:=integral_nonneg fun _=>abs_nonneg _
  by_cases hh:E.scale<1
  · let S:=insert E.anchor (Function.support β)
    have hdist : ∀x∈S, dist x (E.anchor)≤D*E.scale := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl|hx
      · rw [dist_self]
        exact mul_nonneg hD E.scale_pos.le
      · exact E.support_diameter x hx
    have H:=sqrt_holder_cancellation hTm E.integrable (E.zero_mass hh)
      (S:=S) (subset_insert _ _) ⟨E.anchor,mem_insert _ _⟩ hL
      (mul_nonneg hD E.scale_pos.le) hdist hhold
    rw [Real.sqrt_mul hD] at H
    unfold errorCost
    exact H.trans (by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right B (L*Real.sqrt D))
        (mul_nonneg (Real.sqrt_nonneg E.scale) hmass)])
  · have he:E.scale=1:=le_antisymm E.scale_le (le_of_not_gt hh)
    refine hI.2.trans ?_
    unfold errorCost
    rw [he,Real.sqrt_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hmass

/-- Receiver within a genuine local domain: outside Ω the swept kernel
vanishes, so the decomposition is needed only on Ω. In particular no
false global-gradient decomposition is introduced. -/
theorem local_density_error_lower {ι:Type*} [Fintype ι]
    {T σ H:X d→ℝ} (β:ι→X d→ℝ) {D L B:ℝ}
    (E:∀i,DensityError (β i) D) (hD:0≤D) (hL:0≤L) (hB:0≤B)
    (hTm:Measurable T) (hsize:∀x,|T x|≤B)
    (hhold:∀x y,|T x-T y|≤L*Real.sqrt (dist x y))
    (hTn:∀x,0≤T x) (hσn:∀x,0≤σ x) (hσ:Integrable σ volume)
    {Ω:Set (X d)} (hTs:Function.support T⊆Ω)
    (hdec:∀x∈Ω,H x=σ x+∑i,β i x):
    -(max B (L*Real.sqrt D)*∑ i,errorCost (E i))≤∫ x,H x*T x ∂volume := by
  have hIσ:Integrable (fun x=>T x*σ x) volume :=
    (bounded_density_pair hTm hσ (S:=Set.univ) (fun _ _=>mem_univ _) hB
      (fun x _=>hsize x)).1
  have hE i:=density_error_cost (E i) hD hL hB hTm hsize hhold
  have Hmain := finite_error_lower T σ β hTn hσn hIσ (fun i=>(hE i).1)
    (fun i=>max B (L*Real.sqrt D)*errorCost (E i)) (fun i=>(hE i).2)
  rw [←mul_sum] at Hmain
  refine Hmain.trans_eq ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change T x*(σ x+∑ i,β i x)=H x*T x
  by_cases hx:x∈Ω
  · rw [hdec x hx,mul_comm]
  · have hT0 : T x=0 := not_not.mp (fun hn=>hx (hTs hn))
    simp [hT0]

end
end R17
