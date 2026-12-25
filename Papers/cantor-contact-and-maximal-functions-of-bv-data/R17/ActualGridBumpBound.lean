import R17.BumpPacketReceiver
import R17.WeightedBump

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma localErrorPacket_measurable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (j:GridPacketIndex d M k):
    Measurable (localErrorPacket hf hI hs M k S good j):=by
  cases j with
  | inl q=>
    change Measurable (fun y=>if q∈S∧good q=false then
      (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0)
    by_cases h:q∈S∧good q=false
    · simp only [if_pos h]
      exact (cancellationResidual volume _ _ k q).measurable_val
    · simp only [if_neg h]
      exact measurable_const
  | inr t=>
    change Measurable (fun y=>if t.1∈S then
      composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0)
    by_cases h:t.1∈S
    · simp only [if_pos h]
      exact measurable_const.mul (cancellationError volume _ _ t.2.1.val t.2.2).measurable_val
    · simp only [if_neg h]
      exact measurable_const

lemma localPositive_false {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)) (y:X d):
    localPositiveDensity hf hI hs M k S (fun _=>false) y=0:=by
  unfold localPositiveDensity
  simp

def actualBumpCostConstant (d:ℕ):ℝ:=
  max (∫x:X d,|normalizedBump 1 x| ∂volume)
      (translationConstant (normalizedBump (d:=d) 1)
        ⟨bumpNormConstant d 1,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num : (0:ℝ)<1)).le⟩ 1*(d:ℝ))

lemma actualBumpCostConstant_nonneg (d:ℕ):0≤actualBumpCostConstant d:=
  (integral_nonneg (fun x=>abs_nonneg (normalizedBump 1 x))).trans (le_max_left _ _)

/-- The actual H_k directional L1 bound of source (5.5), with the exact
physical grid scalar residuals and finer cancellation charge. Every
density packet and its support is constructed from the actual input
Frechet gradient. The needed local partition is explicit. -/
theorem grid_bump_directional_L1 {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→ ∀i,|y i|≤s₀*(M:ℝ))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hpart:∀y∈U,∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (hball:∀x∈Q,ball x (physicalScale s₀ k)⊆U):
    (∫⁻x in Q,ENNReal.ofReal |fderiv ℝ (bumpAverage (physicalScale s₀ k) g) x w| ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*
       (‖w‖*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+
        ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
          composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc w hs M l z)):=by
  let ψ:=normalizedBump (d:=d) 1
  let L:ℝ≥0:=⟨bumpNormConstant d 1,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num : (0:ℝ)<1)).le⟩
  let f:=fun y=>fderiv ℝ g y w
  let hf:Measurable f:=((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:Integrable f volume:=scalar_directional_integrable hg hgc w
  let good:LatticeIndex d M→Bool:=fun _=>false
  let β:=fun j=>localErrorPacket hf hI hs M k S good j
  let E:=fun j=>localErrorWitness hf hI hs M k S good j
  let s:=physicalScale s₀ k
  have hψ:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hψLip:LipschitzWith L ψ:=normalizedBump_uniform_lipschitz (by norm_num)
  have hψS:tsupport ψ⊆closedBall 0 1:=by
    exact closure_minimal (hψ.2.2.2.2.1.trans ball_subset_closedBall) isClosed_closedBall
  have hs':0<s:=physicalScale_pos hs k
  have hdec:∀y∈U,f y=∑j,β j y:=by
    intro y hy
    have H:=localGrid_packet_identity hf hI hs M k S good (scalar_directional_box hbox w) y (hpart y hy)
    rw [localPositive_false] at H
    simpa only [zero_add] using H
  have hkern:∀x∈Q,∀y∉U,dilatedKernel ψ s x y=0:=by
    intro x hx y hy
    have H:y∉ball x s:=fun h=>hy (hball x hx h)
    have Hdist:s≤‖x-y‖:=by
      rw [mem_ball,dist_eq_norm,norm_sub_rev] at H
      exact le_of_not_gt H
    have Hout:s⁻¹ • (x-y)∉ball (0:X d) 1:=by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs'),not_lt]
      rw [←div_eq_inv_mul,le_div_iff₀ hs',one_mul]
      exact Hdist
    have Hzero:ψ (s⁻¹ • (x-y))=0:=by by_contra hn;exact Hout (hψ.2.2.2.2.1 hn)
    simp [dilatedKernel,Hzero]
  have H:=bumpPacket_assembly hψLip hψ.2.2.2.1 1 hψS hf hI hs' (d:ℝ) (Nat.cast_nonneg _) β
    (fun j=>localErrorPacket_measurable hf hI hs M k S good j) E hQ hdec hkern
  have he:(∫⁻x in Q,ENNReal.ofReal |fderiv ℝ (bumpAverage s g) x w| ∂volume)=
      ∫⁻x in Q,ENNReal.ofReal |∫y,dilatedKernel ψ s x y*f y ∂volume| ∂volume:=by
    apply lintegral_congr
    intro x
    rw [bumpAverage_gradient_density hs' hg hgc]
  rw [he]
  refine H.trans ?_
  have hcost:∀j,0≤errorCost (E j):=fun j=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg (fun _=>abs_nonneg _))
  have hC:=actualBumpCostConstant_nonneg d
  change (∑j,ENNReal.ofReal (actualBumpCostConstant d*errorCost (E j)))≤_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hC (hcost j)),←mul_sum]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC
  refine (localPacketCost_sum hf hI hs M k S good).trans ?_
  have he:S.filter (fun q=>good q=false)=S:=by ext q;simp [good]
  rw [he]
  apply add_le_add
  · rw [mul_sum]
    exact sum_le_sum (fun q _=>directionalResidual_norm_bound hg hgc w hs M k q hbox)
  · exact le_rfl

end
end R17
