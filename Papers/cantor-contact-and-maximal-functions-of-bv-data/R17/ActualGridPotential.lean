import R17.AffineNormalize
import R17.PathNeighborhoodTransfer

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma potentialPacketConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1≤d) (B L R D:ℝ):
    potentialPacketConstant d B L R D<⊤:=by
  unfold potentialPacketConstant
  have hsize:potentialSizeMomentConstant d B R<⊤:=by
    unfold potentialSizeMomentConstant
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top)
  have hpow:0≤1/potentialExponent d:=by have H:=potentialExponent_gt_one hd;positivity
  exact max_lt_iff.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hpow hsize.ne,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpow (potentialMomentConstant_finite d B L R).ne)
      ENNReal.ofReal_lt_top⟩

def gridPotentialConstant (d:ℕ) (L:ℝ):ℝ≥0∞:=
  potentialPacketConstant d (bumpNormConstant d 1) (bumpNormConstant d 1)
      ((d:ℝ)*(L+2)+4) (d:ℝ)

/-- Source normalized local potential estimate on the actual affine
rescaling of a smooth input and all actual coordinate cancellation
packets. Exact finite support and boundedness, physical Jacobian,
and zero-mass support gain are verified in the real grid. -/
theorem actualGrid_normalizedPotential {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤s₀*(M:ℝ))
    (c:X d) {L:ℝ} (hL:0≤L) (hd:1≤d)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i|≤L*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1):
    let s:=physicalScale s₀ k
    let G:=normalizedInput c s g
    let C:=∫z,normalizedBump 1 z*G z ∂volume
    realMomentNorm (volume.restrict (closedBall (0:X d) 3)) (potentialExponent d) (fun x=>G x-C)≤
      gridPotentialConstant d L * ENNReal.ofReal ((s*(s^d)⁻¹)*
        ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
          (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
            Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
          (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)):=by
  let s:=physicalScale s₀ k
  have hs':0<s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let ψ:=normalizedBump (d:=d) 1
  let b:=bumpNormConstant d 1
  let K:ℝ≥0:=⟨b,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le⟩
  let R:ℝ:=(d:ℝ)*(L+2)+4
  let U:=closedBall (0:X d) 3
  let f:=fun i:Fin d=>fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)
  let hf:∀i,Measurable (f i):=fun i=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:∀i,Integrable (f i) volume:=fun i=>scalar_directional_integrable hg hgc _
  let good:LatticeIndex d M→Bool:=fun _=>false
  let β:=fun i (j:GridPacketIndex d M k)=>localErrorPacket (hf i) (hI i) hs M k S good j
  let E:=fun i j=>localErrorWitness (hf i) (hI i) hs M k S good j
  let β':=fun i j=>affineDensity c s (β i j)
  let E':∀i j,DensityError (β' i j) (d:ℝ):=fun i j=>affineDensityError hs' (E i j) c
  have hψ:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hLip:LipschitzWith K ψ:=normalizedBump_uniform_lipschitz (by norm_num)
  have hb:0≤b:=K.coe_nonneg
  have hψB:∀z,|ψ z|≤b:=fun z=>by simpa [ψ,b,Real.norm_eq_abs] using normalizedBump_uniform_bound (by norm_num:(0:ℝ)<1) z
  have hR:3≤R:=by unfold R; nlinarith [show 0≤(d:ℝ) from Nat.cast_nonneg _,mul_nonneg (Nat.cast_nonneg d) hL]
  have hψU:Function.support ψ⊆U:=hψ.2.2.2.2.1.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hψS:tsupport ψ⊆closedBall 0 R:=closure_minimal (hψU.trans (closedBall_subset_closedBall hR)) isClosed_closedBall
  have hm:∀i j,Measurable (β' i j):=fun i j=>affineDensity_measurable
    (localErrorPacket_measurable (hf i) (hI i) hs M k S good j) c s
  obtain ⟨T,hT,hTb⟩:=contDiff_derivative_bounded hg hgc
  have hβB:∀i j x,|β' i j x|≤s*T:=by
    intro i j x
    change |s*β i j (c+s • x)|≤s*T
    rw [abs_mul,abs_of_pos hs']
    apply mul_le_mul_of_nonneg_left _ hs'.le
    have H:=localErrorPacket_abs_bound (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) j (c+s • x)
    refine H.trans ?_
    unfold f
    rw [←Real.norm_eq_abs]
    refine ((fderiv ℝ g (c+s • x)).le_opNorm (EuclideanSpace.single i 1)).trans ?_
    rw [EuclideanSpace.norm_single,norm_one,mul_one]
    exact hTb _
  have hβS:∀i j,Function.support (β' i j)⊆closedBall 0 R:=by
    intro i j x hx
    have hx':c+s • x∈Function.support (β i j):=by
      intro H
      exact hx (by change s*β i j (c+s • x)=0;rw [H,mul_zero])
    have H:=localErrorPacket_receiver_support (hf i) (hI i) hs M k S good c hL hS j _ hx'
    have Hx:∀l:Fin d,|x l|≤L+2:=by
      intro l
      have H1:=H l
      change |c l+s*x l-c l|≤(L+2)*s at H1
      rw [show c l+s*x l-c l=s*x l by ring,abs_mul,abs_of_pos hs'] at H1
      apply (mul_le_mul_left hs').mp
      linarith only [H1]
    rw [mem_closedBall,dist_zero_right]
    refine (euclidean_norm_le_coord_sum x).trans ?_
    refine (sum_le_sum (fun i _=>Hx i)).trans ?_
    simp [R,nsmul_eq_mul]
    ring_nf
    norm_num
  have Hdec:∀x∈U,∀i,fderiv ℝ G x (EuclideanSpace.single i 1)=∑j,β' i j x:=by
    intro x hx i
    have hx':c+s • x∈closedBall c (3*s):=by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs'.le,mul_comm s]
      exact mul_le_mul_of_nonneg_right (by simpa [U] using hx) hs'.le
    have H:=localGrid_packet_identity (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) (c+s • x) (hpart _ hx')
    rw [localPositive_false] at H
    simp only [zero_add] at H
    change fderiv ℝ (normalizedInput c s g) x _=_
    rw [normalizedInput_fderiv hg c x hs',ContinuousLinearMap.smul_apply,smul_eq_mul]
    change s*f i (c+s • x)=∑j,s*β i j (c+s • x)
    rw [H,mul_sum]
  have H:=potentialGrid_assembly (normalizedInput_contDiff hg c s) (normalizedInput_compact hgc c hs')
    hLip hψ.2.2.2.1 hψ.2.2.1 hb (by linarith : 0<R) (Nat.cast_nonneg d)
    hψS hψB (convex_closedBall (0:X d) 3) measurableSet_closedBall hψU (closedBall_subset_closedBall hR)
    β' hm hβS (fun _ _=>s*T) (fun _ _=>mul_nonneg hs'.le hT) hβB E' Hdec hd
  refine H.trans_eq ?_
  change (∑i:Fin d,∑j:GridPacketIndex d M k,gridPotentialConstant d L*
      ENNReal.ofReal (errorCost (affineDensityError hs' (E i j) c)))=_
  simp_rw [affineDensityError_cost]
  have he:∀i j,0≤errorCost (E i j):=fun i j=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hscale:0≤s*(s^d)⁻¹:=mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))
  have HS:∀i:Fin d,(∑j:GridPacketIndex d M k,ENNReal.ofReal ((s*(s^d)⁻¹)*errorCost (E i j)))=
      ENNReal.ofReal ((s*(s^d)⁻¹)*∑j,errorCost (E i j)):=by
    intro i
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hscale (he i j)),←mul_sum]
  simp_rw [←mul_sum,HS]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hscale (sum_nonneg fun j _=>he i j)),←mul_sum]

end
end R17
