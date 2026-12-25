import R17.GeneralSampleGeometry
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
def generalGridOscillationConstant (d:ℕ) (B H:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (2*max (generalKernelBallRatio d B) (bumpBallRatio d)) *
    volume (closedBall (0:X d) 1)^((potentialExponent d-1)/potentialExponent d) *
    (maximalStrongConstant d 1 (potentialExponent d))^(1/potentialExponent d) *
    gridPotentialConstant d H

lemma generalGridOscillationConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1 ≤ d) (B H:ℝ):
    generalGridOscillationConstant d A H<⊤:=by
  have hp:=potentialExponent_gt_one hd
  unfold generalGridOscillationConstant
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith)) measure_closedBall_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith)) ENNReal.ofReal_ne_top))
    (potentialPacketConstant_finite d hd _ _ _ _)


variable {I J0:Type*} [Fintype I] [Nonempty I] [Fintype J0] [Nonempty J0] [DecidableEq J0]
theorem generalGrid_localOscillation (F0:J0→GeneralPair d B ρ δ) (hB0:0≤B) (hρ:0≤ρ) {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y ≠ 0→∀i,|y i| ≤ s₀*(M:ℝ))
    (c:X d) {H L:ℝ} (hH:0 ≤ H) (hd:1 ≤ d)
    (hLp:0 < L) (hL:6 ≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i| ≤ H*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (F:I→X d→ℝ) (hF:∀i,Measurable (F i))
    (hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0 < r ∧ r ≤ 2*physicalScale s₀ k/L) ∧ F i=generalFiniteBand F0 g J) ∨
      (∃r:ℝ,0 < r ∧ r ≤ physicalScale s₀ k ∧ F i=bumpAverage r g)):
    let s:=physicalScale s₀ k
    (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ generalGridOscillationConstant d B H*ENNReal.ofReal (coordinatePacketCost hg hgc hs M k S):=by
  let s:=physicalScale s₀ k
  have hs':0 < s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let C:=∫z,normalizedBump 1 z*G z ∂volume
  let U:=closedBall (0:X d) 3
  let Q:=closedBall (0:X d) 1
  let F':I→X d→ℝ:=fun i x=>F i (c+s • x)
  let T:=max (generalKernelBallRatio d B) (bumpBallRatio d)
  have hGc:=normalizedInput_compact hgc c hs'
  have hG:= (normalizedInput_contDiff hg c s).continuous
  obtain ⟨B1,hB⟩:=hGc.exists_bound_of_continuous hG
  let B':ℝ:=max B1 0+|C|
  have hB':0 ≤ B':=add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hb:∀z∈U,|G z-C| ≤ B':=by
    intro z _
    exact (abs_sub (G z) C).trans (add_le_add_right ((by simpa [Real.norm_eq_abs] using hB z : |G z| ≤ B1).trans (le_max_left _ _)) _)
  have hfb:∀z,U.indicator (fun z=>|G z-C|) z ≤ B':=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB'
  have hfI:Integrable (U.indicator (fun z=>|G z-C|)) volume:=by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT:0 ≤ T:=(generalKernelBallRatio_nonneg (d:=d) hB0).trans (le_max_left _ _)
  have hv:∀x∈Q,∀i,|F' i x-C| ≤ T*maxReal 1 (U.indicator (fun z=>|G z-C|)) x:=by
    intro x hx i
    have hMA:0 ≤ maxReal 1 (U.indicator (fun z=>|G z-C|)) x:=ENNReal.toReal_nonneg
    rcases hFam i with ⟨J,hJ,hJn,hJr,he⟩|⟨r,hr,hru,he⟩
    · let J':Set ℝ:=(fun r:ℝ=>s⁻¹*r) '' J
      have hJ':IsCompact J':=hJ.image (by fun_prop)
      have hJn':J'.Nonempty:=hJn.image _
      have hJr':∀r∈J',0 < r∧r ≤ 2/L:=by
        rintro t ⟨r,hr,rfl⟩
        refine ⟨mul_pos (inv_pos.mpr hs') (hJr r hr).1,?_⟩
        have H:=(hJr r hr).2
        apply (le_div_iff₀ hLp).mpr
        apply (mul_le_mul_left hs').mp
        have heq:s*(s⁻¹*r*L)=r*L:=by rw [←mul_assoc s (s⁻¹*r),←mul_assoc s s⁻¹,mul_inv_cancel₀ hs'.ne',one_mul]
        rw [heq]
        exact (le_div_iff₀ hLp).mp (by simpa [s,mul_comm] using H)
      have he':F' i x=generalFiniteBand F0 G J' x:=by
        change F i (c+s • x)=_
        rw [he,←generalFiniteBand_normalizedInput F0 hρ hg.continuous hJ hJn hs' c x]
      rw [he']
      refine (generalFiniteBand_local_abs_le_max F0 hρ hG hJ' hJn' measurableSet_closedBall C hB' hb
        (fun r hr=>(hJr' r hr).1) (fun r hr y hy=>
          normalized_general_sample_ball hL (hJr' r hr).1 (hJr' r hr).2 hx hy)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hMA
    · have he':F' i x=bumpAverage (s⁻¹*r) G x:=by
        change F i (c+s • x)=_
        rw [he,←bumpAverage_normalizedInput c x g r hs']
      rw [he']
      have hr':0 < s⁻¹*r:=mul_pos (inv_pos.mpr hs') hr
      have hru':s⁻¹*r ≤ 1:=by
        have H:=mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hs'.le)
        change s⁻¹*r ≤ s⁻¹*s at H
        simpa [hs'.ne'] using H
      refine (bumpAverage_local_abs_le_max hG measurableSet_closedBall C hB' hb (by norm_num : (0:ℝ)≤1) hr' (normalized_bump_ball hru' hx)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hMA
  have hPot:=actualGrid_normalizedPotential hg hgc hs M k S hbox c hH hd hS hpart
  let D:=coordinatePacketCost hg hgc hs M k S
  have hpot':realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>G x-C) ≤ gridPotentialConstant d H*ENNReal.ofReal ((s*(s^d)⁻¹)*D):=hPot
  have Hosc:=finiteSampleDiameter_integral_bound (F:=F') (Q:=Q) (U:=U)
    measurableSet_closedBall measurableSet_closedBall hG.measurable C hfI (by norm_num : (0:ℝ)≤1)
    (potentialExponent_gt_one hd) hT hv _ hpot'
  have hm:Measurable (fun x=>ENNReal.ofReal (finiteSampleDiameter F x/s)):=
    ((sampleDiameter_measurable hF).div_const s).ennreal_ofReal
  have hEq:∀x,finiteSampleDiameter F' x=finiteSampleDiameter F (c+s • x):=fun _=>rfl
  change (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ _
  rw [affineLIntegral_closedBall c hs' hm]
  have he:∀x,ENNReal.ofReal (finiteSampleDiameter F (c+s • x)/s)=
      ENNReal.ofReal s⁻¹*ENNReal.ofReal (finiteSampleDiameter F' x):=by
    intro x
    rw [hEq,←ENNReal.ofReal_mul (inv_nonneg.mpr hs'.le)]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_left' (mul_le_mul_left' Hosc _) _).trans_eq ?_
  have hD:0 ≤ D:=coordinatePacketCost_nonneg hg hgc hs M k S
  rw [ENNReal.ofReal_mul (mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))),ENNReal.ofReal_mul hs'.le]
  unfold generalGridOscillationConstant
  have hscale:ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹)=1:=by
    rw [←ENNReal.ofReal_mul (pow_nonneg hs'.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)) hs'.le)]
    have he:s^d*s⁻¹*s*(s^d)⁻¹=1:=by field_simp [hs'.ne']
    rw [he,ENNReal.ofReal_one]
  change _=ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
    maximalStrongConstant d 1 (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D
  calc
    _=(ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹))*
      (ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
        maximalStrongConstant d 1 (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D):=by ac_rfl
    _=_:=by rw [hscale,one_mul]

end
end R17
