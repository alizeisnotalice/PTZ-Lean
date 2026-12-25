import R17.ActualGridPotential
import R17.ActualOscillationSamples
import R17.AffineLIntegral

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinatePacketCost {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
    (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
    (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)

lemma coordinatePacketCost_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinatePacketCost hg hgc hs M k S:=by
  unfold coordinatePacketCost
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)

lemma maxReal_mono_aperture_bounded {f:X d→ℝ} {A α B:ℝ} (hA:α ≤ A)
    (hB:0 ≤ B) (hf:∀z,f z ≤ B) (x:X d):
    maxReal α f x ≤ maxReal A f x:=by
  unfold maxReal
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hf A x))
    (R136.posMax_mono_alpha hA _ x)

def gridOscillationConstant (d:ℕ) (A H:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (2*max 1 (bumpBallRatio d)) *
    volume (closedBall (0:X d) 1)^((potentialExponent d-1)/potentialExponent d) *
    (maximalStrongConstant d A (potentialExponent d))^(1/potentialExponent d) *
    gridPotentialConstant d H

lemma gridOscillationConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1 ≤ d) (A H:ℝ):
    gridOscillationConstant d A H<⊤:=by
  have hp:=potentialExponent_gt_one hd
  unfold gridOscillationConstant
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith)) measure_closedBall_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith)) ENNReal.ofReal_ne_top))
    (potentialPacketConstant_finite d hd _ _ _ _)

variable {I:Type*} [Fintype I] [Nonempty I]

lemma sampleDiameter_measurable {F:I→X d→ℝ} (hF:∀i,Measurable (F i)):
    Measurable (finiteSampleDiameter F):=by
  unfold finiteSampleDiameter
  exact Measurable.iSup fun p:I×I=>(hF p.1).sub (hF p.2) |>.abs

lemma finiteSampleDiameter_nonneg (F:I→X d→ℝ) (x:X d):
    0 ≤ finiteSampleDiameter F x:=by
  let i:I:=Classical.choice (inferInstance:Nonempty I)
  have H:|F i x-F i x| ≤ finiteSampleDiameter F x:=
    le_csSup (Set.finite_range _).bddAbove ⟨(i,i),rfl⟩
  simpa only [sub_self,abs_zero] using H

lemma sampleDiameter_pair_le (F:I→X d→ℝ) (x:X d) (i j:I):
    |F i x-F j x| ≤ finiteSampleDiameter F x:=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

/-- True local oscillation estimate for any finite family of actual
finer band maxima and convolution samples. Every local radius bound,
partition and affine Jacobian appears as a literal geometric premise.
In particular no assumed oscillation or kernel comparison is used. -/
theorem actualGrid_localOscillation {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y ≠ 0→∀i,|y i| ≤ s₀*(M:ℝ))
    (c:X d) {H A α L:ℝ} (hH:0 ≤ H) (hd:1 ≤ d)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i| ≤ H*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (F:I→X d→ℝ) (hF:∀i,Measurable (F i))
    (hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0 < r ∧ r ≤ 2*physicalScale s₀ k/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0 < r ∧ r ≤ physicalScale s₀ k ∧ F i=bumpAverage r g)):
    let s:=physicalScale s₀ k
    (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ gridOscillationConstant d A H*ENNReal.ofReal (coordinatePacketCost hg hgc hs M k S):=by
  let s:=physicalScale s₀ k
  have hs':0 < s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let C:=∫z,normalizedBump 1 z*G z ∂volume
  let U:=closedBall (0:X d) 3
  let Q:=closedBall (0:X d) 1
  let F':I→X d→ℝ:=fun i x=>F i (c+s • x)
  let T:=max 1 (bumpBallRatio d)
  have hGc:=normalizedInput_compact hgc c hs'
  have hG:= (normalizedInput_contDiff hg c s).continuous
  obtain ⟨B,hB⟩:=hGc.exists_bound_of_continuous hG
  let B':ℝ:=max B 0+|C|
  have hB':0 ≤ B':=add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hb:∀z∈U,|G z-C| ≤ B':=by
    intro z _
    exact (abs_sub (G z) C).trans (add_le_add_right ((by simpa [Real.norm_eq_abs] using hB z : |G z| ≤ B).trans (le_max_left _ _)) _)
  have hfb:∀z,U.indicator (fun z=>|G z-C|) z ≤ B':=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB'
  have hfI:Integrable (U.indicator (fun z=>|G z-C|)) volume:=by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT:0 ≤ T:=(by norm_num:(0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hv:∀x∈Q,∀i,|F' i x-C| ≤ T*maxReal A (U.indicator (fun z=>|G z-C|)) x:=by
    intro x hx i
    have Hmono:=maxReal_mono_aperture_bounded ha hB' hfb x
    have hMA:0 ≤ maxReal A (U.indicator (fun z=>|G z-C|)) x:=ENNReal.toReal_nonneg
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
      have he':F' i x=signedBand J' α G x:=by
        change F i (c+s • x)=_
        rw [he,←signedBand_normalizedInput c x g J α hs']
      rw [he']
      refine (signedBand_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hJ' hJn'
        (fun r hr=>(hJr' r hr).1) x (fun r hr y hy=>
          normalized_sample_ball hα ha hL hLp (hJr' r hr).1 (hJr' r hr).2 hx hy)).trans ?_
      exact Hmono.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (bumpBallRatio d)) hMA)
    · have he':F' i x=bumpAverage (s⁻¹*r) G x:=by
        change F i (c+s • x)=_
        rw [he,←bumpAverage_normalizedInput c x g r hs']
      rw [he']
      have hr':0 < s⁻¹*r:=mul_pos (inv_pos.mpr hs') hr
      have hru':s⁻¹*r ≤ 1:=by
        have H:=mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hs'.le)
        change s⁻¹*r ≤ s⁻¹*s at H
        simpa [hs'.ne'] using H
      refine (bumpAverage_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hr' (normalized_bump_ball hru' hx)).trans ?_
      exact mul_le_mul (le_max_right _ _) Hmono ENNReal.toReal_nonneg (bumpBallRatio_nonneg d |>.trans (le_max_right _ _))
  have hPot:=actualGrid_normalizedPotential hg hgc hs M k S hbox c hH hd hS hpart
  let D:=coordinatePacketCost hg hgc hs M k S
  have hpot':realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>G x-C) ≤ gridPotentialConstant d H*ENNReal.ofReal ((s*(s^d)⁻¹)*D):=hPot
  have Hosc:=finiteSampleDiameter_integral_bound (F:=F') (Q:=Q) (U:=U)
    measurableSet_closedBall measurableSet_closedBall hG.measurable C hfI (hα.trans ha)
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
  unfold gridOscillationConstant
  have hscale:ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹)=1:=by
    rw [←ENNReal.ofReal_mul (pow_nonneg hs'.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)) hs'.le)]
    have he:s^d*s⁻¹*s*(s^d)⁻¹=1:=by field_simp [hs'.ne']
    rw [he,ENNReal.ofReal_one]
  change _=ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
    maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D
  calc
    _=(ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹))*
      (ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
        maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D):=by ac_rfl
    _=_:=by rw [hscale,one_mul]

end
end R17
