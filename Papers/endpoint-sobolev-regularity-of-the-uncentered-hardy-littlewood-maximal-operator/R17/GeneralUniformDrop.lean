import R17.GeneralBandSweep
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]
/-- Uniform version of the actual moving-center pointwise drop, across
all apertures in a fixed compact positive interval [a,A]. The explicit
kernel support and normalization constant depend only on a,A,ρ,ε,D,d. -/
theorem general_band_drop (hd:2≤d) {B ρ δ ε D:ℝ}
    (hB:0≤B) (hρ:0<ρ)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(2+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤D) :
    ∃ C:ℝ,0≤C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair d B ρ δ) (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x 6,
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      generalFiniteBand F g J x-generalFiniteBand F g J (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hC0:0≤C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  obtain ⟨idx,par,hpar,hm⟩:=generalFiniteBand_exists_maximizer F hρ.le hg.continuous hJ hJn x
  let r:=par.1
  let b:=par.2
  let b0:=b-(F idx).L.anchor
  let c:=x-r • b
  have hr1:1≤r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0<r:=one_pos.trans_le hr1
  have hb:‖b‖≤1:=by simpa using (F idx).L.bounded_body hpar.2
  have ha':‖(F idx).L.anchor‖≤1:=by
    have hmem:(F idx).L.anchor∈(F idx).L.body:=(F idx).L.inner_ball (by simpa using hρ.le)
    simpa using (F idx).L.bounded_body hmem
  have hb0:‖b0‖≤2:=(norm_sub_le _ _).trans (by linarith)
  have hle:t*ε≤r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b0 ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b0 eN)
    simpa only [one_mul] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose hb0
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b0 ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b0 ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>generalMovingTerm (F idx).κ (f j) c w b0 r ε t
  have hTprops (j:ConeIndex d) :=
    generalMovingTerm_uniform (F idx).κ (hfl j) (hS j) ρ (hts j) c w b0 hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x 6:=by
    have H:=generalMovingTerm_support (F idx).κ c w b0 hρ.le hr ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤r+t*(‖w‖+ε*(‖b0‖+ρ)):=h1
    have hc:dist c x≤2:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul hr2 hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hbudget':ε*(‖b0‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_right hb0 _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b0‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤6
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (sweptKernel_measurable (hfm j) ((scaledDensity_measurable (F idx).κ r).comp (by fun_prop : Measurable (fun y:X d=>y-c))) ε (-w-ε • b0) t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : generalFiniteBand F g J x=kernelAvg (F idx).κ g c r:=hm
  have hMove:=general_band_move_swept_decomposition F idx hg hgS hJ hr1 hpar.1 ht he.le hle hpar.2 hρ
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17
