import Directional.ActualTubeSlices
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

/-- Tonelli on the actual time and physical space, rather than a
sample discretization of the cylinder. -/
lemma tube_time_energy {d:ℕ} (P:ActualTube (EVec d))(hP:tubeProper P)
    (f:EVec d→ℝ≥0∞)(hf:Measurable f) {x u:EVec d}(hx:x∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u):
    ENNReal.ofReal (2*tubeSliceRadius P b)*(∫⁻ y in P.set 1,f y)≤
      volume (ball P.center (4*P.radius))*(∫⁻ s in Icc (-(2*|b|)) (2*|b|),R136.posMax 0 f (x+s•u)):=by
  classical
  let I:=Icc (-(2*|b|)) (2*|b|)
  let Q:=P.set 1
  let μ:Measure ℝ:=volume.restrict I
  let ν:Measure (EVec d):=volume.restrict Q
  let R:=4*P.radius
  have hR:0<R:=by dsimp [R];linarith [hP.2.1]
  let B:ℝ≥0∞:=volume (ball P.center R)
  let K:ℝ×EVec d→ℝ≥0∞:=fun z=> if z.2∈ball (x+z.1•u) R then f z.2 else 0
  have hK:Measurable K:=by
    have hm:MeasurableSet {z:ℝ×EVec d|z.2∈ball (x+z.1•u) R}:=
      (isOpen_lt (continuous_snd.dist (continuous_const.add (continuous_fst.smul continuous_const))) continuous_const).measurableSet
    change Measurable ({z:ℝ×EVec d|z.2∈ball (x+z.1•u) R}.indicator (f∘Prod.snd))
    exact (hf.comp measurable_snd).indicator hm
  have hSlice (y:EVec d)(hy:y∈Q):
      ENNReal.ofReal (2*tubeSliceRadius P b)*f y≤∫⁻ s,K (s,y) ∂μ:=by
    have hsub:=tubeSlice_subset_time hP hx hy b
    -- integrate a constant on this genuine interval
    have hE:(∫⁻ s in tubeSlice P x y b,K (s,y))=f y*volume (tubeSlice P x y b):=by
      calc
        _=∫⁻ s in tubeSlice P x y b,f y:=by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (tubeSlice P x y b))] with s hs
          exact if_pos (tubeSlice_ball hP hx hy hb hbv hs)
        _=_:=by rw [lintegral_const,Measure.restrict_apply_univ]
    calc
      _=∫⁻ s in tubeSlice P x y b,K (s,y):=by rw [hE,tubeSlice_volume hP hb,mul_comm]
      _≤_:=lintegral_mono_set hsub
  have hX:(∫⁻ y,ENNReal.ofReal (2*tubeSliceRadius P b)*f y ∂ν)≤
      ∫⁻ y,∫⁻ s,K (s,y) ∂μ ∂ν:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet Q from (circularTube_closed _ _ _ _).measurableSet)] with y hy
    exact hSlice y hy
  rw [lintegral_const_mul _ hf] at hX
  have hSwap:(∫⁻ y,∫⁻ s,K (s,y) ∂μ ∂ν)=(∫⁻ s,∫⁻ y,K (s,y) ∂ν ∂μ):=by
    rw [←lintegral_prod_symm' K hK,lintegral_prod _ hK.aemeasurable]
  rw [hSwap] at hX
  have hU (s:ℝ):(∫⁻ y,K (s,y) ∂ν)≤B*R136.posMax 0 f (x+s•u):=by
    let z:=x+s•u
    have hvol:volume (ball z R)=B:=by
      change volume (ball z R)=volume (ball P.center R)
      rw [Measure.addHaar_ball_center volume z,Measure.addHaar_ball_center volume P.center]
    have hYZ:(∫⁻ y,K (s,y) ∂ν)≤∫⁻ y in ball z R,f y:=by
      change (∫⁻ y in Q,(ball z R).indicator f y)≤_
      rw [←lintegral_indicator (measurableSet_ball:MeasurableSet (ball z R))]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    calc
      _≤∫⁻ y in ball z R,f y:=hYZ
      _=B*R136.posBallAvg f z R:=by rw [←hvol,mul_comm,R136.posAvg_mul_vol f z hR]
      _≤_:=mul_le_mul_left' (R136.posAvg_le_max hR (by change dist z z≤0*R; simp)) _
  have hI:(∫⁻ s,∫⁻ y,K (s,y) ∂ν ∂μ)≤∫⁻ s,B*R136.posMax 0 f (x+s•u) ∂μ:=
    lintegral_mono hU
  have hd:0<d:=by
    by_contra hd
    have he:d=0:=Nat.eq_zero_of_not_pos hd
    subst d
    exact (norm_ne_zero_iff.mp hP.1.ne') (Subsingleton.elim _ _)
  letI :Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hMm:Measurable (fun s:ℝ=>R136.posMax 0 f (x+s•u)):=
    (R136.posMax_measurable (by norm_num:0≤(0:ℝ)) f).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
  rw [lintegral_const_mul _ hMm] at hI
  exact hX.trans hI

def tubeComparisonC (d:ℕ):ℝ≥0∞:=ENNReal.ofReal (2*(8:ℝ)^d)

lemma tube_average_compare {d:ℕ} (P:ActualTube (EVec d))(hP:tubeProper P)
    (f:EVec d→ℝ≥0∞)(hf:Measurable f) {x u:EVec d}(hx:x∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u):
    tubeAverage volume f P≤tubeComparisonC d*lineAverage (R136.posMax 0 f) x u (2*|b|):=by
  let T:=volume (P.set 1)
  have hT0:T≠0:=tube_proper_volume_nonzero volume hP
  have hTf:T≠⊤:=tube_proper_volume_finite volume P
  let E:=ENNReal.ofReal (2*tubeSliceRadius P b)
  have hE0:E≠0:=(ENNReal.ofReal_pos.mpr (by linarith [tubeSliceRadius_pos hP hb])).ne'
  have hEf:E≠⊤:=ENNReal.ofReal_ne_top
  let A:=ENNReal.ofReal (4*|b|)
  let B:=ENNReal.ofReal ((8:ℝ)^d)
  let α:=ENNReal.ofReal (P.radius/‖P.displacement‖)
  let M:=lineAverage (R136.posMax 0 f) x u (2*|b|)
  have hBvol:volume (ball P.center (4*P.radius))≤B*α*T:=by
    have hf:=Measure.addHaar_ball_mul_of_pos volume P.center (by norm_num:0<(8:ℝ)) (P.radius/2)
    rw [show (8:ℝ)*(P.radius/2)=4*P.radius by ring,
      finrank_euclideanSpace_fin] at hf
    rw [hf,mul_assoc,←Measure.addHaar_ball_center volume P.center]
    exact mul_le_mul_left' (tube_volume_bound P hP) B
  have hM:M*A=∫⁻ s in Icc (-(2*|b|)) (2*|b|),R136.posMax 0 f (x+s•u):=by
    unfold M lineAverage
    rw [show (2:ℝ)*(2*|b|)=4*|b| by ring,←ENNReal.div_eq_inv_mul]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr hb))).ne' ENNReal.ofReal_ne_top
  have hEA:E*tubeComparisonC d=B*α*A:=by
    have hpos:0≤2*tubeSliceRadius P b:=mul_nonneg (by norm_num) (tubeSliceRadius_pos hP hb).le
    have hα:0≤P.radius/‖P.displacement‖:=div_nonneg hP.2.1.le hP.1.le
    unfold E tubeComparisonC B α A
    rw [←ENNReal.ofReal_mul hpos,←ENNReal.ofReal_mul (by positivity:(0:ℝ)≤8^d),
      ←ENNReal.ofReal_mul (mul_nonneg (by positivity:(0:ℝ)≤8^d) hα)]
    unfold tubeSliceRadius
    congr 1
    ring
  have H:=tube_time_energy P hP f hf hx hb hbv
  change E*(∫⁻ y in P.set 1,f y)≤_ at H
  rw [←tubeAvg_mul_vol volume f hP,←hM] at H
  have hcalc:E*(tubeAverage volume f P*T)≤(B*α*T)*(M*A):=
    H.trans (mul_le_mul_right' hBvol _)
  have h1:(E*T)*tubeAverage volume f P=E*(tubeAverage volume f P*T):=by ac_rfl
  have h2:(B*α*T)*(M*A)=(E*T)*(tubeComparisonC d*M):=by
    calc
      _=(B*α*A)*(T*M):=by ac_rfl
      _=_:=by rw [←hEA];ac_rfl
  rw [←h1,h2] at hcalc
  exact (ENNReal.mul_le_mul_left (mul_ne_zero hE0 hT0) (ENNReal.mul_ne_top hEf hTf)).mp hcalc

/-- Literal line-to-cylinder lemma on true circular tubes with a
dimension-only finite constant, for all nonnegative data. -/
theorem actual_line_to_tube {d:ℕ} (S:Set (EVec d)) (f:EVec d→ℝ≥0∞)(hf:AEMeasurable f volume):
    ∀ x,tubeMax volume S f x≤tubeComparisonC d*lineMax S (R136.posMax 0 f) x:=by
  let g:=hf.mk f
  rw [actual_tubeMax_ae_invariant volume S hf.ae_eq_mk,
    actual_ballMax_ae_invariant f g hf.ae_eq_mk]
  intro x
  apply iSup_le
  intro P
  obtain ⟨u,hu,b,hb,hbv⟩:=P.property.2.1
  exact (tube_average_compare P.val P.property.1 g hf.measurable_mk P.property.2.2 hb hbv).trans
    (mul_le_mul_left' (lineAverage_le S _ x hu (mul_pos (by norm_num) (abs_pos.mpr hb))) _)
end
end Directional
