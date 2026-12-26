import Directional.ActualBallStrong
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

def realLineIso : ℝ ≃ₗᵢ[ℝ] EVec 1 where
  toLinearEquiv:=(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.symm
  norm_map' r:=by
    rw [EuclideanSpace.norm_eq]
    simp [LinearEquiv.funUnique,EuclideanSpace.equiv]
    rw [Real.sqrt_sq_eq_abs]
    rfl

lemma realLineIso_measurePreserving:MeasurePreserving realLineIso volume volume:=realLineIso.measurePreserving
lemma realLineIso_preimage_ball (x r:ℝ):
    realLineIso ⁻¹' ball (realLineIso x) r=ball x r:=by
  ext y
  change dist (realLineIso y) (realLineIso x)<r↔dist y x<r
  rw [realLineIso.dist_map]

def realCentered (f:ℝ→ℝ≥0∞) (x:ℝ):ℝ≥0∞:=⨆ t:{t:ℝ//0<t},lineAverage f x 1 t.val

lemma real_lineAverage_eq_ball (f:ℝ→ℝ≥0∞) (x:ℝ) {r:ℝ} (hr:0<r):
    lineAverage f x 1 r=(∫⁻ z in ball x r,f z)/volume (ball x r):=by
  have hP:MeasurePreserving (fun s:ℝ=>x+s) (volume.restrict (Icc (-r) r))
      (volume.restrict (Icc (x-r) (x+r))):=by
    have H:=(measurePreserving_add_left volume x).restrict_preimage
      (measurableSet_Icc:MeasurableSet (Icc (x-r) (x+r)))
    have he:(fun s:ℝ=>x+s) ⁻¹' Icc (x-r) (x+r)=Icc (-r) r:=by
      ext y;change (x-r ≤ x+y∧x+y ≤ x+r)↔(-r ≤ y∧y ≤ r)
      constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
    rwa [he] at H
  have hemb:MeasurableEmbedding (fun s:ℝ=>x+s):=(MeasurableEquiv.addLeft x).measurableEmbedding
  have hI:=hP.lintegral_comp_emb hemb f
  have hR:(volume:Measure ℝ).restrict (Icc (x-r) (x+r))=volume.restrict (ball x r):=by
    rw [Real.ball_eq_Ioo];exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [hR] at hI
  have hV:volume (ball x r)=ENNReal.ofReal (2*r):=by
    rw [Real.ball_eq_Ioo,Real.volume_Ioo];congr 1;ring
  unfold lineAverage
  rw [hV,ENNReal.div_eq_inv_mul]
  simp only [smul_eq_mul,mul_one]
  rw [hI]

lemma realCentered_eq_actualBall (f:ℝ→ℝ≥0∞) (x:ℝ):
    realCentered f x=R136.posMax 0 (fun z=>f (realLineIso.symm z)) (realLineIso x):=by
  let g:=fun z:EVec 1=>f (realLineIso.symm z)
  have hAvg (t:ℝ) (ht:0<t):lineAverage f x 1 t=R136.posBallAvg g (realLineIso x) t:=by
    rw [real_lineAverage_eq_ball f x ht]
    have hP:MeasurePreserving realLineIso (volume.restrict (ball x t))
      (volume.restrict (ball (realLineIso x) t)):=by
      have H:=realLineIso_measurePreserving.restrict_preimage (measurableSet_ball:MeasurableSet (ball (realLineIso x) t))
      rwa [realLineIso_preimage_ball] at H
    have hI:=hP.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding g
    have he:∀ x:ℝ,g (realLineIso x)=f x:=by intro x;simp [g]
    simp_rw [he] at hI
    have hv:volume (ball x t)=volume (ball (realLineIso x) t):=by
      have H:=realLineIso_measurePreserving.measure_preimage (measurableSet_ball:MeasurableSet (ball (realLineIso x) t)).nullMeasurableSet
      rwa [realLineIso_preimage_ball] at H
    unfold R136.posBallAvg
    rw [hI,hv]
  apply le_antisymm
  · unfold realCentered
    exact iSup_le (fun t=>by rw [hAvg t.val t.property];exact R136.posAvg_le_max t.property (by simp))
  · unfold R136.posMax R136.posApertureAvg
    refine iSup_le (fun r=>iSup_le (fun y=>?_))
    split_ifs with hy
    · rcases hy with ⟨hr,hd⟩
      have he:y=realLineIso x:=dist_eq_zero.mp (le_antisymm (by simpa using hd) dist_nonneg)
      subst y
      rw [←hAvg r hr]
      exact le_iSup (fun t:{t:ℝ//0<t}=>lineAverage f x 1 t.val) ⟨r,hr⟩
    · exact zero_le _

lemma realCentered_measurable (f:ℝ→ℝ≥0∞):Measurable (realCentered f):=by
  have h:(realCentered f)=(fun x=>R136.posMax 0 (fun z=>f (realLineIso.symm z)) (realLineIso x)):=
    funext (realCentered_eq_actualBall f)
  rw [h]
  exact (R136.posMax_measurable (by norm_num:0 ≤ (0:ℝ)) _).comp realLineIso.continuous.measurable

def realStrongC (p:ℝ):ℝ:=((2*3)*p*2^(p-1)/(p-1))^(p⁻¹)
lemma realStrongC_nonneg (p:ℝ) (hp:1<p):0 ≤ realStrongC p:=
  Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith:0≤p)) (Real.rpow_nonneg (by norm_num) _)) (by linarith)) _
lemma realStrongC_power {p:ℝ} (hp:1<p):ENNReal.ofReal ((realStrongC p)^p)=ballStrongC 1 0 p:=by
  unfold realStrongC ballStrongC
  rw [Real.rpow_inv_rpow (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith:0≤p)) (Real.rpow_nonneg (by norm_num) _)) (by linarith)) (by linarith :p≠0)]
  simp

theorem actual_realCentered_strong (f:ℝ→ℝ≥0∞) (hf:Measurable f) {p:ℝ} (hp:1<p):
    (∫⁻ x,(realCentered f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻ x,(f x)^p):=by
  let g:=fun z:EVec 1=>f (realLineIso.symm z)
  have hg:Measurable g:=hf.comp realLineIso.symm.continuous.measurable
  have H:=actual_ball_strong_measurable g hg (by norm_num:0 ≤ (0:ℝ)) hp
  rw [←realLineIso_measurePreserving.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding,
    ←realLineIso_measurePreserving.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding] at H
  have he :∀ x:ℝ,g (realLineIso x)=f x:=by intro x;simp [g]
  change (∫⁻ x:ℝ,(R136.posMax 0 g (realLineIso x))^p) ≤ ballStrongC 1 0 p*(∫⁻ x:ℝ,(g (realLineIso x))^p) at H
  have hM:∀ x:ℝ,R136.posMax 0 g (realLineIso x)=realCentered f x:=fun x=>(realCentered_eq_actualBall f x).symm
  rw [realStrongC_power hp]
  simpa only [hM,he] using H

lemma realCentered_ae_invariant {f g:ℝ→ℝ≥0∞} (h:f=ᵐ[volume]g):
    ∀ x,realCentered f x=realCentered g x:=by
  intro x
  unfold realCentered
  apply iSup_congr
  intro t
  rw [real_lineAverage_eq_ball f x t.property,real_lineAverage_eq_ball g x t.property,
    lintegral_congr_ae (ae_restrict_of_ae h)]

theorem actual_realCentered_strong_ae (f:ℝ→ℝ≥0∞) (hf:AEMeasurable f volume) {p:ℝ} (hp:1<p):
    (∫⁻ x,(realCentered f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻ x,(f x)^p):=by
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:f=ᵐ[volume]g:=hf.ae_eq_mk
  have H:=actual_realCentered_strong g hg hp
  have he:realCentered f=realCentered g:=funext (realCentered_ae_invariant hfg)
  rw [he]
  have heq:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hfg.fun_comp (fun t=>t^p))
  rw [heq]
  exact H
end
end Directional
