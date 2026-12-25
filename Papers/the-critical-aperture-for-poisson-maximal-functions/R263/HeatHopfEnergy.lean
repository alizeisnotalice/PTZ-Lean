import R263.HeatHopfStrong

namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def hopfConstant (p:ℝ) : ℝ := p*2^p/(p-1)

lemma heat_trunc_energy_exchange {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (hgfin:∀x,g x≠⊤) {p:ℝ} (hp:1<p) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t^(p-2)) *
      (∫⁻ x in {x|ENNReal.ofReal (t/2)<g x},g x)) =
      ENNReal.ofReal (2^p/(p-1))*(∫⁻ x,g x^p) := by
  let F:ℝ×HSpace d→ℝ≥0∞ := fun z=>
    {z:ℝ×HSpace d|ENNReal.ofReal (z.1/2)<g z.2}.indicator
      (fun z=>ENNReal.ofReal (2*z.1^(p-2))*g z.2) z
  have hset:MeasurableSet {z:ℝ×HSpace d|ENNReal.ofReal (z.1/2)<g z.2} :=
    measurableSet_lt (measurable_fst.div_const 2).ennreal_ofReal (hg.comp measurable_snd)
  have hF:Measurable F :=
    ((measurable_const.mul (measurable_fst.pow_const _)).ennreal_ofReal.mul
      (hg.comp measurable_snd)).indicator hset
  have hrow (t:ℝ): (∫⁻ x,F (t,x)) =
      ENNReal.ofReal (2*t^(p-2))*(∫⁻ x in {x|ENNReal.ofReal (t/2)<g x},g x) := by
    have hm:MeasurableSet {x|ENNReal.ofReal (t/2)<g x}:=measurableSet_lt measurable_const hg
    have hpt (x:HSpace d):F (t,x)=ENNReal.ofReal (2*t^(p-2))*({x|ENNReal.ofReal (t/2)<g x}.indicator g x) := by
      by_cases hx:ENNReal.ofReal (t/2)<g x <;> simp [F,hx]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (hg.indicator hm),lintegral_indicator hm]
  rw [← lintegral_congr hrow,lintegral_lintegral_swap hF.aemeasurable]
  have hcol (x:HSpace d): (∫⁻ t in Ioi (0:ℝ),F (t,x))=
      ENNReal.ofReal (2^p/(p-1))*g x^p := by
    let a:ℝ:=(g x).toReal
    have ha:0≤a:=ENNReal.toReal_nonneg
    have hga:g x=ENNReal.ofReal a:=(ENNReal.ofReal_toReal (hgfin x)).symm
    have hpt (t:ℝ) (ht:0<t) : F (t,x)=
        (ENNReal.ofReal 2*g x)*((Iio (2*a)).indicator (fun t=>ENNReal.ofReal (t^(p-2))) t) := by
      have hiff:ENNReal.ofReal (t/2)<g x↔t<2*a := by
        rw [hga,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity:0≤t/2)]
        constructor <;> intro h <;> linarith
      by_cases hc:t<2*a
      · have hz:=hiff.mpr hc
        rw [Set.indicator_of_mem (show t∈Iio (2*a) from hc)]
        dsimp [F]
        rw [Set.indicator_of_mem (show (t,x)∈{z:ℝ×HSpace d|ENNReal.ofReal (z.1/2)<g z.2} from hz),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),mul_assoc,mul_comm (ENNReal.ofReal (t^(p-2))),← mul_assoc]
      · have hz:=not_congr hiff |>.mpr hc
        simp [F,hz,hc]
    rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun t ht=>hpt t ht)]
    have hW:Measurable ((Iio (2*a)).indicator (fun t:ℝ=>ENNReal.ofReal (t^(p-2)))) :=
      ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Iio
    rw [lintegral_const_mul _ hW,
      power_tail_integral p a hp ha,hga,← ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by linarith:0≤p),
      ← ENNReal.ofReal_mul (by exact div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith))]
    congr 1
    rw [Real.mul_rpow (by norm_num:0≤(2:ℝ)) ha]
    by_cases hz:a=0
    · simp [hz,Real.zero_rpow (by linarith:p≠0)]
    have hap:0<a:=lt_of_le_of_ne ha (Ne.symm hz)
    have h2:(2:ℝ)^p=2^(p-1)*2:=by nth_rw 1 [show p=p-1+1 by ring]; rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_one]
    have ha2:a^p=a^(p-1)*a:=by nth_rw 1 [show p=p-1+1 by ring]; rw [Real.rpow_add hap,Real.rpow_one]
    rw [h2,ha2]; ring
  simp_rw [hcol]
  rw [lintegral_const_mul _ (hg.pow_const _)]

theorem discreteHeatMax_energy {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (hgi:(∫⁻ x,g x)≠⊤) (B:ℝ≥0∞) (hBfin:B≠⊤) (hB:∀ x,g x≤B)
    {p:ℝ} (hp:1<p) (N:ℕ):
    ∫⁻ x,discreteHeatMax h g N x^p ≤ ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p) := by
  let G:HSpace d→ℝ≥0∞:=discreteHeatMax h g N
  have hG:Measurable G:=discreteHeatMax_measurable h hg N
  have hGfin (x:HSpace d):G x≠⊤:=ne_top_of_le_ne_top hBfin (heatMax_bounded h hh B hB N x)
  let f:HSpace d→ℝ:=fun x=>(G x).toReal
  have hf:Measurable f:=hG.ennreal_toReal
  have hpoint (x:HSpace d):G x^p=ENNReal.ofReal (f x^p) := by
    rw [show G x=ENNReal.ofReal (f x) from (ENNReal.ofReal_toReal (hGfin x)).symm,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith:0≤p)]
  change (∫⁻ x,G x^p)≤_
  simp_rw [hpoint]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul volume (Eventually.of_forall fun x=>ENNReal.toReal_nonneg)
    hf.aemeasurable (by linarith:0<p)]
  have hrow (t:ℝ) (ht:0<t):
      volume {x:HSpace d|t<f x}*ENNReal.ofReal (t^(p-1))≤
       ENNReal.ofReal (2*t^(p-2))*(∫⁻ x in {x|ENNReal.ofReal (t/2)<g x},g x) := by
    have hset:{x:HSpace d|t<f x}={x|ENNReal.ofReal t<G x} := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [show G x=ENNReal.ofReal (f x) from (ENNReal.ofReal_toReal (hGfin x)).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).symm
    rw [hset]
    have h:=heatMax_trunc_weak h hh hg hgi t ht N
    have hmul:ENNReal.ofReal (2*t^(p-2))*ENNReal.ofReal (t/2)=ENNReal.ofReal (t^(p-1)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show p-1=p-2+1 by ring,Real.rpow_add ht,Real.rpow_one]
      ring
    rw [← hmul]
    calc
      _ = ENNReal.ofReal (2*t^(p-2))*(ENNReal.ofReal (t/2)*volume {x|ENNReal.ofReal t<G x}) := by ac_rfl
      _ ≤ _ := mul_le_mul_left' h _
  have hbound : (∫⁻ t in Ioi (0:ℝ),volume {x:HSpace d|t<f x}*ENNReal.ofReal (t^(p-1))) ≤
      ∫⁻ t in Ioi (0:ℝ),ENNReal.ofReal (2*t^(p-2))*(∫⁻ x in {x|ENNReal.ofReal (t/2)<g x},g x) :=
    lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hrow)
  apply (mul_le_mul_left' hbound _).trans_eq
  rw [heat_trunc_energy_exchange hg (fun x=>ne_top_of_le_ne_top hBfin (hB x)) hp,← mul_assoc,
    ← ENNReal.ofReal_mul (by linarith:0≤p)]
  congr 2
  unfold hopfConstant
  ring

end
end R263
