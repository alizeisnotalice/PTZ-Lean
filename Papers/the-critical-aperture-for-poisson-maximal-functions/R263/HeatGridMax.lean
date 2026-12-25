import R263.HeatTimeAverage
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 4000000

def timeGridMax {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (v:ℝ) (x:HSpace d):ℝ≥0∞ :=
  ⨆ n:ℕ, ((n+1:ℕ):ℝ≥0∞)⁻¹*∑j∈Finset.range (n+1),heatPos (v+(j:ℝ)*h) g x

lemma timeGridMax_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (fun z:ℝ×HSpace d=>timeGridMax h g z.1 z.2) := by
  unfold timeGridMax
  apply Measurable.iSup
  intro n
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro j hj
  exact (timeHeat_joint_measurable hg).comp
    ((measurable_fst.add_const _).prodMk measurable_snd)

lemma timeGridMax_eq {d:ℕ} (h v:ℝ) (hh:0≤h) (hv:0≤v) {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (x:HSpace d):
    timeGridMax h g v x=discreteHeatMaxAll h (heatPos v g) x := by
  unfold timeGridMax discreteHeatMaxAll
  apply le_antisymm
  · apply iSup_le
    intro n
    have he:((n+1:ℕ):ℝ≥0∞)⁻¹*∑j∈Finset.range (n+1),heatPos (v+(j:ℝ)*h) g x=
        discreteHeatAvg h (heatPos v g) (n+1) x:=by
      rw [discreteHeatAvg,heatSums_formula h v hh hv hg]
    rw [he]
    exact (le_iSup (fun j:Fin (n+1)=>discreteHeatAvg h (heatPos v g) (j.val+1) x)
      ⟨n,Nat.lt_succ_self _⟩).trans (le_iSup (fun N=>discreteHeatMax h (heatPos v g) N x) (n+1))
  · apply iSup_le
    intro N
    apply iSup_le
    intro j
    rw [discreteHeatAvg,heatSums_formula h v hh hv hg]
    exact le_iSup (fun n:ℕ=>((n+1:ℕ):ℝ≥0∞)⁻¹*∑k∈Finset.range (n+1),heatPos (v+(k:ℝ)*h) g x) j.val

def heatGridMax {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (x:HSpace d):ℝ≥0∞ :=
  ⨆ n:ℕ,heatAverage ((n+1:ℕ)*h) g x

lemma heatGridMax_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (heatGridMax h g) := Measurable.iSup fun n=>heatAverage_measurable _ hg

lemma heatGridMax_pointwise {d:ℕ} (h:ℝ) (hh:0<h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (x:HSpace d):
    heatGridMax h g x≤(ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,timeGridMax h g v x) := by
  apply iSup_le
  intro n
  unfold heatAverage
  rw [heat_integral_grid h hh hg]
  have hcast:ENNReal.ofReal (((n+1:ℕ):ℝ)*h)=((n+1:ℕ):ℝ≥0∞)*ENNReal.ofReal h := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  rw [hcast,ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  -- Normalize each grid average through a time-fibre maximal average.
  calc
    _ = (ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,((n+1:ℕ):ℝ≥0∞)⁻¹*heatSums h (heatPos v g) (n+1) x) := by
      rw [lintegral_const_mul' _ _ (by simp)]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_left'
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [heatSums_formula h v hh.le hv.1.le hg]
      exact le_iSup (fun j:ℕ=>((j+1:ℕ):ℝ≥0∞)⁻¹*∑k∈Finset.range (j+1),heatPos (v+(k:ℝ)*h) g x) n

lemma interval_prob_jensen {h:ℝ} (hh:0<h) {p:ℝ} (hp:1<p) {f:ℝ→ℝ≥0∞} (hf:Measurable f):
    ((ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,f v))^p ≤
      (ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,f v^p) := by
  let μ:Measure ℝ:=(ENNReal.ofReal h)⁻¹ • volume.restrict (Ioc 0 h)
  have hμ:IsProbabilityMeasure μ := by
    constructor
    dsimp [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.inv_mul_cancel (by simp [hh]) ENNReal.ofReal_ne_top]
  letI:IsProbabilityMeasure μ:=hμ
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp)
    hf.aemeasurable (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one] at H
  have H2:=ENNReal.rpow_le_rpow H (by linarith:0≤p)
  rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at H2
  simpa only [μ,lintegral_smul_measure,smul_eq_mul] using H2

private lemma time_space_swap {d:ℕ} (h:ℝ) (F:ℝ×HSpace d→ℝ≥0∞) (hm:Measurable F) :
    (∫⁻ x:HSpace d,∫⁻ v in Ioc 0 h,F (v,x))=
      ∫⁻ v in Ioc 0 h,∫⁻ x:HSpace d,F (v,x) := by
  have hsw:Measurable (Function.uncurry (fun (x:HSpace d) (v:ℝ)=>F (v,x))) := hm.comp measurable_swap
  exact lintegral_lintegral_swap (μ:=volume) (ν:=volume.restrict (Ioc 0 h))
    (f:=fun x v=>F (v,x)) hsw.aemeasurable

theorem heatGridMax_energy {d:ℕ} (h:ℝ) (hh:0<h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (hgi:(∫⁻ x,g x)≠⊤) (B:ℝ≥0∞) (hBfin:B≠⊤) (hB:∀x,g x≤B)
    {p:ℝ} (hp:1<p):
    ∫⁻ x,heatGridMax h g x^p≤ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p) := by
  let C:=ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p)
  have hm:=timeGridMax_measurable h hg
  calc
    _ ≤ ∫⁻ x,(ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,timeGridMax h g v x^p) := by
      apply lintegral_mono
      intro x
      exact (ENNReal.rpow_le_rpow (heatGridMax_pointwise h hh hg x) (by linarith:0≤p)).trans
        (interval_prob_jensen hh hp (hm.comp (measurable_id.prodMk measurable_const)))
    _ = (ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,∫⁻ x,timeGridMax h g v x^p) := by
      rw [lintegral_const_mul' _ _ (by simp [hh])]
      have hsw:=time_space_swap h (fun z:ℝ×HSpace d=>timeGridMax h g z.1 z.2 ^ p) (hm.pow_const p)
      rw [hsw]
    _ ≤ (ENNReal.ofReal h)⁻¹*(∫⁻ v in Ioc 0 h,C) := by
      apply mul_le_mul_left'
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0:0≤v:=hv.1.le
      rw [lintegral_congr (fun x=>congrArg (fun z:ℝ≥0∞=>z^p) (timeGridMax_eq h v hh.le hv0 hg x))]
      apply (discreteHeatMaxAll_energy h hh.le (heatPos_measurable v hg)
        (by rw [heatPos_preserves_mass _ hv0 hg];exact hgi) B hBfin (heatPos_bounded _ hv0 B hB) hp).trans
      exact mul_le_mul_left' (heatPos_contracts_energy _ _ hv0 hp hg) _
    _ = C := by
      rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm C,← mul_assoc,
        ENNReal.inv_mul_cancel (by simp [hh]) ENNReal.ofReal_ne_top,one_mul]

end
end R263
