import R248.ActualCubeCurvature

/-! Entire true cube curvature budget over all coordinates and all
positive times up to one, by actual source fiber Fubini. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def cubeUniformEnergy {d:ℕ} (q:R245.HeatSpace d→ℝ):ℝ≥0∞:=
  ∫⁻ y,ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2)
def intervalHardyConstant:ℝ≥0∞:=
  ENNReal.ofReal (nearWeightConstant⁻¹)*(1/2)+(ENNReal.ofReal hardyExteriorConstant*48)*2

theorem uniformInterval_energy_eq (q:ℝ→ℝ) (hq:Measurable q):
    ∫⁻ y,ENNReal.ofReal (uniformInterval y)*ENNReal.ofReal (q y^2)=
      (1/2:ℝ≥0∞)*intervalInputEnergy (fun y=>(q y:ℂ)):=by
  have H:(fun y=>ENNReal.ofReal (uniformInterval y)*ENNReal.ofReal (q y^2))=
    intervalI.indicator (fun y=>(1/2:ℝ≥0∞)*ENNReal.ofReal ‖(q y:ℂ)‖^2):=by
    funext y
    unfold uniformInterval
    by_cases hy:y∈intervalI
    · simp only [indicator_of_mem hy,Complex.norm_real,Real.norm_eq_abs]
      rw [←ENNReal.ofReal_pow (abs_nonneg _),sq_abs,
        show ENNReal.ofReal (1/2)= (1/2:ℝ≥0∞) by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num]
    · simp [hy]
  rw [H,lintegral_indicator (show MeasurableSet intervalI from measurableSet_Icc),lintegral_const_mul]
  · exact rfl
  · exact ((Complex.measurable_ofReal.comp hq).norm.ennreal_ofReal.pow_const (2:ℕ))

theorem cubeUniformEnergy_split {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):
    cubeUniformEnergy q=(1/2:ℝ≥0∞)*
      ∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v)*
        intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ)):=by
  let E:=splitCoord i
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  unfold cubeUniformEnergy
  rw [←hE.lintegral_comp_emb E.symm.measurableEmbedding
    (fun y=>ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2))]
  have hF:Measurable (fun p:ℝ×R245.HeatSpace n=>ENNReal.ofReal (cubeUniform (E.symm p))*ENNReal.ofReal (q (E.symm p)^2)):=
    (((cubeUniform_measurable _).comp E.symm.measurable).ennreal_ofReal).mul
      (((hq.comp E.symm.measurable).pow_const (2:ℕ)).ennreal_ofReal)
  rw [lintegral_prod_symm _ hF.aemeasurable]
  have hEq:∀ v:R245.HeatSpace n,(∫⁻ u:ℝ,ENNReal.ofReal (cubeUniform (E.symm (u,v)))*ENNReal.ofReal (q (E.symm (u,v))^2))=
      (1/2:ℝ≥0∞)*(ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=by
    intro v
    have he:∀ u:ℝ,cubeUniform (E.symm (u,v))=uniformInterval u*cubeUniform v:=fun u=>cubeUniform_split i u v
    simp_rw [he,ENNReal.ofReal_mul (uniformInterval_nonneg _)]
    have H:∀ u:ℝ,(ENNReal.ofReal (uniformInterval u)*ENNReal.ofReal (cubeUniform v))*ENNReal.ofReal (q (E.symm (u,v))^2)=
      ENNReal.ofReal (cubeUniform v)*(ENNReal.ofReal (uniformInterval u)*ENNReal.ofReal ((fiberInput i q v u)^2)):=by
      intro u;unfold fiberInput E;ring
    simp_rw [H]
    rw [lintegral_const_mul _ ((uniformInterval_measurable.ennreal_ofReal).mul (((fiberInput_measurable i hq v).pow_const (2:ℕ)).ennreal_ofReal)),
      uniformInterval_energy_eq _ (fiberInput_measurable i hq v)]
    ring
  simp_rw [hEq]
  apply lintegral_const_mul
  have hf:Measurable (fun p:R245.HeatSpace n×ℝ=>ENNReal.ofReal (cubeUniform p.1)*
      ENNReal.ofReal ‖(fiberInput i q p.1 p.2:ℂ)‖^2):=by
    let F:R245.HeatSpace n×ℝ→R245.HeatSpace (n+1):=fun p=>(splitCoord i).symm (p.2,p.1)
    have hF:Measurable F:=(splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst)
    have hm:Measurable (fun p:R245.HeatSpace n×ℝ=>fiberInput i q p.1 p.2):=hq.comp hF
    exact (((cubeUniform_measurable n).comp measurable_fst).ennreal_ofReal).mul
      ((Complex.measurable_ofReal.comp hm).norm.ennreal_ofReal.pow_const (2:ℕ))
  have hInt:Measurable (fun v:R245.HeatSpace n=>∫⁻ u in intervalI,ENNReal.ofReal (cubeUniform v)*
      ENNReal.ofReal ‖(fiberInput i q v u:ℂ)‖^2):=hf.lintegral_prod_right' (ν:=volume.restrict intervalI)
  have hEq2:∀ v:R245.HeatSpace n,(∫⁻ u in intervalI,ENNReal.ofReal (cubeUniform v)*
      ENNReal.ofReal ‖(fiberInput i q v u:ℂ)‖^2)=ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ)):=by
    intro v
    unfold intervalInputEnergy
    exact lintegral_const_mul _ ((Complex.measurable_ofReal.comp (fiberInput_measurable i hq v)).norm.ennreal_ofReal.pow_const (2:ℕ))
  simpa only [hEq2] using hInt

theorem cubeCurvature_budget {n:ℕ} (i:Fin (n+1)) {q:R245.HeatSpace (n+1)→ℝ}
    (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    ∫⁻ t in Ioc 0 1,∫⁻ x:R245.HeatSpace (n+1),cubeCurvatureDensity t i q x≤
      intervalHardyConstant*cubeUniformEnergy q:=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  let V:=R245.HeatSpace n
  let F:ℝ→ℝ→V→ℝ≥0∞:=fun t s v=>if 0<t then
    ENNReal.ofReal (cubeUniform v)*ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0
  have hFm:Measurable (fun p:ℝ×ℝ×V=>F p.1 p.2.1 p.2.2):=by
    have H:=(((cubeUniform_measurable n).comp (measurable_snd.comp measurable_snd)).ennreal_ofReal).mul
      (normalizedCurvatureDensity_measurable i hq)
    convert H using 1
    funext p
    unfold F
    by_cases ht:0<p.1 <;> simp [ht]
  calc
    _≤∫⁻ t,∫⁻ s:ℝ,∫⁻ v:V,F t s v ∂volume ∂volume ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have H:=cubeCurvature_fixedTime_le i ht.1 hq hM hb
      simpa [F,ht.1] using H
    _=∫⁻ v:V,∫⁻ t,∫⁻ s:ℝ,F t s v ∂volume ∂μ:=by
      have hInner:∀ t:ℝ,(∫⁻ s:ℝ,∫⁻ v:V,F t s v)=∫⁻ v:V,∫⁻ s:ℝ,F t s v:=by
        intro t
        exact lintegral_lintegral_swap (hFm.comp (show Measurable (fun p:ℝ×V=>(t,p)) from measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hInner]
      have hmap:Measurable (fun p:(ℝ×V)×ℝ=>(p.1.1,(p.2,p.1.2))):=
        (measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      have hG:Measurable (fun p:(ℝ×V)×ℝ=>F p.1.1 p.2 p.1.2):=hFm.comp hmap
      exact lintegral_lintegral_swap (hG.lintegral_prod_right' (ν:=volume)).aemeasurable
    _≤∫⁻ v:V,ENNReal.ofReal (cubeUniform v)*((intervalHardyConstant/2)*
        intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=by
      apply lintegral_mono
      intro v
      have hM' := normalized_interval_curvature_budget (fiberInput_measurable i hq v) hM (fun u=>hb _)
      have hMeas:Measurable (fun p:ℝ×ℝ=>if 0<p.1 then ENNReal.ofReal (intervalDensity p.1 p.2*posteriorCurvature p.1 p.2*(fiberMean i p.1 p.2 q v)^2) else 0):=
        (normalizedCurvatureDensity_measurable i hq).comp (show Measurable (fun p:ℝ×ℝ=>(p.1,(p.2,v))) from measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have he:∀ t s,F t s v=ENNReal.ofReal (cubeUniform v)*
        (if 0<t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=by
        intro t s;unfold F;by_cases ht:0<t <;> simp [ht]
      have hInner:∀ t:ℝ,(∫⁻ s:ℝ,F t s v)=ENNReal.ofReal (cubeUniform v)*
          (∫⁻ s:ℝ,if 0<t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=by
        intro t
        rw [show (fun s:ℝ=>F t s v)=fun s=>ENNReal.ofReal (cubeUniform v)*
          (if 0<t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0) from funext (he t)]
        have hS:Measurable (fun s:ℝ=>if 0<t then ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2) else 0):=
          hMeas.comp (show Measurable (fun s:ℝ=>(t,s)) from measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hS
      simp_rw [hInner]
      rw [lintegral_const_mul _ (hMeas.lintegral_prod_right' (ν:=volume))]
      apply mul_le_mul_left'
      apply le_trans _ hM'
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [if_pos ht.1,fiberMean]; exact le_rfl
    _=_:=by
      rw [cubeUniformEnergy_split i hq]
      -- Reassociate the fixed scalar and pull it outside the integral.
      have H:(fun v:V=>ENNReal.ofReal (cubeUniform v)*((intervalHardyConstant/2)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))))=
        fun v=>(intervalHardyConstant/2)*(ENNReal.ofReal (cubeUniform v)*intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=funext fun v=>by ring
      rw [H,lintegral_const_mul]
      · simp only [div_eq_mul_inv,one_mul,mul_assoc]; rfl
      · have hqM:Measurable (fun p:V×ℝ=>fiberInput i q p.1 p.2):=hq.comp
          ((splitCoord i).symm.measurable.comp (measurable_snd.prodMk measurable_fst))
        have hM:Measurable (fun v:V=>intervalInputEnergy (fun u=>(fiberInput i q v u:ℂ))):=
          ((Complex.measurable_ofReal.comp hqM).norm.ennreal_ofReal.pow_const (2:ℕ)).lintegral_prod_right' (ν:=volume.restrict intervalI)
        exact (cubeUniform_measurable n).ennreal_ofReal.mul hM

end
end R248.Actual
