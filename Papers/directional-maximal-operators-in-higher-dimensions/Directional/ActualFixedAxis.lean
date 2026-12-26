import Directional.ActualLineMeasurable
import Directional.ActualStrongToWeak
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma lineMax_singleton_zero (f:V→ℝ≥0∞) (x:V):
    lineMax ({0}:Set V) f x=f x:=by
  rw [lineMax_singleton]
  have h (t:{r:ℝ//0<r}):lineAverage f x 0 t.val=f x:=by
    unfold lineAverage
    simp only [smul_zero,add_zero,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
    rw [show t.val-(-t.val)=2*t.val by ring]
    have hT:0<ENNReal.ofReal (2*t.val):=ENNReal.ofReal_pos.mpr (by linarith [t.property])
    rw [mul_comm (f x),ENNReal.inv_mul_cancel_left hT.ne' ENNReal.ofReal_ne_top]
  simp_rw [h,iSup_const]

lemma chartSplit_self (u:V) (hu:u≠0):
    chartSplit (axialForm u) u (axialForm_self hu) u=(1,0):=by
  apply Prod.ext
  · exact axialForm_self hu
  · apply Subtype.ext
    change u-axialForm u u•u=0
    rw [axialForm_self hu,one_smul,sub_self]

lemma chartSplit_line (u:V) (hu:u≠0) (f:V→ℝ≥0∞) (x:ℝ)
    (z:LinearMap.ker (axialForm u)):
    lineMax {u} f ((chartSplit (axialForm u) u (axialForm_self hu)).symm (x,z))=
      realCentered (fun t=>f ((chartSplit (axialForm u) u (axialForm_self hu)).symm (t,z))) x:=by
  let T:=chartSplit (axialForm u) u (axialForm_self hu)
  rw [lineMax_singleton]
  unfold realCentered
  apply iSup_congr
  intro t
  unfold lineAverage
  congr 1
  apply lintegral_congr
  intro s
  congr 1
  have huT:T u=(1,0):=chartSplit_self u hu
  have huS:T.symm (1,0)=u:=by rw [←huT,LinearEquiv.symm_apply_apply]
  change T.symm (x,z)+s•u=T.symm (x+s•1,z)
  calc
    T.symm (x,z)+s•u=T.symm (x,z)+s•T.symm (1,0):=congrArg (fun t:V=>T.symm (x,z)+s•t) huS.symm
    _=T.symm (x+s•1,z):=by
      rw [←map_smul,←map_add]
      congr 1
      simp


/-- The true noncenter-degenerate one-axis Euclidean maximal estimate under
any Haar normalization; the input may be only AE measurable. -/
theorem actual_single_axis_strong (μ:Measure V) [μ.IsAddHaarMeasure]
    (u:V) {p:ℝ} (hp:1<p):
    StrongEnergy (lineMax {u}) μ p (realStrongC p):=by
  classical
  intro f hf hfin
  by_cases hu:u=0
  · subst u
    have he:lineMax ({0}:Set V) f=f:=funext (lineMax_singleton_zero f)
    rw [he]
    refine ⟨hf,?_⟩
    have hC:1≤ENNReal.ofReal ((realStrongC p)^p):=by
      rw [realStrongC_power hp]
      unfold ballStrongC
      norm_num only [Nat.cast_one,one_mul,mul_one,zero_add]
      apply ENNReal.one_le_ofReal.mpr
      have hpp:1≤(2:ℝ)^(p-1):=Real.one_le_rpow (by norm_num) (by linarith)
      apply (le_div_iff₀ (show 0<p-1 by linarith)).mpr
      have hprod:p≤p*2^(p-1):=by nth_rw 1 [←mul_one p];exact mul_le_mul_of_nonneg_left hpp (by linarith)
      nlinarith
    simpa using mul_le_mul_right' hC (∫⁻ x,f x^p ∂μ)
  let H:=LinearMap.ker (axialForm u)
  let ν:Measure H:=Measure.addHaar
  let ρ:Measure (ℝ×H):=volume.prod ν
  letI : ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI : ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let T:=chartSplit (axialForm u) u (axialForm_self hu)
  let L:=T.toContinuousLinearEquiv
  let μ':Measure (ℝ×H):=μ.map L
  letI : μ'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L μ
  let c:=Measure.addHaarScalarFactor μ' ρ
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' ρ
  have he:μ'=c•ρ:=Measure.isAddLeftInvariant_eq_smul μ' ρ
  let e := L.toHomeomorph.toMeasurableEquiv
  have hmap:∀ F:ℝ×H→ℝ≥0∞,(∫⁻ z,F z ∂μ')=(∫⁻ x,F (T x) ∂μ):=fun F=>e.measurableEmbedding.lintegral_map F
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  let F:ℝ×H→ℝ≥0∞:=fun z=>f (T.symm z)
  let G:ℝ×H→ℝ≥0∞:=fun z=>g (T.symm z)
  have hG:Measurable G:=hg.comp L.symm.continuous.measurable
  have hFG':F=ᵐ[μ']G:=by
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=g (T.symm (T x))
    simpa only [LinearEquiv.symm_apply_apply] using hf.ae_eq_mk
  have hFG:F=ᵐ[ρ]G:=by
    rw [he] at hFG'
    exact (Measure.ae_smul_measure_iff hc.ne').mp hFG'
  have hFGswap:(fun z:H×ℝ=>F (z.2,z.1))=ᵐ[ν.prod volume](fun z=>G (z.2,z.1)):=
    hFG.comp_tendsto Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae
  have hslice:∀ᵐ z ∂ν, (fun t=>F (t,z))=ᵐ[volume](fun t=>G (t,z)):=
    Measure.ae_ae_of_ae_prod hFGswap
  let Mf:ℝ×H→ℝ≥0∞:=fun z=>lineMax {u} f (T.symm z)
  let Mg:ℝ×H→ℝ≥0∞:=fun z=>lineMax {u} g (T.symm z)
  have hM:Measurable Mg:=(actual_lineMax_singleton_measurable hg u).comp L.symm.continuous.measurable
  have hMg:∀ z:ℝ×H,Mg z=realCentered (fun t=>G (t,z.2)) z.1:=by
    rintro ⟨x,z⟩;exact chartSplit_line u hu g x z
  have hMf:∀ z:ℝ×H,Mf z=realCentered (fun t=>F (t,z.2)) z.1:=by
    rintro ⟨x,z⟩;exact chartSplit_line u hu f x z
  have hmfg:Mf=ᵐ[ρ]Mg:=by
    have hz:∀ᵐ z:ℝ×H ∂ρ,(fun t=>F (t,z.2))=ᵐ[volume](fun t=>G (t,z.2)):=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hslice
    filter_upwards [hz] with z hz
    rw [hMf,hMg,realCentered_ae_invariant hz]
  have hmfg':Mf=ᵐ[μ']Mg:=by
    rw [he];exact (Measure.ae_smul_measure_iff hc.ne').mpr hmfg
  have hmfgV:lineMax {u} f=ᵐ[μ]lineMax {u} g:=by
    have H:=e.measurableEmbedding.ae_map_iff.mp hmfg'
    change ∀ᵐ x ∂μ,lineMax {u} f (T.symm (T x))=lineMax {u} g (T.symm (T x)) at H
    simpa only [LinearEquiv.symm_apply_apply] using H
  refine ⟨(actual_lineMax_singleton_measurable hg u).aemeasurable.congr hmfgV.symm,?_⟩
  have hE1:(∫⁻ x,lineMax {u} f x^p ∂μ)=(∫⁻ x,lineMax {u} g x^p ∂μ):=lintegral_congr_ae (hmfgV.fun_comp (fun t=>t^p))
  have hE2:(∫⁻ x,f x^p ∂μ)=(∫⁻ x,g x^p ∂μ):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hE1,hE2]
  let A:=ENNReal.ofReal ((realStrongC p)^p)
  have hE: (∫⁻ z,Mg z^p ∂ρ)≤A*(∫⁻ z,G z^p ∂ρ):=by
    have hm1:Measurable (fun z=>Mg z^p):=ENNReal.continuous_rpow_const.measurable.comp hM
    have hm2:Measurable (fun z=>G z^p):=ENNReal.continuous_rpow_const.measurable.comp hG
    rw [show ρ=volume.prod ν from rfl,
      lintegral_prod_symm' (fun z=>Mg z^p) hm1,
      lintegral_prod_symm' (fun z=>G z^p) hm2,
      ←lintegral_const_mul' _ _]
    · apply lintegral_mono
      intro z
      simp_rw [hMg]
      exact actual_realCentered_strong _ (hG.comp (measurable_id.prodMk measurable_const)) hp
    · exact ENNReal.ofReal_ne_top
  have hm (G0:V→ℝ≥0∞):(∫⁻ x,G0 x ∂μ)=c*(∫⁻ z,G0 (T.symm z) ∂ρ):=by
    have H:=hmap (fun z=>G0 (T.symm z))
    simp only [LinearEquiv.symm_apply_apply] at H
    rw [←H,he,lintegral_smul_measure]
    rfl
  rw [hm (fun x=>lineMax {u} g x^p),hm (fun x=>g x^p)]
  change (c:ℝ≥0∞)*(∫⁻ z,Mg z^p ∂ρ) ≤ A*((c:ℝ≥0∞)*(∫⁻ z,G z^p ∂ρ))
  rw [←mul_assoc,mul_comm A (c:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_left' hE _
end
end Directional
