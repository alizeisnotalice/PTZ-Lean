import Directional.ActualFixedAxis
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Equality on almost all ambient points gives equality of all
real-radius maximal averages on almost all parallel lines. -/
theorem actual_single_axis_ae_invariant (μ:Measure V) [μ.IsAddHaarMeasure]
    (u:V) {f g:V→ℝ≥0∞} (hfg:f=ᵐ[μ]g):
    lineMax {u} f=ᵐ[μ]lineMax {u} g:=by
  by_cases hu:u=0
  · subst u
    simpa only [funext (lineMax_singleton_zero f),funext (lineMax_singleton_zero g)] using hfg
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
  let F:ℝ×H→ℝ≥0∞:=fun z=>f (T.symm z)
  let G:ℝ×H→ℝ≥0∞:=fun z=>g (T.symm z)
  have hFG':F=ᵐ[μ']G:=by
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=g (T.symm (T x))
    simpa only [LinearEquiv.symm_apply_apply] using hfg
  have hFG:F=ᵐ[ρ]G:=by rw [he] at hFG';exact (Measure.ae_smul_measure_iff hc.ne').mp hFG'
  have hFGswap:(fun z:H×ℝ=>F (z.2,z.1))=ᵐ[ν.prod volume](fun z=>G (z.2,z.1)):=
    hFG.comp_tendsto Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae
  have hslice:∀ᵐ z ∂ν, (fun t=>F (t,z))=ᵐ[volume](fun t=>G (t,z)):=
    Measure.ae_ae_of_ae_prod hFGswap
  have hz:∀ᵐ z:ℝ×H ∂ρ,(fun t=>F (t,z.2))=ᵐ[volume](fun t=>G (t,z.2)):=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hslice
  have hM:∀ᵐ z:ℝ×H ∂ρ,lineMax {u} f (T.symm z)=lineMax {u} g (T.symm z):=by
    filter_upwards [hz] with z hz
    rcases z with ⟨x,z⟩
    rw [chartSplit_line u hu f x z,chartSplit_line u hu g x z,realCentered_ae_invariant hz]
  have hM':∀ᵐ z:ℝ×H ∂μ',lineMax {u} f (T.symm z)=lineMax {u} g (T.symm z):=by
    rw [he];exact (Measure.ae_smul_measure_iff hc.ne').mpr hM
  have H0:=e.measurableEmbedding.ae_map_iff.mp hM'
  change ∀ᵐ x ∂μ,lineMax {u} f (T.symm (T x))=lineMax {u} g (T.symm (T x)) at H0
  simpa only [LinearEquiv.symm_apply_apply] using H0

lemma lineMax_as_singletons (S:Set V) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x=⨆ u:S,lineMax {u.val} f x:=by simp_rw [lineMax_singleton];rfl

theorem actual_countable_axis_ae_invariant (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {f g:V→ℝ≥0∞} (hfg:f=ᵐ[μ]g):
    lineMax S f=ᵐ[μ]lineMax S g:=by
  letI :Countable S:=hS
  have H:∀ u:S,lineMax {u.val} f=ᵐ[μ]lineMax {u.val} g:=
    fun u=>actual_single_axis_ae_invariant μ u.val hfg
  filter_upwards [ae_all_iff.mpr H] with x hx
  rw [lineMax_as_singletons,lineMax_as_singletons]
  exact iSup_congr hx

theorem actual_lineMax_countable_aeMeasurable (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {f:V→ℝ≥0∞} (hf:AEMeasurable f μ):
    AEMeasurable (lineMax S f) μ:=by
  exact (actual_lineMax_countable_measurable S hS hf.measurable_mk).aemeasurable.congr
    (actual_countable_axis_ae_invariant μ hS hf.ae_eq_mk).symm

lemma lineMax_as_finite (S:Set V) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x=⨆ W:Finset S,lineMax (↑(finiteAxes W):Set V) f x:=by
  classical
  apply le_antisymm
  · unfold lineMax
    apply iSup_le
    intro u
    apply iSup_le
    intro t
    let W:Finset S:={u}
    have hm:u.val∈finiteAxes W:=Finset.mem_map.mpr ⟨u,Finset.mem_singleton_self _,rfl⟩
    exact (lineAverage_le _ f x hm t.property).trans (le_iSup (fun W:Finset S=>lineMax (↑(finiteAxes W):Set V) f x) W)
  · exact iSup_le (fun W=>lineMax_mono (finiteAxes_subset W) _ _)

lemma ennreal_rpow_isup {I:Type*} (a:I→ℝ≥0∞) {p:ℝ} (hp:0<p):
    (⨆ i,a i)^p=⨆ i,(a i)^p:=by
  apply le_antisymm
  · let b:=⨆ i,a i^p
    have hi:∀ i,a i≤b^p⁻¹:=by
      intro i
      exact (ENNReal.le_rpow_inv_iff hp).mpr (le_iSup (fun i=>a i^p) i)
    exact (ENNReal.le_rpow_inv_iff hp).mp (iSup_le hi)
  · exact iSup_le (fun i=>ENNReal.rpow_le_rpow (le_iSup a i) hp.le)

theorem actual_countable_strong_line (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {p C:ℝ}(hp:0<p) (hw:UniformStrongLine μ S p C):
    StrongEnergy (lineMax S) μ p C:=by
  classical
  letI :Countable S:=hS
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable μ hS hf,?_⟩
  let F:Finset S→V→ℝ≥0∞:=fun W x=>lineMax (↑(finiteAxes W):Set V) f x^p
  have hF:∀ W,AEMeasurable (F W) μ:=fun W=>ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
    (hw (finiteAxes W) (finiteAxes_subset W) f hf hfE).1
  have hD:Directed (·≤·) F:=by
    intro W Z
    exact ⟨W∪Z,fun x=>ENNReal.rpow_le_rpow (lineMax_mono (finiteAxes_mono Finset.subset_union_left) _ _) hp.le,
      fun x=>ENNReal.rpow_le_rpow (lineMax_mono (finiteAxes_mono Finset.subset_union_right) _ _) hp.le⟩
  have hEq:(fun x=>lineMax S f x^p)=(fun x=>⨆ W,F W x):=by
    funext x;rw [lineMax_as_finite,ennreal_rpow_isup _ hp]
  rw [hEq,lintegral_iSup_directed hF hD]
  exact iSup_le (fun W=>(hw (finiteAxes W) (finiteAxes_subset W) f hf hfE).2)
end
end Directional
