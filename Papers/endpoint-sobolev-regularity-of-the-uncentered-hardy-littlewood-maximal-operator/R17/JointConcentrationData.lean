import R17.ActualMaxDerivativeSelection
import R17.ActualWhitneyStrictGap
import R17.CompactConcentrationBudget
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Data for the extracted actual Sobolev subsequence. The only
convergence supplied here is input W11 convergence and the independently
proved almost-everywhere convergence of the actual output gradients. -/
structure JointConcentrationData (a A:ℝ) where
  α:ℝ
  αj:ℕ→ℝ
  haα:a≤α
  hαA:α≤A
  haj:∀j,a≤αj j
  hAj:∀j,αj j≤A
  hαT:Tendsto αj atTop (𝓝 α)
  g:X d→ℝ
  gj:ℕ→X d→ℝ
  F:X d→X d
  Fj:ℕ→X d→X d
  H:X d→X d
  Hj:ℕ→X d→X d
  hg:Integrable g volume
  hgj:∀j,Integrable (gj j) volume
  hm:Measurable g
  hmj:∀j,Measurable (gj j)
  hN:∀x,0≤g x
  hNj:∀j x,0≤gj j x
  hF:WeakGradient g F
  hFj:∀j,WeakGradient (gj j) (Fj j)
  hmF:Measurable F
  hmFj:∀j,Measurable (Fj j)
  hUloc:LocallyIntegrable (actualMaxReal α g) volume
  hUlocj:∀j,LocallyIntegrable (actualMaxReal (αj j) (gj j)) volume
  hH:WeakGradient (actualMaxReal α g) H
  hHj:∀j,WeakGradient (actualMaxReal (αj j) (gj j)) (Hj j)
  hmH:Measurable H
  hmHj:∀j,Measurable (Hj j)
  hgT:Tendsto (fun j=>∫x,|gj j x-g x| ∂volume) atTop (𝓝 0)
  hFT:Tendsto (fun j=>∫x,‖Fj j x-F x‖ ∂volume) atTop (𝓝 0)
  hHT:∀ᵐx ∂(volume:Measure (X d)),Tendsto (fun j=>Hj j x) atTop (𝓝 (H x))

namespace JointConcentrationData
variable {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

def inputPolar:PolarGradient univ P.g:=densityPolar volume P.F P.hmF P.hF.1 P.hF.2
def inputPolarj (j:ℕ):PolarGradient univ (P.gj j):=
  densityPolar volume (P.Fj j) (P.hmFj j) (P.hFj j).1 (P.hFj j).2
def outputPolar:PolarGradient univ (actualMaxReal P.α P.g):=densityPolar volume P.H P.hmH P.hH.1 P.hH.2
def outputPolarj (j:ℕ):PolarGradient univ (actualMaxReal (P.αj j) (P.gj j)):=
  densityPolar volume (P.Hj j) (P.hmHj j) (P.hHj j).1 (P.hHj j).2
def inputMass:Measure (X d):=P.inputPolar.mass
def inputMassj(j:ℕ):Measure (X d):=(P.inputPolarj j).mass
def outputMassj(j:ℕ):Measure (X d):=(P.outputPolarj j).mass
def errorMass(j:ℕ):Measure (X d):=vectorDensity volume (fun x=>P.Hj j x-P.H x)
def smallerSet (j k:ℕ):Set (X d):={x|largeMax (P.αj j) (R136.dyadicRadius k) (P.gj j) x<actualMaxReal (P.αj j) (P.gj j) x}
lemma inputMass_finite:IsFiniteMeasure P.inputMass:=⟨P.inputPolar.finite⟩
lemma inputMass_ac:P.inputMass≪volume:=withDensity_absolutelyContinuous _ _
lemma outputMassj_ac(j:ℕ):P.outputMassj j≪volume:=withDensity_absolutelyContinuous _ _
lemma inputMass_apply {E:Set (X d)}(hE:MeasurableSet E):P.inputMass E=∫⁻x in E,ENNReal.ofReal ‖P.F x‖:=withDensity_apply _ hE
lemma inputMassj_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.inputMassj j E=∫⁻x in E,ENNReal.ofReal ‖P.Fj j x‖:=withDensity_apply _ hE
lemma outputMassj_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.outputMassj j E=∫⁻x in E,ENNReal.ofReal ‖P.Hj j x‖:=withDensity_apply _ hE
lemma errorMass_apply(j:ℕ){E:Set (X d)}(hE:MeasurableSet E):P.errorMass j E=∫⁻x in E,ENNReal.ofReal ‖P.Hj j x-P.H x‖:=withDensity_apply _ hE

lemma inputMass_stable:
    ∀ε:ℝ,0<ε→∀ᶠj:ℕ in atTop,∀E:Set (X d),P.inputMassj j E≤P.inputMass E+ENNReal.ofReal ε:=by
  intro ε hε
  filter_upwards [P.hFT.eventually (Iio_mem_nhds hε)] with j hj E
  let D:=vectorDensity volume (fun x=>P.Fj j x-P.F x)
  have hD:P.inputMassj j≤P.inputMass+D:=by
    change volume.withDensity (fun x=>ENNReal.ofReal ‖P.Fj j x‖)≤
      volume.withDensity (fun x=>ENNReal.ofReal ‖P.F x‖)+volume.withDensity (fun x=>ENNReal.ofReal ‖P.Fj j x-P.F x‖)
    rw [←withDensity_add_left (P.hmF.norm.ennreal_ofReal)]
    apply withDensity_mono
    apply Eventually.of_forall
    intro x
    change ENNReal.ofReal ‖P.Fj j x‖≤ENNReal.ofReal ‖P.F x‖+ENNReal.ofReal ‖P.Fj j x-P.F x‖
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by
      have H:=norm_add_le (P.Fj j x-P.F x) (P.F x)
      rw [sub_add_cancel] at H
      linarith)
  have hI:Integrable (fun x=>‖P.Fj j x-P.F x‖) volume:=((P.hFj j).1.sub P.hF.1).norm
  have hDE:D univ≤ENNReal.ofReal ε:=by
    unfold D vectorDensity
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hj.le
  exact (hD E).trans (by rw [Measure.add_apply];exact add_le_add_left ((measure_mono (subset_univ _)).trans hDE) _)

lemma inputMassj_total_uniform:
    ∃B:ℝ,0≤B∧∀j,(P.inputMassj j univ).toReal≤B:=by
  obtain ⟨M,hM⟩:=P.hFT.bddAbove_range
  let B:=max M 0+∫x,‖P.F x‖
  have hB:0≤B:=add_nonneg (le_max_right _ _) (integral_nonneg fun _=>norm_nonneg _)
  refine ⟨B,hB,?_⟩
  intro j
  rw [P.inputMassj_apply j MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((P.hFj j).1.norm) (Eventually.of_forall fun _=>norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  have H:(∫x,‖P.Fj j x‖)≤∫x,‖P.Fj j x-P.F x‖+‖P.F x‖:=by
    apply integral_mono (P.hFj j).1.norm (((P.hFj j).1.sub P.hF.1).norm.add P.hF.1.norm)
    intro x
    have H:=norm_add_le (P.Fj j x-P.F x) (P.F x)
    rwa [sub_add_cancel] at H
  have hInt:(∫x,‖P.Fj j x-P.F x‖+‖P.F x‖)=(∫x,‖P.Fj j x-P.F x‖)+(∫x,‖P.F x‖):=
    integral_add ((P.hFj j).1.sub P.hF.1).norm P.hF.1.norm
  rw [hInt] at H
  exact H.trans (add_le_add_right ((hM (mem_range_self j)).trans (le_max_left _ _)) _)

lemma smallerSet_measurable (ha:0<a)(j k:ℕ):MeasurableSet (P.smallerSet j k):=
  measurableSet_lt (largeMax_lipschitz (R136.dyadicRadius_pos k) (ha.le.trans (P.haj j)) (P.hgj j) (P.inputPolarj j)).continuous.measurable
    (actualMaxReal_measurable (ha.le.trans (P.haj j)) (P.gj j))

lemma actual_selection (ha:0<a)(j:ℕ):ActualTailMaximizerData (P.αj j) (P.gj j) (P.Hj j):=
  actual_max_gradient_selection (P.hgj j) (P.hmj j) (P.hNj j) (P.hFj j) (P.hmFj j)
    (ha.trans_le (P.haj j)) (P.hUlocj j) (P.hHj j) (P.hmHj j)

/-- Uniform large branch bound from actual Lipschitz/pointwise contact
at each fixed dyadic cutoff. -/
lemma large_branch_uniform (ha:0<a)(k:ℕ):
    ∃ B:ℝ,0≤B ∧∀j:ℕ,∀ᵐx ∂volume,x∉P.smallerSet j k→‖P.Hj j x‖≤B:=by
  obtain ⟨M,hM,hMt⟩:=P.inputMassj_total_uniform
  let t:=R136.dyadicRadius k
  let v:ℝ:=(volume (ball (0:X d) t)).toReal
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ (R136.dyadicRadius_pos k)).ne' measure_ball_lt_top.ne
  refine ⟨M/v,div_nonneg hM hv.le,?_⟩
  intro j
  let α:=P.αj j
  let g:=P.gj j
  have hα:0<α:=ha.trans_le (P.haj j)
  have hContact:=large_contact_gradient (P.hgj j) (P.hNj j) (P.hFj j) (P.hmFj j) hα
    (P.hUlocj j) (P.hHj j) (P.hmHj j)
  have hFin:=posMax_nonnegative_ae_finite hα.le (P.hgj j) (P.hNj j)
  filter_upwards [hContact,hFin] with x hx hf hE
  have hEq:actualMaxReal α g x=largeMax α t g x:=by
    apply le_antisymm (le_of_not_gt hE)
    exact largeMax_le_posMax (R136.dyadicRadius_pos k) hα.le (P.hgj j) (P.hNj j) x hf
  rw [(hx k hEq).2,bv_gradient_norm]
  have H:=norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (largeMax_lipschitz (R136.dyadicRadius_pos k) hα.le (P.hgj j) (P.inputPolarj j))
  exact H.trans (div_le_div_of_nonneg_right (hMt j) hv.le)

/-- The source min-error remainder and the large-radius branch vanish
on any fixed compact, by the actual a.e gradient convergence and the
uniform large-branch gradient bound. Gives one eventual error budget
simultaneously on every measurable subset of that compact. -/
theorem error_split_eventually (ha:0<a)(k:ℕ)(K:Set (X d))(hK:IsCompact K){η:ℝ}(hη:0<η):
    ∀ᶠj:ℕ in atTop,∀E:Set (X d),MeasurableSet E→E⊆K→
      P.errorMass j E≤P.outputMassj j (E∩P.smallerSet j k)+ENNReal.ofReal η:=by
  obtain ⟨B,hB,hBt⟩:=P.large_branch_uniform ha k
  let e:=fun j x=>ENNReal.ofReal ‖P.Hj j x-P.H x‖
  let m:=fun j x=>ENNReal.ofReal (min ‖P.Hj j x-P.H x‖ ‖P.H x‖)
  let l:=fun j x=>(P.smallerSet j k)ᶜ.indicator (e j) x
  have heM(j:ℕ):Measurable (e j):=((P.hmHj j).sub P.hmH).norm.ennreal_ofReal
  have hmM(j:ℕ):Measurable (m j):=(((P.hmHj j).sub P.hmH).norm.min P.hmH.norm).ennreal_ofReal
  have hlM(j:ℕ):Measurable (l j):=(heM j).indicator (P.smallerSet_measurable ha j k).compl
  have hT:∀ᵐx∂volume,Tendsto (fun j=>e j x) atTop (𝓝 0):=by
    filter_upwards [P.hHT] with x hx
    have H: Tendsto (fun j=>‖P.Hj j x-P.H x‖) atTop (𝓝 0):=by simpa using (hx.sub (tendsto_const_nhds (x:=P.H x))).norm
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  have hmT:∀ᵐx ∂(volume:Measure (X d)).restrict K,Tendsto (fun j=>m j x) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae hT] with x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>zero_le _) (fun j=>ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hlT:∀ᵐx ∂(volume:Measure (X d)).restrict K,Tendsto (fun j=>l j x) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_of_ae hT] with x hx
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>zero_le _) (fun j=>by
      unfold l
      by_cases h:x∈(P.smallerSet j k)ᶜ <;>simp [h])
  have hmi:∫⁻x in K,ENNReal.ofReal ‖P.H x‖≠⊤:=
    by
      rw [←ofReal_integral_eq_lintegral_ofReal (P.hH.1.norm.integrableOn (s:=K)) (Eventually.of_forall fun _=>norm_nonneg _)]
      exact ENNReal.ofReal_ne_top
  have hmLimit:Tendsto (fun j=>∫⁻x in K,m j x) atTop (𝓝 0):=by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (fun x=>ENNReal.ofReal ‖P.H x‖) hmM
      (fun j=>Eventually.of_forall fun x=>ENNReal.ofReal_le_ofReal (min_le_right _ _)) hmi hmT
  have hDom:Integrable (fun x=>B+‖P.H x‖) ((volume:Measure (X d)).restrict K):=
    (integrableOn_const (C:=B) (hs:=hK.measure_lt_top.ne)).add P.hH.1.norm.integrableOn
  have hDi:∫⁻x in K,ENNReal.ofReal (B+‖P.H x‖)≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hDom (Eventually.of_forall fun _=>by positivity)]
    exact ENNReal.ofReal_ne_top
  have hlLimit:Tendsto (fun j=>∫⁻x in K,l j x) atTop (𝓝 0):=by
    rw [←show (∫⁻ _x in K,(0:ℝ≥0∞))=0 by simp]
    apply tendsto_lintegral_of_dominated_convergence (fun x=>ENNReal.ofReal (B+‖P.H x‖)) hlM
    · intro j
      filter_upwards [ae_restrict_of_ae (hBt j)] with x hx
      by_cases h:x∈(P.smallerSet j k)ᶜ
      · unfold l e
        rw [indicator_of_mem h]
        exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add_right (hx h) _))
      · simp [l,h]
    · exact hDi
    · exact hlT
  have hRem:Tendsto (fun j=>(∫⁻x in K,m j x)+(∫⁻x in K,l j x)) atTop (𝓝 0):=by simpa using hmLimit.add hlLimit
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hRem (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)] with j hj E hE hEK
  rw [P.errorMass_apply j hE,P.outputMassj_apply j (hE.inter (P.smallerSet_measurable ha j k))]
  have hP:∀x,e j x≤(P.smallerSet j k).indicator (fun x=>ENNReal.ofReal ‖P.Hj j x‖) x+m j x+l j x:=by
    intro x
    by_cases hx:x∈P.smallerSet j k
    · rw [indicator_of_mem hx]
      have hnot:x∉(P.smallerSet j k)ᶜ:=fun h=>h hx
      unfold l
      rw [indicator_of_notMem hnot,add_zero]
      unfold e m
      rw [←ENNReal.ofReal_add (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      rw [add_min]
      exact le_min (by linarith [norm_nonneg (P.Hj j x)]) (norm_sub_le _ _)
    · unfold l
      rw [indicator_of_mem (show x∈(P.smallerSet j k)ᶜ from hx),indicator_of_notMem hx,zero_add]
      exact le_add_left le_rfl
  calc
    _≤∫⁻x in E,(P.smallerSet j k).indicator (fun x=>ENNReal.ofReal ‖P.Hj j x‖) x+m j x+l j x:=lintegral_mono hP
    _=(∫⁻x in E∩P.smallerSet j k,ENNReal.ofReal ‖P.Hj j x‖)+
       ((∫⁻x in E,m j x)+(∫⁻x in E,l j x)):=by
      rw [lintegral_add_left (((P.hmHj j).norm.ennreal_ofReal.indicator (P.smallerSet_measurable ha j k)).add (hmM j)),
        lintegral_add_left ((P.hmHj j).norm.ennreal_ofReal.indicator (P.smallerSet_measurable ha j k)),
        lintegral_indicator (P.smallerSet_measurable ha j k),Measure.restrict_restrict (P.smallerSet_measurable ha j k),inter_comm E,
        add_assoc]
    _≤_:=add_le_add_left ((add_le_add (lintegral_mono' (Measure.restrict_mono hEK le_rfl) le_rfl)
      (lintegral_mono' (Measure.restrict_mono hEK le_rfl) le_rfl)).trans hj) _

end JointConcentrationData
end
end R17
