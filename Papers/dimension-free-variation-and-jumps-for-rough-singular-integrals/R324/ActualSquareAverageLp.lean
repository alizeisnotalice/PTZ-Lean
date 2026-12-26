import R324.ActualAdaptiveAllLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I Y E:Type*}[Fintype I][MeasurableSpace Y][NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

def squareMoment (a:I→E)(p:ℝ):ℝ≥0∞:=(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2)
lemma squareMoment_measurable (a:Y→I→E)(ha:∀i,Measurable (fun y=>a y i))(p:ℝ):
    Measurable (fun y=>squareMoment (a y) p):=
  (Finset.measurable_sum _ (fun i _=>((ha i).norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
lemma actual_squareMoment_average (ν:Measure Y)[IsProbabilityMeasure ν]
    (a:Y→I→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {p:ℝ}(hp:1≤p):
    squareMoment (fun i=>∫y,a y i ∂ν) p≤∫⁻y,squareMoment (a y) p ∂ν:=by
  let L:=PiLp (2:ℝ≥0∞) (fun _:I=>E)
  let eqv:L≃L[ℝ](I→E):=PiLp.continuousLinearEquiv 2 ℝ (fun _:I=>E)
  haveI : CompleteSpace L:=(completeSpace_congr (e:=eqv.toEquiv) eqv.isUniformEmbedding).mpr inferInstance
  let f:Y→L:=fun y=>(WithLp.equiv 2 (I→E)).symm (a y)
  let g:L:=(WithLp.equiv 2 (I→E)).symm (fun i=>∫y,a y i ∂ν)
  have hf:Integrable f ν:=by
    have hpi:Integrable a ν:=by
      have he:a=fun y=>∑i:I,Pi.single i (a y i):=by funext y i;simp [Finset.sum_apply,Pi.single_apply]
      rw [he]
      apply integrable_finset_sum
      intro i hi'
      exact ((ContinuousLinearMap.single ℝ (fun _:I=>E) i).integrable_comp (hi i))
    exact eqv.symm.toContinuousLinearMap.integrable_comp hpi
  have hG:g=∫y,f y ∂ν:=by
    apply (WithLp.equiv 2 (I→E)).injective
    funext i
    exact (PiLp.proj (𝕜:=ℝ) 2 (fun _:I=>E) i).integral_comp_comm hf
  have he:∀(u:L)(p:ℝ),squareMoment ((WithLp.equiv 2 (I→E)) u) p=(ENNReal.ofReal ‖u‖)^p:=by
    intro u p
    rw [PiLp.norm_eq_sum (by norm_num:0<(2:ℝ≥0∞).toReal)]
    norm_num
    unfold squareMoment
    rw [←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i hi=>sq_nonneg _) (by norm_num),
      ←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,ENNReal.ofReal_sum_of_nonneg (fun i hi=>sq_nonneg _)]
    rfl
  have hmf:Measurable (fun y=>ENNReal.ofReal ‖f y‖):=by
    have h:=squareMoment_measurable a ha 1
    have hEq:∀y,squareMoment (a y) 1=ENNReal.ofReal ‖f y‖:=fun y=>by have h1:=he (f y) 1;simpa [f] using h1
    simp_rw [hEq] at h
    exact h
  have hJ:=lintegral_prob_power_le ν (fun y=>ENNReal.ofReal ‖f y‖) hmf hp
  have hM:=ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm (μ:=ν) f) (by linarith:0≤p)
  simp_rw [←ofReal_norm_eq_enorm] at hM
  exact (show squareMoment (fun i=>∫y,a y i ∂ν) p=(ENNReal.ofReal ‖g‖)^p from he g p).le.trans
    ((by rw [hG];exact hM.trans hJ : (ENNReal.ofReal ‖g‖)^p≤∫⁻y,(ENNReal.ofReal ‖f y‖)^p ∂ν).trans_eq
      (lintegral_congr (fun y=>(he (f y) p).symm)))
end
end R324
