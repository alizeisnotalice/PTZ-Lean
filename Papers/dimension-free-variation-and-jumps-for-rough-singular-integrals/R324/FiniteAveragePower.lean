import R324.FinitePathMeasurable
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {Y:Type*}[MeasurableSpace Y]

lemma finiteVariation_of_norm (a:Time N→E){r:ℝ}(hr:0<r):
    (finiteVariation a r)^r=finiteVariationPower a r:=by
  unfold finiteVariation
  rw [←ENNReal.rpow_mul,one_div_mul_cancel hr.ne',ENNReal.rpow_one]

lemma finiteVariation_ge_vector_norm (a:Time N→E){r:ℝ}(hr:0<r)
    (S:Finset (Interval N))(hS:DisjointFamily S):
    ENNReal.ofReal ((∑p∈S,‖a p.2-a p.1‖^r)^(1/r))≤finiteVariation a r:=by
  unfold finiteVariation
  rw [←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun p hp=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun p hp=>Real.rpow_nonneg (norm_nonneg _) _)]
  exact ENNReal.rpow_le_rpow (finiteVariationPower_ge (a:=a) (r:=r) hS) (by positivity)

/-- Exact Minkowski variation estimate for Bochner averages of finite
paths, obtained from the real ℓ^r norm on each actual disjoint family. -/
theorem finiteVariation_average_le (μ:Measure Y)(a:Y→Time N→E)
    (ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) μ)
    {r:ℝ}(hr:1≤r):
    finiteVariation (fun i=>∫y,a y i ∂μ) r ≤∫⁻y,finiteVariation (a y) r ∂μ:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let R:ℝ≥0∞:=ENNReal.ofReal r
  have hR:R.toReal=r:=ENNReal.toReal_ofReal hr0.le
  haveI : Fact (1≤R):=⟨by exact_mod_cast ENNReal.ofReal_le_ofReal hr⟩
  unfold finiteVariation finiteVariationPower
  have hC:((allFamilies N).filter DisjointFamily).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,hEq⟩:=Finset.exists_mem_eq_sup' hC (fun S=>
    ∑p∈S,ENNReal.ofReal (‖(∫y,a y p.2 ∂μ)-(∫y,a y p.1 ∂μ)‖^r))
  rw [←Finset.sup'_eq_sup hC,hEq]
  have hd:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let L:Type _:=PiLp R (fun _ : ↥S=>E)
  let eqv:L≃L[ℝ](↥S→E):=PiLp.continuousLinearEquiv R ℝ (fun _ : ↥S=>E)
  haveI : CompleteSpace L:=(completeSpace_congr (e:=eqv.toEquiv) eqv.isUniformEmbedding).mpr inferInstance
  let f:Y→L:=fun y=>(WithLp.equiv R (↥S→E)).symm (fun p=>a y p.val.2-a y p.val.1)
  let g:L:=(WithLp.equiv R (↥S→E)).symm (fun p=>(∫y,a y p.val.2 ∂μ)-(∫y,a y p.val.1 ∂μ))
  have hf:Integrable f μ:=by
    have hpi:Integrable (fun y (p:↥S)=>a y p.val.2-a y p.val.1) μ:=by
      have he:(fun y (p:↥S)=>a y p.val.2-a y p.val.1)=
          fun y=>∑p:↥S,Pi.single p (a y p.val.2-a y p.val.1):=by
        funext y p
        simp [Finset.sum_apply,Pi.single_apply]
      rw [he]
      apply integrable_finset_sum
      intro p hp
      exact ((ContinuousLinearMap.single ℝ (fun _:↥S=>E) p).integrable_comp ((hi p.val.2).sub (hi p.val.1)))
    exact eqv.symm.toContinuousLinearMap.integrable_comp hpi
  have hG:g=∫y,f y ∂μ:=by
    apply (WithLp.equiv R (↥S→E)).injective
    funext p
    have hproj:= (PiLp.proj (𝕜:=ℝ) R (fun _ : ↥S=>E) p).integral_comp_comm hf
    change (∫y,a y p.val.2-a y p.val.1 ∂μ)=((WithLp.equiv R (↥S→E)) (∫y,f y ∂μ)) p at hproj
    exact (integral_sub (hi p.val.2) (hi p.val.1)).symm.trans hproj
  have hNorm:(∑p∈S,ENNReal.ofReal (‖(∫y,a y p.2 ∂μ)-(∫y,a y p.1 ∂μ)‖^r))^(1/r)=ENNReal.ofReal ‖g‖:=by
    rw [PiLp.norm_eq_sum (by rw [hR];exact hr0),hR,←ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun p hp=>Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun p hp=>Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    change _ = ∑i:↥S,ENNReal.ofReal (‖(∫y,a y i.val.2 ∂μ)-(∫y,a y i.val.1 ∂μ)‖^r)
    rw [←Finset.sum_attach S]
    rfl
  rw [hNorm,hG,ofReal_norm_eq_enorm]
  exact (enorm_integral_le_lintegral_enorm (μ:=μ) f).trans (lintegral_mono fun y=>by
    rw [←ofReal_norm_eq_enorm]
    rw [PiLp.norm_eq_sum (by rw [hR];exact hr0),hR]
    have he:(∑i:↥S,‖f y i‖^r)=(∑p∈S,‖a y p.2-a y p.1‖^r):=by
      change (∑i:↥S,‖a y i.val.2-a y i.val.1‖^r)=_
      rw [←Finset.sum_attach S]
      rfl
    rw [he]
    exact finiteVariation_ge_vector_norm (a y) hr0 S hd)
end
end R324
