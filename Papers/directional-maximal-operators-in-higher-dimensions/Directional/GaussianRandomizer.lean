import Directional.ScalarHeatSquare
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
namespace Directional
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I]

def realGaussianProduct (I:Type*)[Fintype I]:Measure (I → ℝ):=
  Measure.pi (fun _=> gaussianReal 0 1)
instance realGaussianProduct_isProbability : IsProbabilityMeasure (realGaussianProduct I):=by
  unfold realGaussianProduct
  infer_instance

def realRandomSum (a:I → ℝ)(z:I → ℝ):ℝ:=∑i,a i*z i
lemma realRandomSum_measurable (a:I → ℝ):Measurable (realRandomSum a):=
  Finset.univ.measurable_sum (fun i _=> measurable_const.mul (measurable_pi_apply i))

def realRandomVariance (a:I → ℝ):ℝ≥0:=⟨∑i,(a i)^2,Finset.sum_nonneg fun i _=> sq_nonneg _⟩

/-- Actual law of the weighted Gaussian sum with independent coordinates. -/
theorem realRandomSum_law (a:I → ℝ):
    Measure.map (realRandomSum a) (realGaussianProduct I)=gaussianReal 0 (realRandomVariance a):=by
  let μ:=realGaussianProduct I
  haveI : IsProbabilityMeasure (Measure.map (realRandomSum a) μ):=
    isProbabilityMeasure_map (realRandomSum_measurable a).aemeasurable
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_apply,integral_map (realRandomSum_measurable a).aemeasurable (by fun_prop),charFun_gaussianReal]
  have hE:∀z:I → ℝ,cexp (↑⟪realRandomSum a z,ξ⟫*Complex.I)=
      ∏i: I,cexp (↑(z i*(a i*ξ))*Complex.I):=by
    intro z
    rw [RCLike.inner_apply',RCLike.conj_to_real]
    unfold realRandomSum
    push_cast
    rw [Finset.sum_mul,Finset.sum_mul,Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
    push_cast
    ring
  -- The index type I and the imaginary unit are written separately.
  simp_rw [hE]
  change (∫z:I → ℝ,∏i: I,cexp (↑(z i*(a i*ξ))*Complex.I) ∂Measure.pi (fun _ : I=> gaussianReal 0 1))=_
  rw [integral_fintype_prod_eq_prod I (fun i x=> cexp (↑(x*(a i*ξ))*Complex.I))]
  have hF:∀i:I,(∫x:ℝ,cexp (↑(x*(a i*ξ))*Complex.I) ∂gaussianReal 0 1)=
      cexp (-(a i*ξ:ℝ)^2/2):=by
    intro i
    have h:=charFun_gaussianReal (μ:=0) (v:=1) (a i*ξ)
    rw [charFun_apply] at h
    simp only [RCLike.inner_apply',RCLike.conj_to_real,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,
      Complex.ofReal_one,one_mul,Complex.ofReal_mul,Complex.ofReal_pow] at h ⊢
    convert h using 1 <;> ring
  simp_rw [hF,←Complex.exp_sum]
  congr 1
  unfold realRandomVariance
  simp only [NNReal.coe_mk,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub]
  push_cast
  simp_rw [mul_pow]
  calc
    _=∑i:I,-((a i:ℂ)^2)*(ξ:ℂ)^2/2:=by apply Finset.sum_congr rfl;intro i hi;ring
    _= -((∑i:I,(a i:ℂ)^2)*(ξ:ℂ)^2/2):=by
      rw [←Finset.sum_div,←Finset.sum_mul,Finset.sum_neg_distrib];ring

def gaussianRealMoment (p:ℝ):ℝ≥0∞:=∫⁻x:ℝ,ENNReal.ofReal (|x|^p) ∂gaussianReal 0 1
lemma gaussianRealMoment_finite {p:ℝ}(hp:0 < p):gaussianRealMoment p≠⊤:=by
  have hm:=memLp_id_gaussianReal (μ:=0) (v:=1) (⟨p,hp.le⟩:ℝ≥0)
  let q:ℝ≥0:=⟨p,hp.le⟩
  have hq:q≠0:=by
    intro h
    have he: (q:ℝ)=0:=by rw [h];rfl
    exact hp.ne' he
  have h0:(q:ℝ≥0∞)≠0:=ENNReal.coe_ne_zero.mpr hq
  have h:=lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ENNReal.coe_ne_top hm.2
  change (∫⁻x:ℝ,‖id x‖ₑ^p ∂gaussianReal 0 1)<⊤ at h
  have hE:∀x:ℝ,‖id x‖ₑ^p=ENNReal.ofReal (|x|^p):=fun x=>by
    rw [←ofReal_norm_eq_enorm,id_eq,Real.norm_eq_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  simp_rw [hE] at h
  exact h.ne
lemma gaussianRealMoment_pos {p:ℝ}(hp:0 < p):0 < gaussianRealMoment p:=by
  by_contra! h
  have h0:gaussianRealMoment p=0:=le_antisymm h bot_le
  unfold gaussianRealMoment at h0
  have he:= (lintegral_eq_zero_iff' ((measurable_id.abs.pow_const p).ennreal_ofReal.aemeasurable)).mp h0
  have he':∀ᵐx:ℝ ∂gaussianReal 0 1,x=0:=by
    filter_upwards [he] with x hx
    have H:|x|^p ≤ 0:=ENNReal.ofReal_eq_zero.mp hx
    by_contra hn
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hn) p).not_le H
  have hn:∀ᵐx:ℝ ∂gaussianReal 0 1,x≠0:=
    (gaussianReal_absolutelyContinuous 0 (by norm_num : (1:ℝ≥0)≠0)).ae_le (ae_iff.mpr (by simp))
  have hFalse:∀ᵐx:ℝ ∂gaussianReal 0 1,False:=he'.and hn |>.mono (fun _ h=> h.2 h.1)
  have H:gaussianReal 0 1=0:=by simpa using hFalse
  exact (NeZero.ne _ H)

/-- Exact real Gaussian Khintchine moment (no dimension or cardinality loss). -/
theorem realRandomSum_moment {p:ℝ}(hp:0 < p)(a:I → ℝ):
    (∫⁻z,ENNReal.ofReal (|realRandomSum a z|^p) ∂realGaussianProduct I)=
      gaussianRealMoment p*ENNReal.ofReal ((∑i,(a i)^2)^(p/2)):=by
  let v:=realRandomVariance a
  let c:=Real.sqrt (v:ℝ)
  have hc:0 ≤ c:=Real.sqrt_nonneg _
  have hc2:c^2=(v:ℝ):=Real.sq_sqrt v.coe_nonneg
  have hmap:Measure.map (fun x:ℝ=> x*c) (gaussianReal 0 1)=gaussianReal 0 v:=by
    rw [gaussianReal_map_mul_const,mul_zero,mul_one]
    congr 1
    apply NNReal.coe_injective
    exact hc2
  have hm:Measurable (fun x:ℝ=> ENNReal.ofReal (|x|^p)):=measurable_id.abs.pow_const _ |>.ennreal_ofReal
  rw [←lintegral_map hm (realRandomSum_measurable a),realRandomSum_law,←hmap,
    lintegral_map hm (show Measurable (fun x:ℝ=>x*c) from measurable_id.mul_const c)]
  simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow (abs_nonneg _) hc,
    ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [lintegral_mul_const _ hm]
  have he:c^p=(∑i,(a i)^2)^(p/2):=by
    rw [show c=(v:ℝ)^(1/2:ℝ) from Real.sqrt_eq_rpow _,←Real.rpow_mul v.coe_nonneg]
    congr 1
    ring
  rw [he,gaussianRealMoment]

end
end Directional
