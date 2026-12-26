import R324.ActualVariationAlgebra
import R324.FiniteAverageMoment
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma ennreal_sum_rpow_le {ι:Type*}(S:Finset ι)(a:ι→ℝ≥0∞){s:ℝ}(hs:0<s)(hs1:s≤1):
    (∑i∈S,a i)^s≤∑i∈S,a i^s:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [ENNReal.zero_rpow_of_pos hs]
  | @insert i S hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hs.le hs1).trans (add_le_add_left ih _)

lemma finiteVariationSquared_family_bound (a:Time N→E){q:ℝ}(hq:2≤q)(B:ℝ≥0∞)
    (hB:∀S:Finset (Interval N),DisjointFamily S→(∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤B):
    (finiteVariationPower a q)^(2/q)≤B:=by
  have hq0:0<q:=by linarith
  have hs:0<2/q:=by positivity
  have hs1:2/q≤1:=(div_le_one hq0).2 hq
  unfold finiteVariationPower
  have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))
  rw [←Finset.sup'_eq_sup hn,he]
  refine (ennreal_sum_rpow_le _ _ hs hs1).trans ?_
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le,←Real.rpow_mul (norm_nonneg _),
    show q*(2/q)=2 by field_simp,Real.rpow_two]
  exact hB S (Finset.mem_filter.mp hS).2

lemma finiteVariationSquared_le_square_sum (a:Time N→E){q:ℝ}(hq:2≤q):
    (finiteVariationPower a q)^(2/q)≤4*∑i,ENNReal.ofReal (‖a i‖^2):=by
  apply finiteVariationSquared_family_bound a hq
  intro S hS
  let A:Time N→ℝ≥0∞:=fun i=>ENNReal.ofReal (‖a i‖^2)
  have h1:(∑p∈S,A p.1)≤∑i,A i:=by
    rw [←Finset.sum_image (disjointFamily_injective_fst hS)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2:(∑p∈S,A p.2)≤∑i,A i:=by
    rw [←Finset.sum_image (disjointFamily_injective_snd hS)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc
    _≤∑p∈S,2*(A p.1+A p.2):=by
      apply Finset.sum_le_sum
      intro p hp
      have h:‖a p.2-a p.1‖^2≤2*(‖a p.1‖^2+‖a p.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖a p.1‖-‖a p.2‖)])
      exact (ENNReal.ofReal_le_ofReal h).trans_eq (by unfold A;rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)])
    _=2*((∑p∈S,A p.1)+(∑p∈S,A p.2)):=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
    _≤_ :=(mul_le_mul_left' (add_le_add h1 h2) 2).trans_eq (by ring)

variable [NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]

lemma finiteVariation_sum_le {ι:Type*}[Fintype ι](a:ι→Time N→E){q:ℝ}(hq:1≤q):
    finiteVariation (fun i=>∑j,a j i) q≤∑j,finiteVariation (a j) q:=by
  letI:MeasurableSpace ι:=⊤
  letI:MeasurableSingletonClass ι:=⟨fun s=>by trivial⟩
  have h:=finiteVariation_average_le (μ:=Measure.count) a (fun i=>measurable_of_countable _)
    (fun i=>integrable_count_iff.mpr ((hasSum_fintype _).summable)) hq
  simp_rw [integral_count,lintegral_count,tsum_fintype] at h
  exact h

lemma finiteVariationSquared_eq (a:Time N→E){q:ℝ}(hq:0<q):
    (finiteVariationPower a q)^(2/q)=finiteVariation a q^2:=by
  unfold finiteVariation
  rw [←ENNReal.rpow_natCast _ 2,←ENNReal.rpow_mul,show 1/q*(↑(2:ℕ):ℝ)=2/q by push_cast;ring]

lemma finiteVariationSquared_weighted_sum {ι:Type*}[Fintype ι](a:ι→Time N→E)(w:ι→ℝ)(hw:∀j,0<w j)
    {H q:ℝ}(hq:1≤q)(hH:0<H)(hSum:∑j,w j=H):
    (finiteVariationPower (fun i=>∑j,a j i) q)^(2/q)≤
      ENNReal.ofReal H*∑j,(ENNReal.ofReal (w j))⁻¹*(finiteVariationPower (a j) q)^(2/q):=by
  have hq0:0<q:=by linarith
  let v:ι→ℝ:=fun j=>(finiteVariation (a j) q).toReal
  have hv:∀j,ENNReal.ofReal (v j)=finiteVariation (a j) q:=fun j=>ENNReal.ofReal_toReal (finiteVariation_ne_top _ hq0)
  have hv0:∀j,0≤v j:=fun j=>ENNReal.toReal_nonneg
  have h:=Finset.sq_sum_div_le_sum_sq_div Finset.univ v (g:=w) (fun j _=>hw j)
  rw [hSum] at h
  have h1:(∑j,v j)^2≤H*∑j,v j^2/w j:=(div_le_iff₀ hH).1 h |>.trans_eq (mul_comm _ _)
  simp_rw [finiteVariationSquared_eq _ hq0]
  refine (pow_le_pow_left' (finiteVariation_sum_le a hq) 2).trans ?_
  simp_rw [←hv,←ENNReal.ofReal_sum_of_nonneg (fun j _=>hv0 j),←ENNReal.ofReal_pow (Finset.sum_nonneg (fun j _=>hv0 j))]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul hH.le,ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hw j).le)]
  apply mul_le_mul_left'
  apply Finset.sum_le_sum
  intro j hj
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_inv_of_pos (hw j),mul_comm,ENNReal.ofReal_pow (hv0 j)]

variable {X:Type*}[MeasurableSpace X]
theorem actual_finite_weighted_sum_variation_L2 (μ:Measure X)
    {ι:Type*}[Fintype ι](a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H q:ℝ}(hq:1≤q)(hH:0<H)(hSum:∑j,w j=H)
    (hB:∀j,(∫⁻x,(finiteVariationPower (a j x) q)^(2/q) ∂μ)≤ENNReal.ofReal (w j)^2):
    (∫⁻x,(finiteVariationPower (fun i=>∑j,a j x i) q)^(2/q) ∂μ)≤ENNReal.ofReal H^2:=by
  have hM:∀j,Measurable (fun x=>(finiteVariationPower (a j x) q)^(2/q)):=fun j=>(finiteVariationPower_measurable _ (ha j) _).pow_const _
  refine (lintegral_mono (fun x=>finiteVariationSquared_weighted_sum (fun j=>a j x) w hw hq hH hSum)).trans ?_
  rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun j _=>measurable_const.mul (hM j))),lintegral_finset_sum _ (fun j _=>measurable_const.mul (hM j))]
  simp_rw [lintegral_const_mul _ (hM _)]
  have hh:∑j, (ENNReal.ofReal (w j))⁻¹*(∫⁻x,(finiteVariationPower (a j x) q)^(2/q) ∂μ)≤∑j,ENNReal.ofReal (w j):=by
    apply Finset.sum_le_sum
    intro j _
    refine (mul_le_mul_left' (hB j) _).trans_eq ?_
    rw [pow_two,←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hw j))) ENNReal.ofReal_ne_top,one_mul]
  refine (mul_le_mul_left' hh _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum,pow_two]

theorem actual_finite_variation_L2_ae_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i)){q:ℝ}(hq:0<q)
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    (B:ℝ≥0∞)(hB:∀n,(∫⁻x,(finiteVariationPower (a n x) q)^(2/q) ∂μ)≤B):
    (∫⁻x,(finiteVariationPower (b x) q)^(2/q) ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,(finiteVariationPower (b x) q)^(2/q)≤liminf (fun n=>(finiteVariationPower (a n x) q)^(2/q)) atTop:=by
    filter_upwards [h] with x hx
    unfold finiteVariationPower
    have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
    obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖b x p.2-b x p.1‖^q))
    conv_lhs=>rw [←Finset.sup'_eq_sup hn,he]
    have hT:Tendsto (fun n=>(∑p∈S,ENNReal.ofReal (‖a n x p.2-a n x p.1‖^q))^(2/q)) atTop
        (𝓝 ((∑p∈S,ENNReal.ofReal (‖b x p.2-b x p.1‖^q))^(2/q))):=by
      apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      exact tendsto_finset_sum _ (fun p hp=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp ((hx p.2).sub (hx p.1)).norm))
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>ENNReal.rpow_le_rpow (finiteVariationPower_ge (a:=a n x) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity))
  exact (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>(finiteVariationPower_measurable _ (ha n) _).pow_const _)).trans
    ((liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)))
end
end R324
