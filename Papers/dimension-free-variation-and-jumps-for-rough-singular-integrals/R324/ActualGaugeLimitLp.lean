import R324.ActualDoubleOffsetReconstruction
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}{X:Type*}[MeasurableSpace X]
lemma pathNorm_pow_max (q lam p:ℝ)(a:Time N→ℂ)(hp:0<p):
    (pathNorm 0 q lam a)^p=finiteMaxPower a p:=by
  unfold pathNorm longGaugeSq
  rw [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,finiteMaxSq_rpow_eq _ hp]
lemma pathNorm_pow_var (q lam p:ℝ)(a:Time N→ℂ):
    (pathNorm 1 q lam a)^p=(finiteVariationPower a q)^(p/q):=by
  unfold pathNorm longGaugeSq
  rw [if_neg (by decide: (1:Fin 3)≠0),if_pos rfl,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
  congr 1
  ring
lemma pathNorm_pow_jump (q lam p:ℝ)(a:Time N→ℂ):
    (pathNorm 2 q lam a)^p=(ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞))^(p/2):=by
  rw [pathNorm_jump,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring]
lemma actual_gauge_path_ae_limit (μ:Measure X)(kind:Fin 3)(a:ℕ→X→Time N→ℂ)(b:X→Time N→ℂ)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {p q lam:ℝ}(hp:0<p)(hq:2<q)(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,(∫⁻x,pathNorm kind q lam (a n x)^p ∂μ)≤B):
    (∫⁻x,pathNorm kind q lam (b x)^p ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,pathNorm kind q lam (b x)^p≤liminf (fun n=>pathNorm kind q lam (a n x)^p) atTop:=by
    filter_upwards [h] with x hx
    fin_cases kind
    · change pathNorm 0 q lam (b x)^p≤_
      change _≤liminf (fun n=>pathNorm 0 q lam (a n x)^p) _
      simp_rw [pathNorm_pow_max _ _ _ _ hp]
      apply finiteMaxPower_le
      intro i
      have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp (hx i).norm)
      rw [←hT.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n=>finiteMaxPower_ge (a n x) p i)
    · change pathNorm 1 q lam (b x)^p≤liminf (fun n=>pathNorm 1 q lam (a n x)^p) atTop
      simp_rw [pathNorm_pow_var]
      unfold finiteVariationPower
      have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
      obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑i∈S,ENNReal.ofReal (‖b x i.2-b x i.1‖^q))
      conv_lhs=>rw [←Finset.sup'_eq_sup hn,he]
      have hT:Tendsto (fun n=>(∑i∈S,ENNReal.ofReal (‖a n x i.2-a n x i.1‖^q))^(p/q)) atTop
          (𝓝 ((∑i∈S,ENNReal.ofReal (‖b x i.2-b x i.1‖^q))^(p/q))):=by
        apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
        exact tendsto_finset_sum _ (fun i hi=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const (by linarith:0≤q)).continuousAt.tendsto.comp ((hx i.2).sub (hx i.1)).norm))
      rw [←hT.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n=>ENNReal.rpow_le_rpow
        (finiteVariationPower_ge (a:=a n x) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity))
    · change pathNorm 2 q lam (b x)^p≤liminf (fun n=>pathNorm 2 q lam (a n x)^p) atTop
      simp_rw [pathNorm_pow_jump]
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) hx lam] with n hn
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact mul_le_mul_left' (by exact_mod_cast hn) _
  refine (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>(pathNorm_measurable _ _ _ _ (ha n)).pow_const _)).trans ?_)
  exact (liminf_le_liminf (Eventually.of_forall hBound)).trans_eq (liminf_const _)
lemma pathNorm_scale (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ){c:ℝ}(hc:0<c)(hq:2<q):
    pathNorm kind q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm kind q lam a:=by
  fin_cases kind
  · change pathNorm 0 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 0 q lam a
    simp_rw [pathNorm_max]
    unfold finiteMaxPower
    simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,Real.rpow_one,ENNReal.ofReal_mul hc.le]
    -- nonempty finite sup commutes with a positive multiplier
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      exact mul_le_mul_left' (Finset.le_sup (f:=fun i=>ENNReal.ofReal ‖a i‖) hi) _
    · obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Time N)) (fun i=>ENNReal.ofReal ‖a i‖)
      rw [←Finset.sup'_eq_sup Finset.univ_nonempty,he]
      exact Finset.le_sup (f:=fun i=>ENNReal.ofReal c*ENNReal.ofReal ‖a i‖) hi
  · change pathNorm 1 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 1 q lam a
    simp_rw [pathNorm_var _ _ _ hq]
    unfold finiteVariation
    rw [finiteVariationPower_smul a hc.le (by linarith:0≤q),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ←ENNReal.ofReal_rpow_of_nonneg hc.le (by linarith:0≤q),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp [ne_of_gt (by linarith:0<q)],ENNReal.rpow_one]
  · change pathNorm 2 q (c*lam) (fun i=>c•a i)=ENNReal.ofReal c*pathNorm 2 q lam a
    simp_rw [pathNorm_jump,finiteJumpCount_smul a hc,show c*lam/c=lam by field_simp]
    rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),←Real.rpow_natCast,←Real.rpow_mul hc.le,
      show (2:ℕ)*(1/2:ℝ)=1 by norm_num,Real.rpow_one]
end
end R324
