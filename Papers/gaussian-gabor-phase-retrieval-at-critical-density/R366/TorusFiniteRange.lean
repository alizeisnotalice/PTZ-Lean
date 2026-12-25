import R366.TorusSampleFourier
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance torusFiniteRangeMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance torusFiniteRangeHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance torusFiniteRangeProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma exp_imag_sub_one (s:ℝ):‖Complex.exp ((s:ℂ)*I)-1‖≤2*|s| := by
  let w:ℂ:=s*I
  have hW:‖w‖=|s|:=by simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  change ‖Complex.exp w-1‖≤_
  by_cases hw:‖w‖≤1
  · have H:=Complex.norm_exp_sub_one_sub_id_le hw
    calc
      _=‖(Complex.exp w-1-w)+w‖:=by ring_nf
      _≤‖Complex.exp w-1-w‖+‖w‖:=norm_add_le _ _
      _≤‖w‖^2+‖w‖:=add_le_add_right H _
      _≤2*|s|:=by rw [←hW];nlinarith [norm_nonneg w,mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hw)]
  · have hw':1≤|s|:=by rw [←hW];exact le_of_lt (lt_of_not_ge hw)
    have hN:‖Complex.exp w‖=1:=by rw [Complex.norm_exp];simp [w,mul_re]
    calc
      _≤‖Complex.exp w‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _≤2*|s|:=by simp [hN];linarith

lemma torusMonomial_bound (k:Z2) (z:Torus2):
    ‖UnitAddTorus.mFourier (z2Fin k) z-1‖≤
      (4*Real.pi*(|(k.1:ℝ)|+|(k.2:ℝ)|))*torusRad z := by
  let x:=centerRep (z 0)
  let y:=centerRep (z 1)
  let s:=2*Real.pi*((k.1:ℝ)*x+(k.2:ℝ)*y)
  have hM:UnitAddTorus.mFourier (z2Fin k) z=Complex.exp ((s:ℂ)*I):=by
    simp [UnitAddTorus.mFourier,z2Fin,Fin.prod_univ_two]
    rw [←centerRep_coe (z 0),←centerRep_coe (z 1),fourier_coe_apply',fourier_coe_apply',←Complex.exp_add]
    congr 1
    dsimp[s,x,y]
    push_cast
    ring
  rw [hM]
  have hrad:=torusRad_sq z
  have hr0:=torusRad_nonneg z
  have hx:|x|≤torusRad z:=by dsimp[x];nlinarith [abs_nonneg (centerRep (z 0)),sq_abs (centerRep (z 0)),sq_nonneg (centerRep (z 1))]
  have hy:|y|≤torusRad z:=by dsimp[y];nlinarith [abs_nonneg (centerRep (z 1)),sq_abs (centerRep (z 1)),sq_nonneg (centerRep (z 0))]
  calc
    _≤2*|s|:=exp_imag_sub_one _
    _=4*Real.pi*|(k.1:ℝ)*x+(k.2:ℝ)*y|:=by
      unfold s
      rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)]
      ring
    _≤4*Real.pi*(|(k.1:ℝ)*x|+|(k.2:ℝ)*y|):=mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _=4*Real.pi*(|(k.1:ℝ)| * |x| + |(k.2:ℝ)| * |y|):=by simp only [abs_mul]
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg (k.1:ℝ)))
        (mul_le_mul_of_nonneg_left hy (abs_nonneg (k.2:ℝ)))) (by positivity:0≤4*Real.pi)
      exact H.trans_eq (by ring)

def polyBound (F:Finset Z2)(δ:Z2→ℂ):ℝ :=
  ∑ k∈F,‖δ k‖*(4*Real.pi*(|(k.1:ℝ)|+|(k.2:ℝ)|))

theorem finitePoly_rad_bound (F:Finset Z2)(δ:Z2→ℂ)(hz:∑ k∈F,δ k=0)(z:Torus2):
    ‖finitePoly F δ z‖≤polyBound F δ*torusRad z := by
  have H:finitePoly F δ z=∑ k∈F,δ k*(UnitAddTorus.mFourier (z2Fin k) z-1):=by
    unfold finitePoly
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sub,mul_one,Finset.sum_sub_distrib,hz,sub_zero]
  rw [H]
  calc
    _≤∑ k∈F,‖δ k*(UnitAddTorus.mFourier (z2Fin k) z-1)‖:=norm_sum_le _ _
    _≤∑ k∈F,‖δ k‖*((4*Real.pi*(|(k.1:ℝ)|+|(k.2:ℝ)|))*torusRad z):=by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (torusMonomial_bound k z) (norm_nonneg _)
    _=_:=by unfold polyBound;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro k hk;ring

/-- Every genuine finite zero-sum polynomial satisfies the actual
inverse-distance L² range condition, including the convention at zero. -/
theorem finitePoly_weighted_memLp (F:Finset Z2)(δ:Z2→ℂ)(hz:∑ k∈F,δ k=0):
    MemLp (fun z:Torus2=>finitePoly F δ z/(torusRad z:ℂ)) 2 volume := by
  have hM:Measurable (fun z:Torus2=>finitePoly F δ z/(torusRad z:ℂ)):=
    (finitePoly F δ).continuous.measurable.div (Complex.continuous_ofReal.measurable.comp torusRad_measurable)
  have hP:0≤polyBound F δ:=by unfold polyBound;positivity
  apply MemLp.of_le_mul (g:=fun _:Torus2=>(1:ℂ)) (c:=polyBound F δ) (memLp_const _) hM.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z=>by
    simp only [norm_one,mul_one]
    by_cases h:torusRad z=0
    · rw [h,ofReal_zero,div_zero,norm_zero];exact hP
    · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (torusRad_nonneg z)]
      exact (div_le_iff₀ (lt_of_le_of_ne (torusRad_nonneg z) (Ne.symm h))).mpr (finitePoly_rad_bound F δ hz z))

end
end R366
