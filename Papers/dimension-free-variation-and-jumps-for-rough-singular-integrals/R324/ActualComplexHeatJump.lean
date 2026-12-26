import R324.ActualHeatSequenceJump
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}

lemma heatConvolution_re (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    (heatConvolution v f x).re=heatReal v (fun z=>(f z).re) x:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=(integrable_const M).mono'
    (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z=>hM _)
  unfold heatConvolution heatReal
  exact (integral_re hI).symm
lemma heatConvolution_im (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Plane):
    (heatConvolution v f x).im=heatReal v (fun z=>(f z).im) x:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=(integrable_const M).mono'
    (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z=>hM _)
  unfold heatConvolution heatReal
  exact (integral_im hI).symm

lemma finiteJumpCount_complex_split (a:Time N→ℂ)(lam:ℝ):
    finiteJumpCount a (2*lam)≤finiteJumpCount (fun i=>(a i).re) lam+finiteJumpCount (fun i=>(a i).im) lam:=by
  have he:∀i:Time N,a i=((a i).re:ℂ)+((a i).im:ℂ)*I:=by intro i;exact (Complex.re_add_im _).symm
  have h:=finiteJumpCount_add (fun i=>((a i).re:ℂ)) (fun i=>((a i).im:ℂ)*I) lam lam
  rw [show lam+lam=2*lam by ring] at h
  have hL:∀p q:Time N,‖((a q).re:ℂ)-((a p).re:ℂ)‖=‖(a q).re-(a p).re‖:=by
    intro p q
    rw [←Complex.ofReal_sub,Complex.norm_real]
  have hR:∀p q:Time N,‖((a q).im:ℂ)*I-((a p).im:ℂ)*I‖=‖(a q).im-(a p).im‖:=by
    intro p q
    rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  have hE1:finiteJumpCount (fun i=>((a i).re:ℂ)) lam=finiteJumpCount (fun i=>(a i).re) lam:=by
    unfold finiteJumpCount
    congr 1
    ext T
    simp only [Finset.mem_filter,FiniteJumpFamily,hL]
  have hE2:finiteJumpCount (fun i=>((a i).im:ℂ)*I) lam=finiteJumpCount (fun i=>(a i).im) lam:=by
    unfold finiteJumpCount
    congr 1
    ext T
    simp only [Finset.mem_filter,FiniteJumpFamily,hR]
  rw [hE1,hE2] at h
  calc
    _=finiteJumpCount (fun i=>((a i).re:ℂ)+((a i).im:ℂ)*I) (2*lam):=
      congrArg (fun b=>finiteJumpCount b (2*lam)) (funext he)
    _≤_:=h

/-- Actual complex heat family L² jump estimate at arbitrary monotone
finite sample times, for every bounded integrable measurable input.
The positive budget parameter is arbitrary above the actual L² norm. -/
theorem actual_complex_heat_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,‖f x‖≤M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (384*J^2):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤ENNReal.ofReal ((J/2)^2):=
    (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))).trans hBudget
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤ENNReal.ofReal ((J/2)^2):=
    (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))).trans hBudget
  have hhR:=actual_heatReal_monotone_sequence_jump_L2 t ht hmr hr hMr (lam:=lam/2) (by positivity) hJ hBr
  have hhI:=actual_heatReal_monotone_sequence_jump_L2 t ht hmi hi hMi (lam:=lam/2) (by positivity) hJ hBi
  let R:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fr x) (lam/2):ℝ≥0∞)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fi x) (lam/2):ℝ≥0∞)
  have hmR:Measurable R:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmr) _
  have hmI:Measurable I:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmi) _
  have hPoint:∀x:Plane,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞)≤R x+I x:=by
    intro x
    have h:=finiteJumpCount_complex_split (fun i:Time N=>heatConvolution (t i) f x) (lam/2)
    rw [show 2*(lam/2)=lam by ring] at h
    simp_rw [heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    unfold R I fr fi
    exact_mod_cast h
  have hB:ENNReal.ofReal ((lam/2)^2)*(∫⁻x,R x+I x)≤2*ENNReal.ofReal (48*J^2):=by
    rw [lintegral_add_left hmR,mul_add,two_mul]
    exact add_le_add hhR hhI
  have hE:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hE,mul_assoc]
  refine (mul_le_mul_left' (mul_le_mul_left' (lintegral_mono hPoint) _) _).trans ?_
  refine (mul_le_mul_left' hB _).trans_eq ?_
  rw [←mul_assoc,show (4:ℝ≥0∞)*2=8 by norm_num,←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
  congr 1
  ring
end
end R324
