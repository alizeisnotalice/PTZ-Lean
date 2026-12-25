import R136.BVLocalStrongLocus
import R136.ActualOutputContact
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma lipschitz_product_bounded {d:ℕ} {f g:BVSpace d→ℝ} {C D:ℝ≥0}
    (hf:LipschitzWith C f) (hg:LipschitzWith D g)
    {A B:ℝ} (hA:0≤A) (hB:0≤B) (hfB:∀x,|f x|≤A) (hgB:∀x,|g x|≤B):
    LipschitzWith ⟨A*D+B*C,by positivity⟩ (fun x=>f x*g x):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x*g x) (f y*g y)≤(A*(D:ℝ)+B*(C:ℝ))*dist x y
  rw [Real.dist_eq]
  have hF:=hf.dist_le_mul x y
  have hG:=hg.dist_le_mul x y
  rw [Real.dist_eq] at hF hG
  calc
    _=|f x*(g x-g y)+(f x-f y)*g y|:=congrArg abs (by ring)
    _≤|f x*(g x-g y)|+|(f x-f y)*g y|:=abs_add_le _ _
    _≤A*((D:ℝ)*dist x y)+((C:ℝ)*dist x y)*B:=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hfB x) hG (abs_nonneg _) hA)
        (mul_le_mul hF (hgB y) (abs_nonneg _) (mul_nonneg (NNReal.coe_nonneg C) dist_nonneg))
    _=_:=by ring

lemma largeMax_uniform_bound {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0<t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤g y):
    ∀ x,|largeMax α t g x|≤(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal:=by
  intro x
  rw [abs_of_nonneg (largeMax_nonneg ht hα hg hn x)]
  unfold largeMax
  apply csSup_le (largeMax_nonempty hα ht g x)
  rintro _ ⟨s,v,hs,hv,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

/-- Cut a bounded global Lipschitz large-radius maximal function off without
changing it on any prescribed compact ball. Actual resulting variation is
Lebesgue a.c., by Rademacher and the genuine derivative representation. -/
theorem largeMax_local_AC_comparator {d:ℕ} [Nonempty (Fin d)] {α t:ℝ}
    (ht:0<t) (hα:0≤α) {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤g y)
    (G:PolarGradient univ g) (k:ℕ):
    ∃ w:BVSpace d→ℝ,∃ H:PolarGradient univ w,
      Integrable w volume ∧ H.mass≪volume ∧
      ∀ x∈ball (0:BVSpace d) ((k:ℝ)+1),strongApproxValue w x (largeMax α t g x):=by
  obtain ⟨φ,hφ,hK,_,hRange,hOne⟩:=compact_smooth_cutoff
    (isCompact_closedBall (0:BVSpace d) ((k:ℝ)+1)) isOpen_univ (subset_univ _)
  let f:=largeMax α t g
  have hf:=largeMax_lipschitz ht hα hg G
  obtain ⟨C,hC⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  let B:ℝ:=(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal
  have hB:0≤B:=div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg
  let w:=fun x=>φ x*f x
  have hW:=lipschitz_product_bounded hC hf zero_le_one hB
    (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2)
    (largeMax_uniform_bound ht hα hg hn)
  have hWK:HasCompactSupport w:=hK.mul_right
  have hWI:Integrable w volume:=hW.continuous.integrable_of_hasCompactSupport hWK
  refine ⟨w,compactLipschitzPolar hW hWK,hWI,compactLipschitzPolar_ac hW hWK,?_⟩
  intro x hx
  have hEq:w x=f x:=by unfold w;rw [hOne x (ball_subset_closedBall hx),one_mul]
  change strongApproxValue w x (f x)
  rw [←hEq]
  exact strongApproxValue_continuous hW.continuous.continuousAt

end
end R136
