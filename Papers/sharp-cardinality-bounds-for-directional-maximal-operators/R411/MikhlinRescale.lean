import R411.DirectionPerturbation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma actualMikhlin_iteratedDeriv_scale {n k : ℕ} {A c s : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) (hs : s≠0) (hk : k≤n) :
    iteratedDeriv k (fun t=>m (c*t)) s=c^k • iteratedDeriv k m (c*s) := by
  let g : ℝ→L[ℝ]ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hg (x : ℝ) : g x=c*x := by simp [g,smul_eq_mul]
  have H {O : Set ℝ} (hO : IsOpen O) (hmO : ContDiffOn ℝ n m O) (hcs : c*s∈O) :
      iteratedDeriv k (fun t=>m (c*t)) s=c^k • iteratedDeriv k m (c*s) := by
    have hpre : IsOpen (g ⁻¹' O) := hO.preimage g.continuous
    have hs' : s∈g ⁻¹' O := by rwa [mem_preimage,hg]
    have hK : (k:WithTop ℕ∞)≤(n:WithTop ℕ∞) := by exact_mod_cast hk
    have hcomp := g.iteratedFDerivWithin_comp_right hmO hO.uniqueDiffOn hpre.uniqueDiffOn hs' hK
    rw [iteratedFDerivWithin_of_isOpen k hpre hs',
      iteratedFDerivWithin_of_isOpen k hO (show g s∈O from hs')] at hcomp
    have hcomp' := congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin k=>ℝ) ℂ=>f (fun _=>1)) hcomp
    dsimp only at hcomp'
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at hcomp'
    have he : m ∘ g=(fun t=>m (c*t)) := by funext t; rw [Function.comp_apply,hg]
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,hg] at hcomp'
    simpa [hg] using hcomp'
  rcases lt_or_gt_of_ne (mul_ne_zero hc hs) with h|h
  · exact H isOpen_Iio hm.2.2.1 h
  · exact H isOpen_Ioi hm.2.1 h

/-- Mikhlin's normalized derivative seminorm is unchanged by any nonzero
real scaling, including negative factors and non-even symbols. -/
theorem actualMikhlin_rescale {n : ℕ} {A c : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) :
    ActualMikhlinCondition n A (fun s=>m (c*s)) := by
  refine ⟨hm.1.comp (measurable_const.mul measurable_id),?_,?_,?_⟩
  · intro s hs
    have hs' : 0<s := hs
    have hcs : c*s≠0 := mul_ne_zero hc (ne_of_gt hs')
    have hcont : ContDiffAt ℝ n m (c*s) := by
      rcases lt_or_gt_of_ne hcs with h|h
      · exact (hm.2.2.1 _ h).contDiffAt (Iio_mem_nhds h)
      · exact (hm.2.1 _ h).contDiffAt (Ioi_mem_nhds h)
    exact (hcont.comp s (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro s hs
    have hs' : s<0 := hs
    have hcs : c*s≠0 := mul_ne_zero hc (ne_of_lt hs')
    have hcont : ContDiffAt ℝ n m (c*s) := by
      rcases lt_or_gt_of_ne hcs with h|h
      · exact (hm.2.2.1 _ h).contDiffAt (Iio_mem_nhds h)
      · exact (hm.2.1 _ h).contDiffAt (Ioi_mem_nhds h)
    exact (hcont.comp s (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro j hj s hs
    rw [actualMikhlin_iteratedDeriv_scale hm hc hs hj,norm_smul,Real.norm_eq_abs,abs_pow,← mul_assoc,
      ← mul_pow,mul_comm |s| |c|,← abs_mul]
    exact hm.2.2.2 j hj (c*s) (mul_ne_zero hc hs)

/-- Exact equality of the actual direction multiplier after rescaling the
one-dimensional symbol; value at zero remains normalized in both cases. -/
theorem actualMikhlin_direction_rescale {n : ℕ} {A c : ℝ} {m : ℝ→ℂ}
    (hm : ActualMikhlinCondition n A m) (hc : c≠0) (v : DVec n)
    (u : ActualL2 n) :
    actualFourierMultiplier (actualMikhlinSymbol A m hm (c•v)) u=
      actualFourierMultiplier (actualMikhlinSymbol A (fun s=>m (c*s)) (actualMikhlin_rescale hm hc) v) u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualMikhlinSymbol A m hm (c•v)) u,
    actualFourierMultiplier_freq_ae (actualMikhlinSymbol A (fun s=>m (c*s)) (actualMikhlin_rescale hm hc) v) u] with ξ h1 h2
  rw [h1,h2]
  congr 1
  simp only [actualMikhlinSymbol,inner_smul_right,smul_eq_mul,mul_eq_zero,hc,false_or]

end
end R411
