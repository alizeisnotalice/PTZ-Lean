import R136.BVCutoffPolar
import R136.ActualStepTraces
import R136.BVLipschitzPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ballAvg_translate {d:ℕ} [Nonempty (Fin d)] (g:BVSpace d→ℝ) (x v:BVSpace d)
    {s:ℝ} (hs:0<s):ballAvg g (x+v) s=ballAvg (fun y=>g (y+v)) x s:=by
  unfold ballAvg
  rw [volume_ball_scale (x+v) hs,volume_ball_scale x hs]
  congr 1
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball,
    ←integral_add_right_eq_self (μ:=(volume:Measure (BVSpace d))) ((ball (x+v) s).indicator g) v]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have H:y+v∈ball (x+v) s↔y∈ball x s:=by
    rw [mem_ball,mem_ball,dist_add_right]
  change (ball (x+v) s).indicator g (y+v)=(ball x s).indicator (fun q=>g (q+v)) y
  by_cases hy:y∈ball x s
  · rw [indicator_of_mem hy,indicator_of_mem (H.mpr hy)]
  · rw [indicator_of_notMem hy,indicator_of_notMem (fun h=>hy (H.mp h))]

lemma ballAvg_BV_translation {d:ℕ} [Nonempty (Fin d)] {g:BVSpace d→ℝ}
    (hg:Integrable g volume) (G:PolarGradient univ g) (x v:BVSpace d) {s:ℝ} (hs:0<s):
    |ballAvg g (x+v) s-ballAvg g x s|≤
      ((G.mass univ).toReal/(volume (ball x s)).toReal)*‖v‖:=by
  have hI:Integrable (fun y=>g (y+v)) volume:=hg.comp_add_right v
  rw [ballAvg_translate g x v hs]
  have h:=ballAvg_sub_abs_le hI.integrableOn hg.integrableOn (z:=x) (s:=s)
  have hErr:Integrable (fun y=>|g (y+v)-g y|) volume:=(hI.sub hg).abs
  have hT:=bv_translation_lintegral hg.locallyIntegrable G v
  have hRt:ENNReal.ofReal ‖v‖*G.mass univ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
  rw [←ofReal_integral_eq_lintegral_ofReal hErr (Eventually.of_forall fun _=>abs_nonneg _)] at hT
  have hR:=ENNReal.toReal_mono hRt hT
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)] at hR
  have hS: (∫ y in ball x s,|g (y+v)-g y|)≤∫ y,|g (y+v)-g y|:=
    setIntegral_le_integral hErr (Eventually.of_forall fun _=>abs_nonneg _)
  refine h.trans ((div_le_div_of_nonneg_right (hS.trans hR) ENNReal.toReal_nonneg).trans_eq ?_)
  ring

/-- The actual large-radius maximal average, with all real s≥t and all
admissible centers, is a bounded supremum of real ball averages. -/
def largeMax {d:ℕ} (α t:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  sSup {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}

lemma largeMax_nonempty {d:ℕ} {α t:ℝ} (hα:0≤α) (ht:0<t) (g:BVSpace d→ℝ)
    (x:BVSpace d):({a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}).Nonempty:=
  ⟨_,t,0,le_rfl,by simpa using mul_nonneg hα ht.le,rfl⟩

lemma volume_ball_radius_mono_real {d:ℕ} [Nonempty (Fin d)] (x z:BVSpace d) {t s:ℝ}
    (ht:0<t) (hs:t≤s):(volume (ball x t)).toReal≤(volume (ball z s)).toReal:=by
  rw [volume_ball_scale x ht,volume_ball_scale z (ht.trans_le hs)]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (unitVolume_ne_top _))
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hs _)) _)

lemma largeMax_bdd {d:ℕ} [Nonempty (Fin d)] {t:ℝ} (ht:0<t) (α:ℝ)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x:BVSpace d):
    BddAbove {a:ℝ|∃ s:ℝ,∃v:BVSpace d,t≤s ∧ ‖v‖≤α*s ∧ a=ballAvg g (x+v) s}:=by
  refine ⟨(∫ y,|g y|)/(volume (ball (0:BVSpace d) t)).toReal,?_⟩
  rintro a ⟨s,v,hs,_,rfl⟩
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have hI:(∫ y in ball (x+v) s,g y)≤∫ y,|g y|:=by
    calc
      _≤∫ y in ball (x+v) s,|g y|:=integral_mono hg.integrableOn hg.abs.integrableOn (fun _=>le_abs_self _)
      _≤_:=setIntegral_le_integral hg.abs (Eventually.of_forall fun _=>abs_nonneg _)
  unfold ballAvg
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hT (volume_ball_radius_mono_real 0 (x+v) ht hs))

lemma largeMax_ge_avg {d:ℕ} [Nonempty (Fin d)] {α t s:ℝ} (ht:0<t)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (x v:BVSpace d) (hs:t≤s) (hv:‖v‖≤α*s):
    ballAvg g (x+v) s≤largeMax α t g x:=
  le_csSup (largeMax_bdd ht α hg x) ⟨s,v,hs,hv,rfl⟩

lemma largeMax_nonneg {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0<t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (hn:∀y,0≤g y) (x:BVSpace d):
    0≤largeMax α t g x:=
  (div_nonneg (integral_nonneg (fun y=>hn y)) ENNReal.toReal_nonneg).trans
    (largeMax_ge_avg ht hg x 0 le_rfl (by simpa using mul_nonneg hα ht.le))

/-- The actual H_t in the manuscript is globally Lipschitz, with exact
BV-translation-based constant |Dg|(R^d)/|B(0,t)|. -/
theorem largeMax_lipschitz {d:ℕ} [Nonempty (Fin d)] {α t:ℝ} (ht:0<t) (hα:0≤α)
    {g:BVSpace d→ℝ} (hg:Integrable g volume) (G:PolarGradient univ g):
    LipschitzWith ⟨(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal,by positivity⟩
      (largeMax α t g):=by
  let C:ℝ:=(G.mass univ).toReal/(volume (ball (0:BVSpace d) t)).toReal
  have hC:0≤C:=by unfold C;positivity
  have hT:0<(volume (ball (0:BVSpace d) t)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
  have H(x y:BVSpace d):largeMax α t g x≤largeMax α t g y+C*dist x y:=by
    unfold largeMax at ⊢
    apply csSup_le (largeMax_nonempty hα ht g x)
    rintro _ ⟨s,v,hs,hv,rfl⟩
    have hA:=ballAvg_BV_translation hg G (y+v) (x-y) (ht.trans_le hs)
    rw [show y+v+(x-y)=x+v by abel] at hA
    have hB: (G.mass univ).toReal/(volume (ball (y+v) s)).toReal≤C:=
      div_le_div_of_nonneg_left ENNReal.toReal_nonneg hT (volume_ball_radius_mono_real 0 (y+v) ht hs)
    have hL:ballAvg g (y+v) s≤largeMax α t g y:=largeMax_ge_avg ht hg y v hs hv
    rw [←dist_eq_norm] at hA
    have hh:=mul_le_mul_of_nonneg_right hB (dist_nonneg (x:=x) (y:=y))
    have hA':ballAvg g (x+v) s-ballAvg g (y+v) s≤C*dist x y:=
      (le_abs_self _).trans (hA.trans hh)
    change ballAvg g (x+v) s≤largeMax α t g y+C*dist x y
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (by simpa only [add_comm] using H x y)
  · rw [dist_comm x y]
    exact sub_le_iff_le_add'.mpr (by simpa only [add_comm] using H y x)

end
end R136
