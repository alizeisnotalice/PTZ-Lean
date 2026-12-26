import Directional.CompactSchwartz
import Directional.Countability
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
namespace Directional
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000

/-- The genuine dense subspace of Schwartz data in the Lebesgue Lp Banach
space. Compactly supported continuous approximants are smoothed uniformly,
then cut off by a bump equal to one on the original support. -/
theorem actual_schwartz_dense_Lp (d:ℕ) (p:ℝ≥0∞) [Fact (1≤p)] (hp:p≠⊤):
    DenseRange (fun f:SchwartzMap (EVec d) ℂ=>f.toLp p volume):=by
  classical
  intro f
  rw [EMetric.mem_closure_iff]
  intro ε hε
  let e:ℝ≥0∞:=min ε 1
  have he0:0<e:=lt_min hε zero_lt_one
  have hef:e≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hε2:0<e/3:=ENNReal.div_pos he0.ne' (by norm_num)
  obtain ⟨g,hgC,hfg,hg,hgLp⟩:=(Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp hε2.ne'
  obtain ⟨R,hR,hRsub⟩:=hgC.isBounded.subset_closedBall_lt 1 (0:EVec d)
  let B:ContDiffBump (0:EVec d):=⟨R,R+1,by linarith,by linarith⟩
  let K:=closedBall (0:EVec d) (R+1)
  have hK:volume K≠⊤:=(isCompact_closedBall _ _).measure_lt_top.ne
  let W:ℝ≥0∞:=(volume K)^(1/p.toReal)
  have hW:W≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  let δ:ℝ:=e.toReal/(3*(W.toReal+1))
  have hδ:0<δ:=by dsimp [δ];exact div_pos (ENNReal.toReal_pos he0.ne' hef) (by positivity)
  have hδW:ENNReal.ofReal δ*W≤e/3:=by
    rw [←ENNReal.ofReal_toReal hW,←ENNReal.ofReal_mul hδ.le,←ENNReal.ofReal_toReal hef]
    rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_div_of_pos (by norm_num:0<(3:ℝ))]
    apply ENNReal.ofReal_le_ofReal
    dsimp [δ]
    have H:0<3*(W.toReal+1):=by positivity
    calc
      _=e.toReal*W.toReal/(3*(W.toReal+1)):=by ring
      _ ≤ _:= (div_le_div_iff₀ H (by norm_num)).mpr (by nlinarith [ENNReal.toReal_nonneg (a:=e)])
  obtain ⟨h,hhSmooth,hUniform⟩:=(hgC.uniformContinuous_of_continuous hg).exists_contDiff_dist_le hδ
  let k:EVec d→ℂ:=fun x=>B x • h x
  have hkSmooth:ContDiff ℝ ∞ k:=B.contDiff.smul hhSmooth
  have hkComp:HasCompactSupport k:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:EVec d) (R+1))
    intro x hx
    by_cases h0:x∈closedBall (0:EVec d) (R+1)
    · exact h0
    · exfalso
      have hd:R+1≤dist x 0:=le_of_lt (lt_of_not_ge h0)
      exact hx (show k x=0 by simp [k,B.zero_of_le_dist hd])
  let φ:=smoothCompactSchwartz k hkSmooth hkComp
  have hBg:∀x,B x • g x=g x:=by
    intro x
    by_cases hx:g x=0
    · simp [hx]
    · have hx':x∈tsupport g:=subset_tsupport _ hx
      have hB:B x=1:=B.one_of_mem_closedBall (hRsub hx')
      simp [hB]
  have hPoint:∀x,‖g x-k x‖≤ K.indicator (fun _=>δ) x:=by
    intro x
    by_cases hx:x∈K
    · rw [Set.indicator_of_mem hx]
      have he:g x-k x=B x •(g x-h x):=by rw [smul_sub,hBg]
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg B.nonneg]
      calc
        _≤1*‖g x-h x‖:=mul_le_mul_of_nonneg_right B.le_one (norm_nonneg _)
        _≤δ:=by rw [one_mul,←dist_eq_norm,dist_comm];exact (hUniform x).le
    · rw [Set.indicator_of_notMem hx]
      have hg0:g x=0:=by
        by_cases H:g x=0
        · exact H
        · exfalso
          exact hx (closedBall_subset_closedBall (by linarith:R≤R+1) (hRsub (subset_tsupport _ H)))
      have hk0:k x=0:=by
        have hd:R+1≤dist x 0:=le_of_lt (lt_of_not_ge hx)
        simp [k,B.zero_of_le_dist hd]
      simp [hg0,hk0]
  have hp0:p≠0:=ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out:1≤p))
  have hgk:eLpNorm (g-k) p volume≤ENNReal.ofReal δ*W:=by
    refine (eLpNorm_mono_real hPoint).trans_eq ?_
    rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet hp0 hp]
    simp [W,←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg hδ.le,K]
  have hF:edist f (φ.toLp p volume)≤e/3+e/3:=by
    have H:=edist_triangle f (hgLp.toLp g) (φ.toLp p volume)
    have hfEq:(Lp.memLp f).toLp f=f:=Lp.toLp_coeFn f (Lp.memLp f)
    have H1:edist f (hgLp.toLp g)=eLpNorm ((f:EVec d→ℂ)-g) p volume:=by
      conv_lhs=>rw [←hfEq]
      exact Lp.edist_toLp_toLp _ _ (Lp.memLp f) hgLp
    have H2:edist (hgLp.toLp g) (φ.toLp p volume)=eLpNorm (g-k) p volume:=
      Lp.edist_toLp_toLp _ _ hgLp (φ.memLp p volume)
    rw [H1,H2] at H
    exact H.trans (add_le_add hfg (hgk.trans hδW))
  refine ⟨φ.toLp p volume,⟨φ,rfl⟩,hF.trans_lt ?_⟩
  suffices e/3+e/3<e from this.trans_le (min_le_left _ _)
  rw [div_eq_mul_inv,←mul_add]
  calc
    _<e*1:=(ENNReal.mul_lt_mul_left he0.ne' hef).mpr (by
      rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,
        ←ENNReal.ofReal_inv_of_pos (by norm_num:0<(3:ℝ)),
        ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num))
    _=_:=mul_one _
end
end Directional
