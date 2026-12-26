import R157.HardyParsevalRows
import R157.LpInsert
import Mathlib.Analysis.Normed.Group.Tannery
namespace R157
open Set Filter Metric Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1400000
variable {E F:Type*}[NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

def bilateralEmbedding (N:ℕ):ℕ↪ℤ where
  toFun j:=(j:ℤ)-(N:ℤ)
  inj':=by intro j k h;change (j:ℤ)-N=(k:ℤ)-N at h;omega
lemma bilateralEmbedding_range (N:ℕ)(u:ℤ):
    u∈Set.range (bilateralEmbedding N) ↔ -(N:ℤ) ≤ u:=by
  constructor
  · rintro ⟨j,rfl⟩
    change -(N:ℤ) ≤ (j:ℤ)-N
    omega
  · intro hu
    refine ⟨(u+(N:ℤ)).toNat,?_⟩
    change ((u+(N:ℤ)).toNat:ℤ)-N=u
    rw [Int.toNat_of_nonneg (by omega)]
    ring

def bilateralProjection (N:ℕ):ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,E):=
  (lpInsert (bilateralEmbedding N)).toContinuousLinearMap.comp (lpRestrict (bilateralEmbedding N))
lemma bilateralProjection_coord (N:ℕ)(f:ℓ²(ℤ,E))(u:ℤ):
    bilateralProjection N f u=if -(N:ℤ) ≤ u then f u else 0:=by
  change lpInsert (bilateralEmbedding N) (lpRestrict (bilateralEmbedding N) f) u=_
  by_cases hu:-(N:ℤ) ≤ u
  · obtain ⟨j,rfl⟩:=(bilateralEmbedding_range N u).2 hu
    rw [if_pos hu,lpInsert_at,lpRestrict_apply]
  · rw [if_neg hu,lpInsert_zero]
    exact fun H=>hu ((bilateralEmbedding_range N u).1 H)

theorem bilateralProjection_tendsto (f:ℓ²(ℤ,E)):
    Tendsto (fun N=>bilateralProjection N f) atTop (𝓝 f):=by
  let g:=fun N u=>‖(bilateralProjection N f-f) u‖^2
  have hD:Summable (fun u:ℤ=>‖f u‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hPt:∀u:ℤ,Tendsto (fun N=>g N u) atTop (𝓝 (0:ℝ)):=by
    intro u
    have h:∀ᶠN in atTop,g N u=0:=by
      filter_upwards [eventually_ge_atTop (-u).toNat] with N hN
      have hu:-(N:ℤ) ≤ u:=by omega
      simp [g,lp.coeFn_sub,Pi.sub_apply,bilateralProjection_coord,hu]
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm h)
  have hBound:∀ᶠN in atTop,∀u:ℤ,‖g N u‖ ≤ ‖f u‖^2:=by
    filter_upwards [] with N u
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖(bilateralProjection N f) u-f u‖^2 ≤ ‖f u‖^2
    rw [bilateralProjection_coord]
    split_ifs <;> simp [sq_nonneg]
  have H:=tendsto_tsum_of_dominated_convergence hD hPt hBound
  simp only [tsum_zero] at H
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with N hN
  rw [dist_eq_norm]
  have he:‖bilateralProjection N f-f‖^2=∑'u,g N u:=lp_square_norm _
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (he ▸ hN)

def bilateralApprox (T:HardySeq E→L[ℂ]HardySeq F)(N:ℕ):
    ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F):=
  (lpInsert (bilateralEmbedding N)).toContinuousLinearMap.comp
    (T.comp (lpRestrict (bilateralEmbedding N)))
lemma bilateralApprox_bound (T:HardySeq E→L[ℂ]HardySeq F){C:ℝ}(hC:0 ≤ C)(hT:‖T‖ ≤ C)
    (N:ℕ)(f:ℓ²(ℤ,E)):‖bilateralApprox T N f‖ ≤ C*‖f‖:=by
  change ‖lpInsert (bilateralEmbedding N) (T (lpRestrict (bilateralEmbedding N) f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  refine (T.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (lpRestrict_norm_le _ _) hC)

lemma lpRestrict_single_on (e:ℕ↪ℤ)(j:ℕ)(x:E):
    lpRestrict e (lp.single 2 (e j) x)=lp.single 2 j x:=by
  rw [←lpInsert_single e j x,lpRestrict_insert]
lemma lpRestrict_single_off (e:ℕ↪ℤ){u:ℤ}(hu:u∉Set.range e)(x:E):
    lpRestrict e (lp.single 2 u x)=0:=by
  apply lp.ext;funext j
  rw [lpRestrict_apply,lp.single_apply_ne _ _ _ (fun h=>hu ⟨j,h⟩)]
  rfl

/-- Actual causal bilateral column after initial zero-extension: all
coordinates before the cutoff are zero; every surviving entry agrees
with the genuine Toeplitz coefficient and not a formal boundary value. -/
theorem bilateralApprox_column (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(N:ℕ)(u v:ℤ)(x:E):
    bilateralApprox T N (lp.single 2 u x) v=
      if -(N:ℤ) ≤ u ∧ u ≤ v then P (v-u).toNat x else 0:=by
  classical
  let e:=bilateralEmbedding N
  by_cases hu:-(N:ℤ) ≤ u
  · obtain ⟨j,rfl⟩:=(bilateralEmbedding_range N u).2 hu
    change lpInsert e (T (lpRestrict e (lp.single 2 (e j) x))) v=_
    rw [lpRestrict_single_on]
    by_cases hv:-(N:ℤ) ≤ v
    · obtain ⟨k,rfl⟩:=(bilateralEmbedding_range N v).2 hv
      rw [lpInsert_at,hT]
      have hEq:e j ≤ e k ↔ j ≤ k:=by change (j:ℤ)-N ≤ (k:ℤ)-N ↔ j ≤ k;omega
      have hSub:(e k-e j).toNat=k-j:=by change ((k:ℤ)-N-((j:ℤ)-N)).toNat=k-j;omega
      rw [hSub]
      simp only [hu,true_and]
      change (if j ≤ k then P (k-j) x else 0) = (if e j ≤ e k then P (k-j) x else 0)
      by_cases hjk:j ≤ k
      · rw [if_pos hjk,if_pos (hEq.mpr hjk)]
      · rw [if_neg hjk,if_neg (fun H=>hjk (hEq.mp H))]
    · rw [lpInsert_zero]
      · rw [if_neg (fun H=>hv (hu.trans H.2))]
      · exact fun H=>hv ((bilateralEmbedding_range N v).1 H)
  · change lpInsert e (T (lpRestrict e (lp.single 2 u x))) v=_
    rw [lpRestrict_single_off _ (fun H=>hu ((bilateralEmbedding_range N u).1 H)),map_zero,map_zero,if_neg (fun H=>hu H.1)]
    rfl

/-- Nested left cutoffs: exact operator identity B_M P_N=B_N whenever
N ≤ M. This gives a genuine strong Cauchy extension to the bilateral
chain without any boundary-value theorem. -/
theorem bilateralApprox_nested (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){N M:ℕ}(hNM:N ≤ M):
    (bilateralApprox T M).comp (bilateralProjection N)=bilateralApprox T N:=by
  classical
  let X:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F):=(bilateralApprox T M).comp (bilateralProjection N)
  let Y:=bilateralApprox T N
  have hSingle:∀u:ℤ,∀x:E,X (lp.single 2 u x)=Y (lp.single 2 u x):=by
    intro u x
    by_cases hu:-(N:ℤ) ≤ u
    · have huM:-(M:ℤ) ≤ u:=by omega
      have hPr:bilateralProjection N (lp.single 2 u x)=lp.single 2 u x:=by
        obtain ⟨j,rfl⟩:=(bilateralEmbedding_range N u).2 hu
        change lpInsert (bilateralEmbedding N) (lpRestrict (bilateralEmbedding N)
          (lp.single 2 ((bilateralEmbedding N) j) x))=_
        rw [lpRestrict_single_on,lpInsert_single]
      change bilateralApprox T M (bilateralProjection N (lp.single 2 u x))=_
      rw [hPr]
      apply lp.ext;funext v
      rw [bilateralApprox_column P T hT, bilateralApprox_column P T hT]
      simp [hu,huM]
    · have hPr:bilateralProjection N (lp.single 2 u x)=0:=by
        change lpInsert (bilateralEmbedding N) (lpRestrict (bilateralEmbedding N) (lp.single 2 u x))=_
        rw [lpRestrict_single_off _ (fun H=>hu ((bilateralEmbedding_range N u).1 H)),map_zero]
      change bilateralApprox T M (bilateralProjection N (lp.single 2 u x))=bilateralApprox T N (lp.single 2 u x)
      rw [hPr,map_zero]
      apply lp.ext;funext v
      rw [bilateralApprox_column P T hT,if_neg (fun H=>hu H.1)]
      rfl
  apply ContinuousLinearMap.ext
  intro f
  have hX:HasSum (fun u=>X (lp.single 2 u (f u))) (X f):=(lp.hasSum_single (by simp:(2:ℝ≥0∞) ≠ ⊤) f).mapL X
  have hY:HasSum (fun u=>Y (lp.single 2 u (f u))) (Y f):=(lp.hasSum_single (by simp:(2:ℝ≥0∞) ≠ ⊤) f).mapL Y
  exact hX.unique (hY.congr_fun (fun u=>hSingle u (f u)))

theorem bilateralApprox_cauchy (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C)(f:ℓ²(ℤ,E)):
    CauchySeq (fun N=>bilateralApprox T N f):=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hTend:=bilateralProjection_tendsto f
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((Metric.tendsto_nhds.mp hTend) (ε/(C+1)) (by positivity))
  refine ⟨N,?_⟩
  intro i hi j hj
  wlog h:i ≤ j generalizing i j
  · rw [dist_comm]
    exact this j hj i hi (le_of_not_ge h)
  have hComp:=DFunLike.congr_fun (bilateralApprox_nested P T hT h) f
  have hD:dist (bilateralApprox T i f) (bilateralApprox T j f)≤
      C*‖bilateralProjection i f-f‖:=by
    rw [dist_eq_norm]
    change bilateralApprox T j (bilateralProjection i f)=bilateralApprox T i f at hComp
    rw [←hComp,←map_sub]
    exact bilateralApprox_bound T hC hNorm _ _
  refine hD.trans_lt ?_
  have hN':‖bilateralProjection i f-f‖<ε/(C+1):=by simpa [dist_eq_norm] using hN i hi
  have H:=mul_lt_mul_of_pos_right (show C<C+1 by linarith) (div_pos hε (by positivity:0<C+1))
  have hP:C*‖bilateralProjection i f-f‖ ≤ C*(ε/(C+1)):=mul_le_mul_of_nonneg_left hN'.le hC
  exact hP.trans_lt (H.trans_eq (by field_simp [show C+1 ≠ 0 by positivity]))

/-- Actual strong bilateral extension of a proved bounded Toeplitz
operator. Uses the left-cutoff Cauchy sequence and completeness. -/
def bilateralLiftValue (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C)(f:ℓ²(ℤ,E)):ℓ²(ℤ,F):=
  Classical.choose (cauchySeq_tendsto_of_complete (bilateralApprox_cauchy P T hT hC hNorm f))
lemma bilateralLiftValue_tendsto (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C)(f:ℓ²(ℤ,E)):
    Tendsto (fun N=>bilateralApprox T N f) atTop (𝓝 (bilateralLiftValue P T hT hC hNorm f)):=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (bilateralApprox_cauchy P T hT hC hNorm f))

def actualBilateralLift (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C):ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F):=
  LinearMap.mkContinuous {
    toFun:=bilateralLiftValue P T hT hC hNorm
    map_add':=fun f g=>by
      have H:= (bilateralLiftValue_tendsto P T hT hC hNorm f).add
        (bilateralLiftValue_tendsto P T hT hC hNorm g)
      simp_rw [←map_add] at H
      exact tendsto_nhds_unique (bilateralLiftValue_tendsto P T hT hC hNorm (f+g)) H
    map_smul':=fun c f=>by
      have H:=(bilateralLiftValue_tendsto P T hT hC hNorm f).const_smul c
      simp_rw [←map_smul] at H
      exact tendsto_nhds_unique (bilateralLiftValue_tendsto P T hT hC hNorm (c•f)) H
  } C (fun f=>le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (bilateralLiftValue_tendsto P T hT hC hNorm f)) (Eventually.of_forall (fun N=>bilateralApprox_bound T hC hNorm N f)))

theorem actualBilateralLift_column (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){C:ℝ}(hC:0 ≤ C)(hNorm:‖T‖ ≤ C)(u v:ℤ)(x:E):
    actualBilateralLift P T hT hC hNorm (lp.single 2 u x) v=if u ≤ v then P (v-u).toNat x else 0:=by
  change bilateralLiftValue P T hT hC hNorm (lp.single 2 u x) v=_
  have hL:=(lp.evalCLM (p:=2) (𝕜:=ℂ) (E:=fun _ : ℤ=>F) v).continuous.continuousAt.tendsto.comp
    (bilateralLiftValue_tendsto P T hT hC hNorm (lp.single 2 u x))
  have hEv:∀ᶠN in atTop,bilateralApprox T N (lp.single 2 u x) v=if u ≤ v then P (v-u).toNat x else 0:=by
    filter_upwards [eventually_ge_atTop (-u).toNat] with N hN
    rw [bilateralApprox_column P T hT]
    simp [show -(N:ℤ) ≤ u by omega]
  exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hEv))

end
end R157
