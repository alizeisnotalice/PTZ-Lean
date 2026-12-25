import R136.BVDenseLevelTraces
import R136.BVFiniteApproxReconstruct
import R136.StepSubball
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

inductive LevelShape (d:ℕ)
  | zero
  | one
  | half (e:BVSpace d) (he:‖e‖=1)

def levelShapeFun {d:ℕ} :LevelShape d→BVSpace d→ℝ
  | .zero => fun _=>0
  | .one => fun _=>1
  | .half e _=>setIndicator (highHalf 0 e)

def levelShapeAt {d:ℕ} (x:BVSpace d) :LevelShape d→BVSpace d→ℝ
  | .zero => fun _=>0
  | .one => fun _=>1
  | .half e _=>setIndicator (highHalf x e)

lemma levelShapeAt_rescale {d:ℕ} (m:LevelShape d) (x y:BVSpace d) {r:ℝ} (hr:0<r):
    levelShapeAt x m (rescaleHomeo x r hr.ne' y)=levelShapeFun m y:=by
  cases m with
  | zero=>rfl
  | one=>rfl
  | half e he=>
    have H:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
      unfold highHalf
      simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
      exact mul_pos_iff_of_pos_left hr
    change setIndicator (highHalf x e) (rescaleHomeo x r hr.ne' y)=setIndicator (highHalf 0 e) y
    unfold setIndicator
    by_cases h:y∈highHalf (0:BVSpace d) e <;> simp [h,H]

lemma levelShapeFun_local {d:ℕ} (m:LevelShape d):LocallyIntegrable (levelShapeFun m) volume:=by
  cases m with
  | zero=>exact locallyIntegrable_const _
  | one=>exact locallyIntegrable_const _
  | half e he=>exact setIndicator_localIntegrable (measurableSet_highHalf 0 e)

lemma levelShapeAt_local {d:ℕ} (m:LevelShape d) (x:BVSpace d):LocallyIntegrable (levelShapeAt x m) volume:=by
  cases m with
  | zero=>exact locallyIntegrable_const _
  | one=>exact locallyIntegrable_const _
  | half e he=>exact setIndicator_localIntegrable (measurableSet_highHalf x e)

lemma levelShapeFun_values {d:ℕ} (m:LevelShape d) (y:BVSpace d):levelShapeFun m y=0∨levelShapeFun m y=1:=by
  cases m with
  | zero=>exact Or.inl rfl
  | one=>exact Or.inr rfl
  | half e he=>change setIndicator (highHalf 0 e) y=0∨setIndicator (highHalf 0 e) y=1
               unfold setIndicator;by_cases h:y∈highHalf (0:BVSpace d) e <;> simp [h]

def levelShapeError {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (m:LevelShape d) (r:ℝ):ℝ≥0∞:=
  posBallAvg (fun y=>ENNReal.ofReal |u y-levelShapeAt x m y|) x r

lemma levelShapeError_ae {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a<b→∃ i:RationalInterval,a<t i ∧ t i<b) ∧
      ∀ᵐ x ∂μH[(n:ℝ)],∀ i:RationalInterval,∃ m:LevelShape (n+1),
        Tendsto (levelShapeError (superlevelIndicator u (t i)) x m) (𝓝[>] 0) (𝓝 0):=by
  obtain ⟨t,hD,hT⟩:=actualBV_dense_level_traces_ae hn hm hu G
  refine ⟨t,hD,?_⟩
  filter_upwards [hT] with x hx
  intro i
  rcases hx i with h|h|⟨e,he,h⟩
  · exact ⟨.zero,h⟩
  · exact ⟨.one,h⟩
  · refine ⟨.half e he,?_⟩
    convert h using 2

/-- The normalized BV model error is the literal rescaled L1 error, with
exact volume normalization, in any fixed rescaled ball. -/
lemma levelShapeError_rescale {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (m:LevelShape d) {r s:ℝ} (hr:0<r) (hs:0<s):
    ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x r hr.ne' y)-levelShapeFun m y‖)
      =volume (ball (0:BVSpace d) s)*levelShapeError u x m (r*s):=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr hs (fun y=>ENNReal.ofReal |u y-levelShapeAt x m y|)
  rw [rescaleHomeo_apply,smul_zero,add_zero] at H
  simp_rw [levelShapeAt_rescale m x _ hr] at H
  change posBallAvg _ 0 s=levelShapeError u x m (r*s) at H
  have hEq:=posAvg_mul_vol (fun y:BVSpace d=>ENNReal.ofReal |u (rescaleHomeo x r hr.ne' y)-levelShapeFun m y|) 0 hs
  rw [H] at hEq
  rw [mul_comm,hEq]
  simp only [Real.norm_eq_abs]
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 s).sub
      (localIntegrable_ball (levelShapeFun_local m) 0 s)).abs (Eventually.of_forall fun _=>abs_nonneg _)

theorem levelShapeError_rescale_seq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (m:LevelShape d) (hT:Tendsto (levelShapeError u x m) (𝓝[>] 0) (𝓝 0))
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hR:Tendsto r atTop (𝓝 0)) {s:ℝ} (hs:0<s):
    Tendsto (fun j=>∫ y in ball (0:BVSpace d) s,‖u (rescaleHomeo x (r j) (hr j).ne' y)-levelShapeFun m y‖)
      atTop (𝓝 0):=by
  have hR':Tendsto (fun j=>r j*s) atTop (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.mpr ⟨
    by simpa using hR.mul_const s,Eventually.of_forall fun j=>mul_pos (hr j) hs⟩
  have H:=((ENNReal.continuous_const_mul (a:=volume (ball (0:BVSpace d) s)) measure_ball_lt_top.ne).continuousAt.tendsto.comp (hT.comp hR'))
  have hF:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) s,
    ‖u (rescaleHomeo x (r j) (hr j).ne' y)-levelShapeFun m y‖)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,mul_zero,←levelShapeError_rescale hu x m (hr _) hs] using H
  have HT:= (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF
  simpa only [Function.comp_def,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _),ENNReal.toReal_zero] using HT

end
end R136
