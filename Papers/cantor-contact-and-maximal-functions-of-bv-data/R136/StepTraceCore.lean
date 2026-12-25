import R136.ActualMaximalComparison
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- The actual L¹ error of a nonnegative datum from the prescribed two-trace
half-space step, with finite values a≤b. This encodes exactly the local
approximate jump model, not a conclusion about maximal traces. -/
def stepError {d:ℕ} (g:X d→ℝ) (a b:ℝ) (x e:X d) (y:X d):ℝ≥0∞:=
  ENNReal.ofReal |g y-(if y∈highHalf x e then b else a)|

lemma stepError_measurable {d:ℕ} {g:X d→ℝ} (hg:Measurable g) (a b:ℝ) (x e:X d):
    Measurable (stepError g a b x e):=by
  unfold stepError
  exact (hg.sub (measurable_const.ite (measurableSet_highHalf x e) measurable_const)).abs.ennreal_ofReal

lemma stepData_eq_ofReal {d:ℕ} {a b:ℝ} (ha:0≤a) (hab:a≤b) (x e y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y=
    ENNReal.ofReal (if y∈highHalf x e then b else a) := by
  unfold stepData
  by_cases hy:y∈highHalf x e
  · rw [if_pos hy,indicator_of_mem hy,mul_one,add_tsub_cancel_of_le (ENNReal.ofReal_le_ofReal hab)]
  · rw [if_neg hy,indicator_of_notMem hy,mul_zero,add_zero]

lemma data_le_step_add_error {d:ℕ} {g:X d→ℝ} {a b:ℝ} (ha:0≤a) (hab:a≤b) (x e:X d) (y:X d):
    ENNReal.ofReal (g y)≤stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,
    ← ENNReal.ofReal_add (by split_ifs <;> linarith) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [le_abs_self (g y-(if y∈highHalf x e then b else a))]

lemma step_le_data_add_error {d:ℕ} {g:X d→ℝ} (hn:∀ y,0≤g y) {a b:ℝ} (ha:0≤a) (hab:a≤b) (x e:X d) (y:X d):
    stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e y≤ENNReal.ofReal (g y)+stepError g a b x e y := by
  rw [stepData_eq_ofReal ha hab,stepError,← ENNReal.ofReal_add (hn y) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  linarith [neg_le_abs (g y-(if y∈highHalf x e then b else a))]

lemma stepError_scaling_tends {d:ℕ} {err:X d→ℝ≥0∞} {x:X d}
    (hE:Tendsto (fun r:ℝ=>posBallAvg err x r) (𝓝[>] 0) (𝓝 0)) {K:ℝ} (hK:0<K):
    Tendsto (fun r:ℝ=>posBallAvg err x (K*r)) (𝓝[>] 0) (𝓝 0) := by
  have hS:Tendsto (fun r:ℝ=>K*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc:ContinuousAt (fun r:ℝ=>K*r) 0:=continuousAt_const.mul continuousAt_id
      simpa using hc.continuousWithinAt.tendsto
    · have he:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
      exact he.mono fun _ hr=>mul_pos hK hr
  exact hE.comp hS

lemma posBallAvg_shifted_error {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (err:X d→ℝ≥0∞)
    (x y:X d) {r:ℝ} (hr:0<r) (hxy:dist y x≤α*r):
    posBallAvg err y r≤ENNReal.ofReal ((1+α)^d)*posBallAvg err x ((1+α)*r) := by
  have hs:0<(1+α)*r:=by positivity
  have hB:ball y r⊆ball x ((1+α)*r):=by
    intro z hz
    have H:=dist_triangle z y x
    change dist z x<(1+α)*r
    nlinarith only [H,hxy,show dist z y<r from hz]
  have H:=posBallAvg_dilate_compare err hr hs hB
  rwa [show (1+α)*r/r=1+α by field_simp] at H

/-- At any genuine L¹ approximate step point the actual full-radius maximal
value is at least a+(b−a) p_alpha. All centers and all radii are retained. -/
theorem step_model_contact_lower {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤a) (hab:a≤b)
    {g:X d→ℝ} (hg:Measurable g) (hn:∀ y,0≤g y) (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
      ≤posMax α (fun y=>ENNReal.ofReal (g y)) x := by
  let L:=ENNReal.ofReal a+(ENNReal.ofReal b-ENNReal.ofReal a)*capRate α e
  let U:=posMax α (fun y=>ENNReal.ofReal (g y)) x
  let E:=stepError g a b x e
  let K:=ENNReal.ofReal ((1+α)^d)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hEt:Tendsto (fun r:ℝ=>K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hKt).continuousAt.tendsto.comp
      (stepError_scaling_tends hE (by positivity:0<1+α))
    simpa using H
  have hT:Tendsto (fun r:ℝ=>U+K*posBallAvg E x ((1+α)*r)) (𝓝[>] 0) (𝓝 U) :=by
    simpa using tendsto_const_nhds.add hEt
  apply ge_of_tendsto hT
  have hpos:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
  filter_upwards [hpos] with r hr
  let y:=x+(α*r)•e
  have hxy:dist y x≤α*r:=by
    unfold y
    rw [dist_eq_norm,show x+(α*r)•e-x=(α*r)•e by abel,norm_smul,Real.norm_of_nonneg (mul_nonneg hα hr.le),he,mul_one]
  calc
    L=posBallAvg (stepData (ENNReal.ofReal a) (ENNReal.ofReal b) x e) y r :=
      (step_average_exact_shift _ _ x e he hr).symm
    _≤posBallAvg (fun z=>ENNReal.ofReal (g z)+E z) y r:=
      posBallAvg_mono y r (step_le_data_add_error hn ha hab x e)
    _=posBallAvg (fun z=>ENNReal.ofReal (g z)) y r+posBallAvg E y r:=
      posBallAvg_add _ _ hg.ennreal_ofReal y r
    _≤U+K*posBallAvg E x ((1+α)*r):=
      add_le_add (posAvg_le_max hr hxy) (posBallAvg_shifted_error hα E x y hr hxy)

end
end R136
