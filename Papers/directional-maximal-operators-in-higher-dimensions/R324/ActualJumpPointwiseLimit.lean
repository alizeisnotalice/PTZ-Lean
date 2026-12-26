import R324.ActualFiniteWeightedSumJump
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteJumpCount_eventually_le_of_tendsto (a:ℕ→Time N→E)(b:Time N→E)
    (h:∀i,Tendsto (fun n=>a n i) atTop (𝓝 (b i)))(lam:ℝ):
    ∀ᶠ n in (atTop:Filter ℕ),finiteJumpCount b lam≤finiteJumpCount (a n) lam:=by
  unfold finiteJumpCount at *
  have hne:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hne Finset.card
  rw [←Finset.sup'_eq_sup hne,he]
  have hD:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have hJ:∀ᶠ n in (atTop:Filter ℕ),∀p∈S,lam<‖a n p.2-a n p.1‖:=by
    rw [Finset.eventually_all]
    intro p hp
    exact ((h p.2).sub (h p.1)).norm.eventually (eventually_gt_nhds (hD.2 p hp))
  filter_upwards [hJ] with n hn
  exact finiteJumpCount_ge ⟨hD.1,hn⟩

variable {X:Type*}[MeasurableSpace X]
variable [MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
/-- Uniform finite strict-threshold jump bounds survive actual
pointwise convergence by lower semicontinuity and Fatou. -/
theorem actual_jump_L2_pointwise_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i))
    (h:∀x i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    {lam:ℝ}(hlam:0<lam)(B:ℝ≥0∞)
    (hBound:∀n,ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a n x) lam:ℝ≥0∞) ∂μ)≤B):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤B:=by
  let c:=ENNReal.ofReal (lam^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  let F:ℕ→X→ℝ≥0∞:=fun n x=>(finiteJumpCount (a n x) lam:ℝ≥0∞)
  have hMe:∀n,Measurable (F n):=fun n=>jumpCount_ennreal_measurable _ (ha n) _
  have hPoint:∀x,(finiteJumpCount (b x) lam:ℝ≥0∞)≤liminf (fun n=>F n x) atTop:=by
    intro x
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [finiteJumpCount_eventually_le_of_tendsto (fun n=>a n x) (b x) (h x) lam] with n hn
    change (finiteJumpCount (b x) lam:ℝ≥0∞)≤(finiteJumpCount (a n x) lam:ℝ≥0∞)
    exact_mod_cast hn
  have hB:∀n,(∫⁻x,F n x ∂μ)≤B/c:=by
    intro n
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).2
    rw [mul_comm]
    exact hBound n
  have hL:liminf (fun n=>∫⁻x,F n x ∂μ) atTop≤B/c:=by
    exact (liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)
  have hFin:(∫⁻x,(finiteJumpCount (b x) lam:ℝ≥0∞) ∂μ)≤B/c:=
    (lintegral_mono hPoint).trans ((lintegral_liminf_le hMe).trans hL)
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hcT)).1 hFin
end
end R324
