import R427.InfiniteBudget
import Mathlib.Analysis.Complex.LocallyUniformLimit
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000
abbrev L2Seq (E : Type*) [NormedAddCommGroup E] := lp (fun _ : ℕ=>E) 2
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
lemma l2Seq_norm_sq (u : L2Seq E) : ‖u‖^2=∑' i,‖u i‖^2 := by
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) u)
lemma l2Seq_summable (u : L2Seq E) : Summable (fun i=>‖u i‖^2) := by
  simpa using (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mp (lp.memℓp u)
def l2Seq_ofSummable (u : ℕ→E) (hu : Summable (fun i=>‖u i‖^2)) : L2Seq E :=
  ⟨u,(memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr (by simpa using hu)⟩
@[simp] lemma l2Seq_ofSummable_apply (u : ℕ→E) (hu) (i : ℕ) : l2Seq_ofSummable u hu i=u i := rfl

def l2Projection (i : ℕ) : L2Seq E→L[ℂ] E :=
  (show (L2Seq E)→ₗ[ℂ] E from
    { toFun:=fun u=>u i
      map_add':=by intro _ _; rfl
      map_smul':=by intro _ _; rfl }).mkContinuous 1 (fun u=>by simp only [LinearMap.coe_mk,AddHom.coe_mk,one_mul]; exact lp.norm_apply_le_norm (by norm_num) u i)
@[simp] lemma l2Projection_apply (i : ℕ) (u : L2Seq E) : l2Projection i u=u i := rfl

def l2DiagVec (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C)
    (hT : ∀ i,‖T i‖≤C) (u : L2Seq E) : L2Seq F := l2Seq_ofSummable (fun i=>T i (u i)) <| by
  apply ((l2Seq_summable u).mul_left (C^2)).of_nonneg_of_le (fun _=>sq_nonneg _) 
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (hT i) (u i)) 2
@[simp] lemma l2DiagVec_apply (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C) (hT) (u : L2Seq E) (i : ℕ) :
    l2DiagVec T C hC hT u i=T i (u i) := rfl
lemma l2DiagVec_norm (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C) (hT) (u : L2Seq E) :
    ‖l2DiagVec T C hC hT u‖≤C*‖u‖ := by
  have H : ‖l2DiagVec T C hC hT u‖^2≤(C*‖u‖)^2 := by
    rw [l2Seq_norm_sq,mul_pow,l2Seq_norm_sq,← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      rw [l2DiagVec_apply,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (hT i) (u i)) 2
    · exact l2Seq_summable _
    · exact (l2Seq_summable u).mul_left _
  nlinarith [mul_nonneg hC (norm_nonneg u)]
def l2Diag (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C) (hT : ∀ i,‖T i‖≤C) : L2Seq E→L[ℂ] L2Seq F :=
  (show (L2Seq E)→ₗ[ℂ] L2Seq F from
    { toFun:=l2DiagVec T C hC hT
      map_add':=by intro u v; apply lp.ext; funext i; simp [lp.coeFn_add]
      map_smul':=by intro a u; apply lp.ext; funext i; simp [lp.coeFn_smul] }).mkContinuous C (l2DiagVec_norm T C hC hT)
@[simp] lemma l2Diag_apply (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C) (hT) (u : L2Seq E) (i : ℕ) :
    l2Diag T C hC hT u i=T i (u i) := rfl
lemma l2Diag_norm (T : ℕ→E→L[ℂ] F) (C : ℝ) (hC : 0≤C) (hT) : ‖l2Diag T C hC hT‖≤C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (l2DiagVec_norm T C hC hT)

/-- Local uniform convergence from error on compact concentric subdisks. -/
lemma disk_uniform_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (f : ℂ→V) (P : ℕ→ℂ→V) (hP : ∀ n,DifferentiableOn ℂ (P n) unitDisk)
    (hconv : ∀ R : ℝ,0<R→R<1→∀ ε>0,∀ᶠ n in atTop,∀ z,‖z‖≤R→‖f z-P n z‖<ε) :
    DifferentiableOn ℂ f unitDisk := by
  apply TendstoLocallyUniformlyOn.differentiableOn (φ:=atTop) _ (Eventually.of_forall hP) isOpen_ball
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hx' : ‖x‖<1 := by simpa [unitDisk,dist_zero_right] using hx
  let R := (‖x‖+1)/2
  have hR : 0<R := by unfold R; positivity
  have hR1 : R<1 := by unfold R; linarith
  have hR2 : ‖x‖<R := by unfold R; linarith
  refine ⟨Metric.ball x (R-‖x‖),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (sub_pos.mpr hR2)),?_⟩
  filter_upwards [hconv R hR hR1 ε hε] with n hn y hy
  rw [dist_eq_norm]
  apply hn y
  have H : ‖y‖≤‖y-x‖+‖x‖ := by
    simpa using (norm_add_le (y-x) x)
  rw [mem_ball,dist_eq_norm] at hy
  linarith
end
end R427
