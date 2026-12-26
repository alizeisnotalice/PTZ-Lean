import R427.InfiniteActual
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

/-- Genuine H²: bounded normalized radial circle energy. -/
def ActualH2 {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (g : ℂ→W) : Prop :=
  ∃ hg : DifferentiableOn ℂ g unitDisk, ∃ B : ℝ, ∀ r : ℝ, ∀ hr0 : 0≤r, ∀ hr1 : r < 1,
    ‖vectorCircleL2Map (vectorCircleTrace g hr0 hr1 hg)‖^2≤B

lemma actualH2_iff_coeff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (g : ℂ→W) : ActualH2 g ↔ DifferentiableOn ℂ g unitDisk ∧ Summable (fun n=>‖vectorTaylorCoeff g n‖^2) := by
  constructor
  · rintro ⟨hg,B,hB⟩
    refine ⟨hg,summable_of_sum_range_le (c:=B) (fun _=>sq_nonneg _) ?_⟩
    intro K
    let a := fun n=>‖vectorTaylorCoeff g n‖^2
    have hR : ∀ r : ℝ,0 ≤ r → r < 1 → ∑ n∈range K,a n*r^(2*n)≤B := by
      intro r hr0 hr1
      have H := vector_Hardy_circle_energy hg hr0 hr1
      have H' := H.summable.sum_le_tsum (range K) (fun _ _=>mul_nonneg (sq_nonneg _) (pow_nonneg hr0 _))
      exact H'.trans (H.tsum_eq.le.trans (hB r hr0 hr1))
    let r : ℕ→ℝ := fun k=>1-(1/2:ℝ)^k
    have hr : Tendsto r atTop (𝓝 1) := by
      have H := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)
      simpa [r] using tendsto_const_nhds.sub H
    let P : ℝ→ℝ := fun r=>∑ n∈range K,a n*r^(2*n)
    have hP : Continuous P := by unfold P; fun_prop
    have hbound : ∀ k,P (r k)≤B := fun k=>hR (r k)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (sub_lt_self _ (pow_pos (by norm_num) _))
    simpa [P] using le_of_tendsto (hP.continuousAt.tendsto.comp hr) (Eventually.of_forall hbound)
  · rintro ⟨hg,hs⟩
    refine ⟨hg,∑' n,‖vectorTaylorCoeff g n‖^2,?_⟩
    intro r hr0 hr1
    have H := vector_Hardy_circle_energy hg hr0 hr1
    rw [← H.tsum_eq]
    exact H.summable.tsum_le_tsum (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr0 hr1.le)) hs

variable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t)

def infDiagWeight (z : ℂ) : InfOutput→L[ℂ] InfOutput :=
  if hz : z∈unitDisk then
    l2Diag (fun i=>(infWeight ψ hp i z:ℂ) • ContinuousLinearMap.id ℂ ℂ) (ψ 0) (hp 0 (by norm_num)).le (fun i=>by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (infWeight_pos ψ hp i hz).le]
      simpa using infWeight_le ψ hp i hz)
  else 0
lemma infDiagWeight_apply {z : ℂ} (hz : z∈unitDisk) (v : InfOutput) (i : ℕ) :
    infDiagWeight ψ hp z v i=(infWeight ψ hp i z:ℂ)*v i := by
  rw [infDiagWeight,dif_pos hz,l2Diag_apply]
  rfl
lemma infDiagWeight_form {z : ℂ} (hz : z∈unitDisk) (v : InfOutput) :
    ‖infDiagWeight ψ hp z v‖^2=∑' i,(infWeight ψ hp i z)^2*‖v i‖^2 := by
  rw [l2Seq_norm_sq]
  apply tsum_congr
  intro i
  rw [infDiagWeight_apply ψ hp hz,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- Proposition 7.2, fully quantified actual countably infinite Hilbert
spaces, analytic operator rows, analytic column, diagonal functional calculus,
and absence of even an H² solution. -/
theorem paper_infinite_output_obstruction :
    (∀ i,0< infDelta ψ hp i ∧ 2≤ infN ψ hp i) ∧
    DifferentiableOn ℂ (infF ψ hp) unitDisk ∧
    (∀ z∈unitDisk,‖infF ψ hp z‖≤1) ∧
    (∀ z∈unitDisk,∀ u : InfDomain,∀ i,infF ψ hp z u i=
      radialSharpF1 (infDelta ψ hp i) z*(u i).1+radialSharpF2 (infDelta ψ hp i) (infN ψ hp i) z*(u i).2) ∧
    DifferentiableOn ℂ (infTau ψ hp) unitDisk ∧
    (∀ z∈unitDisk,‖infTau ψ hp z‖≤ infTauBound ψ hp) ∧
    (∀ z∈unitDisk,∀ v : InfOutput,∀ i,
      ((infF ψ hp z).comp (infF ψ hp z).adjoint) v i=(infMass ψ hp i z:ℂ)*v i) ∧
    (∀ z∈unitDisk,∀ v : InfOutput,∀ i,
      infDiagWeight ψ hp z v i=(infMass ψ hp i z*ψ (Real.log (1/infMass ψ hp i z)):ℝ)*v i) ∧
    (∀ z∈unitDisk,∀ v : InfOutput,‖(infTau ψ hp z).adjoint v‖^2≤‖infDiagWeight ψ hp z v‖^2) ∧
    ¬ ∃ g : ℂ→InfDomain, ActualH2 g ∧ ∀ z∈unitDisk,infF ψ hp z (g z)=infTau ψ hp z 1 := by
  refine ⟨fun i=>⟨infDelta_pos ψ hp i,infN_ge_two ψ hp i⟩,infF_diff ψ hp,
    fun z hz=>infF_norm ψ hp hz,?_,infTau_diff ψ hp,fun z hz=>infTau_norm ψ hp hz,
    fun z hz v i=>infA_diagonal ψ hp hz v i,?_,?_,?_⟩
  · intro z hz u i
    rw [infF_apply ψ hp hz,infRow,twoMonomialRow_apply]
  · intro z hz v i
    exact infDiagWeight_apply ψ hp hz v i
  · intro z hz v
    rw [infDiagWeight_form ψ hp hz]
    exact infTau_matrix_order ψ hp hz v
  · rintro ⟨g,hg,hEq⟩
    obtain ⟨hd,hs⟩ := (actualH2_iff_coeff g).mp hg
    apply inf_no_coeff_solution ψ hp hd _ hs
    intro z hz
    simpa [infTau,columnOp_apply] using hEq z hz

end
end R427
