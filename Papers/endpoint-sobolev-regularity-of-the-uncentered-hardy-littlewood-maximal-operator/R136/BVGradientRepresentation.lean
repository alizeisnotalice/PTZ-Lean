import R136.SmoothTestL2
import R136.BVDensityPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- A finite-reference-measure L² distribution bound in each coordinate
genuinely yields a finite polar gradient. All coordinates are recovered by
the Hilbert representation and no distribution assumption is introduced. -/
theorem actualGradient_of_L2_actions {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (hBound:∀ i:Fin d,∃ C:ℝ,0 ≤ C ∧ ∀ φ:BVTestSpace d,
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖ ≤ C*‖BVTestL2 μ φ‖):
    ∃ G:PolarGradient univ u,G.mass≪μ:=by
  have hr(i:Fin d):∃ F:Lp ℝ 2 μ,
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=∫ x,φ.1 x*F x ∂μ:=by
    obtain ⟨C,hC,hb⟩:=hBound i
    exact BVTestAction_representation μ u hu _ hC hb
  choose F hF using hr
  let f(i:Fin d):BVSpace d→ℝ:=(Lp.aestronglyMeasurable (F i)).mk (F i)
  have hfm(i:Fin d):Measurable (f i):=(Lp.aestronglyMeasurable (F i)).stronglyMeasurable_mk.measurable
  have hfe(i:Fin d):f i=ᵐ[μ]F i:=(Lp.aestronglyMeasurable (F i)).ae_eq_mk.symm
  have hfi(i:Fin d):Integrable (f i) μ:=((Lp.memLp (F i)).integrable (by norm_num)).congr (hfe i).symm
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V μ:=integrable_finset_sum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂μ:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂μ:=by
      have H:=hF i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=∫ x,φ x*F i x ∂μ at H
      rw [H]
      exact integral_congr_ae ((hfe i).symm.mono (fun x hx=>by change φ x*(F i) x=φ x*f i x;rw [hx]))
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) μ:=
      (hfi i).bdd_mul hφ.continuous.aestronglyMeasurable ⟨B,hB⟩
    calc
      _ = -(∫ x,∑ i:Fin d,v i*(u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        conv_lhs => rw [hv]
        simp only [_root_.map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i:Fin d,v i*(-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        rw [integral_finset_sum _ (fun i _=>(local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK (EuclideanSpace.single i 1)).const_mul _)]
        simp_rw [integral_const_mul,mul_neg,Finset.sum_neg_distrib]
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂μ) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂μ:=by
        rw [integral_finset_sum _ (fun i _=>(hT i).const_mul _)]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        unfold V
        simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,one_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  exact ⟨densityPolar μ V hVm hVi hDeriv,withDensity_absolutelyContinuous _ _⟩

end
end R136
