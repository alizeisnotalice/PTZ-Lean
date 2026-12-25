import R136.BVSupTestExtension
import R136.SignedCcMeasure
import R136.BVDensityPolar
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma finite_rn_toReal_integrable {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ]:
    Integrable (fun x=>(μ.rnDeriv ν x).toReal) ν:=by
  simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν:=ν) (s:=univ) (measure_ne_top μ univ))

lemma finite_rn_test {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha:μ≪ν) (φ:X→ℝ):
    (∫ x,φ x*(μ.rnDeriv ν x).toReal ∂ν)=∫ x,φ x ∂μ:=by
  have H:=integral_rnDeriv_smul ha (f:=φ)
  simpa only [smul_eq_mul,mul_comm] using H

/-- A true multidimensional distributional BV existence/closedness receiver.
Coordinate tests bounded by C_i times the global sup norm yield an actual
finite polar gradient, with total variation at most 3 Σ_i C_i. Hahn–Banach,
Jordan decomposition on C_c, Riesz–Markov and actual RN densities are proved
or imported theorems, not assumptions about the input derivative. -/
theorem actualGradient_of_sup_actions {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (C:Fin d→ℝ) (hC:∀ i,0≤C i)
    (hBound:∀ (i:Fin d) (φ:BVTestSpace d) (B:ℝ),0≤B→(∀ x,|φ.1 x|≤B)→
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖≤C i*B):
    ∃ G:PolarGradient univ u,G.mass univ≤∑ i:Fin d,ENNReal.ofReal (3*C i):=by
  have H(i:Fin d):∃ μp μm:Measure (BVSpace d),μp univ≤ENNReal.ofReal (C i) ∧ μm univ≤ENNReal.ofReal (2*C i) ∧
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=
        (∫ x,φ.1 x ∂μp)-(∫ x,φ.1 x ∂μm):=by
    obtain ⟨L,hL,hA⟩:=BVTestAction_sup_extension u hu (EuclideanSpace.single i 1) (hC i) (hBound i)
    obtain ⟨μp,μm,hp,hm,hr⟩:=signedCc_measure_representation L (hC i) hL
    refine ⟨μp,μm,hp,hm,?_⟩
    intro φ
    rw [←hA φ,hr]
    rfl
  choose p m hp hm hpm using H
  letI(i:Fin d):IsFiniteMeasure (p i):=⟨(hp i).trans_lt ENNReal.ofReal_lt_top⟩
  letI(i:Fin d):IsFiniteMeasure (m i):=⟨(hm i).trans_lt ENNReal.ofReal_lt_top⟩
  let ν:=Measure.sum (fun i:Fin d=>p i+m i)
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hpa(i:Fin d):p i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans (Measure.le_sum _ i))
  have hma(i:Fin d):m i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans (Measure.le_sum _ i))
  let f(i:Fin d):BVSpace d→ℝ:=fun x=>( (p i).rnDeriv ν x).toReal-((m i).rnDeriv ν x).toReal
  have hfm(i:Fin d):Measurable (f i):=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi(i:Fin d):Integrable (f i) ν:=(finite_rn_toReal_integrable (p i) ν).sub (finite_rn_toReal_integrable (m i) ν)
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V ν:=integrable_finset_sum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂ν:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂ν:=by
      have H:=hpm i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        (∫ x,φ x ∂p i)-(∫ x,φ x ∂m i) at H
      rw [H]
      unfold f
      simp_rw [mul_sub]
      rw [integral_sub ((finite_rn_toReal_integrable (p i) ν).bdd_mul hφ.continuous.aestronglyMeasurable ⟨B,hB⟩)
        ((finite_rn_toReal_integrable (m i) ν).bdd_mul hφ.continuous.aestronglyMeasurable ⟨B,hB⟩),
        finite_rn_test (p i) ν (hpa i),finite_rn_test (m i) ν (hma i)]
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) ν:=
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
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂ν) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂ν:=by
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
  refine ⟨densityPolar ν V hVm hVi hDeriv,?_⟩
  change vectorDensity ν V univ≤_
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ x,∑ i:Fin d,((p i).rnDeriv ν x+(m i).rnDeriv ν x) ∂ν:=by
      apply lintegral_mono
      intro x
      have hn:‖V x‖≤∑ i:Fin d,(((p i).rnDeriv ν x).toReal+((m i).rnDeriv ν x).toReal):=by
        unfold V
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>?_)
        rw [norm_smul,EuclideanSpace.norm_single,norm_one,mul_one,Real.norm_eq_abs]
        unfold f
        rw [sub_eq_add_neg]
        have H:=abs_add_le (((p i).rnDeriv ν x).toReal) (-((m i).rnDeriv ν x).toReal)
        rwa [abs_of_nonneg ENNReal.toReal_nonneg,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg] at H
      refine (ENNReal.ofReal_le_ofReal hn).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      apply Finset.sum_le_sum
      intro i hi
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    _ = ∑ i:Fin d,(p i univ+m i univ):=by
      rw [lintegral_finset_sum _ (fun i _=>(Measure.measurable_rnDeriv _ _).add (Measure.measurable_rnDeriv _ _))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_add_left (Measure.measurable_rnDeriv _ _),Measure.lintegral_rnDeriv (hpa i),Measure.lintegral_rnDeriv (hma i)]
    _ ≤ ∑ i:Fin d,ENNReal.ofReal (3*C i):=by
      apply Finset.sum_le_sum
      intro i hi
      have H:=add_le_add (hp i) (hm i)
      rw [←ENNReal.ofReal_add (hC i) (mul_nonneg (by norm_num) (hC i)),show C i+2*C i=3*C i by ring] at H
      exact H

end
end R136
