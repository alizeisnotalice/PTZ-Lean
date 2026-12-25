import R248.ActualSphereGaussianLaw
import R245.ActualGaussianMoments
namespace R248.Actual
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

def sphereNormal:Measure ℝ:=gaussianReal 0 1
local instance sphereNormal_probability : IsProbabilityMeasure sphereNormal := by unfold sphereNormal;infer_instance
def sphereNormalPi (d:ℕ):Measure (R245.HeatSpace d):=Measure.pi (fun _=>sphereNormal)

lemma sphereNormal_heat1 (x:ℝ):R245.heat1 (1/2) 0 x=gaussianPDFReal 0 1 x:=by
  rw [R245.heat1_pdf (1/2:ℝ) 0 x (by norm_num)]
  congr 1
  norm_num

lemma sphereGaussCoordProb_eq_pi (d:ℕ):sphereGaussCoordProb d=sphereNormalPi d :=by
  unfold sphereNormalPi
  symm
  apply Measure.pi_eq
  intro s hs
  unfold sphereGaussCoordProb
  have hS:MeasurableSet (Set.pi Set.univ s):=MeasurableSet.pi (Set.to_countable _) (fun i _=>hs i)
  rw [withDensity_apply _ hS,←ofReal_integral_eq_lintegral_ofReal (sphereGaussCoord_integrable d).integrableOn
    (Eventually.of_forall (sphereGaussCoord_nonneg d)),←integral_indicator hS]
  have he : (Set.pi Set.univ s).indicator (sphereGaussCoord d)=
      fun x:R245.HeatSpace d=>∏ i:Fin d,(s i).indicator (R245.heat1 (1/2) 0) (x i) :=by
    funext x
    by_cases hx:x∈Set.pi Set.univ s
    · rw [indicator_of_mem hx]
      unfold sphereGaussCoord R245.heatKernel
      apply Finset.prod_congr rfl
      intro i hi
      rw [indicator_of_mem (hx i (mem_univ i))]
      rfl
    · rw [indicator_of_notMem hx]
      obtain ⟨i,hi⟩:∃ i:Fin d,x i∉s i:=by
        by_contra! h
        exact hx (fun i hi=>h i)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  rw [he,integral_fin_nat_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _=>integral_nonneg (fun x=>indicator_nonneg (fun y _=>R245.heat1_nonneg _ _ _) _))]
  apply Finset.prod_congr rfl
  intro i hi
  rw [integral_indicator (hs i)]
  unfold sphereNormal
  rw [gaussianReal_apply_eq_integral _ (by norm_num: (1:ℝ≥0)≠0)]
  simp_rw [sphereNormal_heat1]

lemma sphereNormal_integral_density (f:ℝ→ℝ):
    ∫ x,f x ∂sphereNormal=∫ x,R245.heat1 (1/2) 0 x*f x:=by
  unfold sphereNormal
  rw [gaussianReal_of_var_ne_zero _ (by norm_num: (1:ℝ≥0)≠0),
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
      (Eventually.of_forall (fun _=>gaussianPDF_lt_top))]
  simp_rw [toReal_gaussianPDF,←sphereNormal_heat1,smul_eq_mul]

lemma sphereNormal_second : ∫ x:ℝ,x^2 ∂sphereNormal=1:=by
  simpa [sphereNormal] using R245.gaussian_second 0 1
lemma sphereNormal_fourth : ∫ x:ℝ,x^4 ∂sphereNormal=3:=by
  simpa [sphereNormal] using R245.gaussian_fourth_centered 1

lemma sphereNormal_integrable_pow (k:ℕ):Integrable (fun x:ℝ=>x^k) sphereNormal :=by
  have h:MemLp id (k:ℝ≥0∞) sphereNormal:=memLp_id_gaussianReal (μ:=0) (v:=1) (k:ℝ≥0)
  refine h.integrable_norm_pow'.mono' (continuous_id.pow k).aestronglyMeasurable ?_
  exact Eventually.of_forall (fun x=>by simp [Real.norm_eq_abs,abs_pow])

lemma sphereNormal_centered_mean : ∫ x:ℝ,x^2-1 ∂sphereNormal=0:=by
  rw [integral_sub (sphereNormal_integrable_pow 2) (integrable_const _),sphereNormal_second,integral_const]
  simp [sphereNormal]
lemma sphereNormal_centered_var : ∫ x:ℝ,(x^2-1)^2 ∂sphereNormal=2:=by
  have hi2:=sphereNormal_integrable_pow 2
  have hi4:=sphereNormal_integrable_pow 4
  have h:(fun x:ℝ=>(x^2-1)^2)=(fun x=>x^4-2*x^2+1):=by funext x;ring
  rw [h]
  have ha:=integral_add (hi4.sub (hi2.const_mul 2)) (integrable_const (μ:=sphereNormal) (1:ℝ))
  have hb:=integral_sub hi4 (hi2.const_mul 2)
  rw [show (∫ x:ℝ,x^4-2*x^2+1 ∂sphereNormal)=
    (∫ x:ℝ,x^4-2*x^2 ∂sphereNormal)+(∫ _x:ℝ,1 ∂sphereNormal) from ha,
    show (∫ x:ℝ,x^4-2*x^2 ∂sphereNormal)=
    (∫ x:ℝ,x^4 ∂sphereNormal)-(∫ x:ℝ,2*x^2 ∂sphereNormal) from hb,
    integral_const_mul,sphereNormal_second,sphereNormal_fourth,integral_const]
  norm_num [sphereNormal]

-- Factorization and variance are genuine moments of the finite product law.
lemma sphereNormal_centered_integrable : Integrable (fun x:ℝ=>x^2-1) sphereNormal :=
  (sphereNormal_integrable_pow 2).sub (integrable_const _)
lemma sphereNormal_centered_sq_integrable:Integrable (fun x:ℝ=>(x^2-1)^2) sphereNormal :=by
  have h:(fun x:ℝ=>(x^2-1)^2)=(fun x=>x^4-2*x^2+1):=by funext x;ring
  rw [h]
  exact ((sphereNormal_integrable_pow 4).sub ((sphereNormal_integrable_pow 2).const_mul 2)).add (integrable_const _)

lemma sphereNormalPi_centered_sq_cross_integrable {d:ℕ} (i j:Fin d):
    Integrable (fun x:R245.HeatSpace d=>(x i^2-1)*(x j^2-1)) (sphereNormalPi d) :=by
  classical
  by_cases hij:i=j
  · subst j
    let F (k:Fin d) (x:ℝ):ℝ:=if k=i then (x^2-1)^2 else 1
    have hI (k:Fin d):Integrable (F k) sphereNormal :=by
      by_cases hk:k=i
      · subst k;simpa [F] using sphereNormal_centered_sq_integrable
      · simpa [F,hk] using (integrable_const (μ:=sphereNormal) (1:ℝ))
    have h:=Integrable.fin_nat_prod hI
    have he:(fun x:R245.HeatSpace d=>∏ k,F k (x k))=(fun x=>(x i^2-1)*(x i^2-1)):=by
      funext x
      simp [F,Finset.prod_ite_eq',pow_two]
    rw [he] at h
    exact h
  · let F (k:Fin d) (x:ℝ):ℝ:=if k=i ∨ k=j then x^2-1 else 1
    have hI (k:Fin d):Integrable (F k) sphereNormal :=by
      by_cases hk:k=i∨k=j
      · simpa [F,hk] using sphereNormal_centered_integrable
      · simpa [F,hk] using (integrable_const (μ:=sphereNormal) (1:ℝ))
    have h:=Integrable.fin_nat_prod hI
    have he:(fun x:R245.HeatSpace d=>∏ k,F k (x k))=(fun x=>(x i^2-1)*(x j^2-1)):=by
      funext x
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hj:j∈(Finset.univ.erase i:Finset (Fin d)):=Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
      rw [←Finset.mul_prod_erase _ _ hj]
      have h0:∏ k∈(Finset.univ.erase i).erase j,F k (x k)=1:=by
        apply Finset.prod_eq_one
        intro k hk
        have hki:=Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
        simp [F,hki.1,(Finset.mem_erase.mp hk).1]
      simp [F,h0,hij,Ne.symm hij]
    rw [he] at h
    exact h

lemma sphereNormalPi_centered_sq_cross {d:ℕ} (i j:Fin d):
    (∫ x:R245.HeatSpace d,(x i^2-1)*(x j^2-1) ∂sphereNormalPi d)=if i=j then 2 else 0 :=by
  classical
  by_cases hij:i=j
  · subst j
    rw [if_pos rfl]
    have he:(fun x:R245.HeatSpace d=>(x i^2-1)*(x i^2-1))=
        fun x=>∏ k:Fin d,if k=i then (x k^2-1)^2 else 1:=by
      funext x
      simp [Finset.prod_ite_eq',pow_two]
    unfold sphereNormalPi
    rw [he,integral_fin_nat_prod_eq_prod (fun k x=>if k=i then (x^2-1)^2 else 1)]
    have he2 (k:Fin d):(∫ x:ℝ,if k=i then (x^2-1)^2 else 1 ∂sphereNormal)=(if k=i then (2:ℝ) else 1):=by
      split_ifs with hk
      · simp [hk,sphereNormal_centered_var]
      · simp [hk]
    simp_rw [he2]
    simp [Finset.prod_ite_eq']
  · rw [if_neg hij]
    have he:(fun x:R245.HeatSpace d=>(x i^2-1)*(x j^2-1))=
        fun x=>∏ k:Fin d,(if k=i then x k^2-1 else 1)*(if k=j then x k^2-1 else 1):=by
      funext x
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    unfold sphereNormalPi
    rw [he,integral_fin_nat_prod_eq_prod (fun k x=>(if k=i then x^2-1 else 1)*(if k=j then x^2-1 else 1))]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hij,sphereNormal_centered_mean]

theorem sphereNormalPi_radius_variance (d:ℕ):
    (∫ x:R245.HeatSpace d,(R245.radiusSq x-(d:ℝ))^2 ∂sphereNormalPi d)=2*(d:ℝ) :=by
  have he:(fun x:R245.HeatSpace d=>(R245.radiusSq x-(d:ℝ))^2)=
      fun x=>∑ i:Fin d,∑ j:Fin d,(x i^2-1)*(x j^2-1):=by
    funext x
    unfold R245.radiusSq
    rw [←Finset.sum_mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,pow_two]
  rw [he,integral_finset_sum _ (fun i hi=>integrable_finset_sum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable i j))]
  simp_rw [integral_finset_sum _ (fun j hj=>sphereNormalPi_centered_sq_cross_integrable _ j),sphereNormalPi_centered_sq_cross]
  simp [Finset.sum_ite_eq',mul_comm]

#print axioms sphereGaussCoordProb_eq_pi
#print axioms sphereNormalPi_radius_variance
end
end R248.Actual
