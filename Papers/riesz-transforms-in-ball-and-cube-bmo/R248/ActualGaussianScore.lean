import R248.ActualCubeLaw
import R245.ActualLowerComplete

/-! Actual Gaussian coordinate score orthogonality, including off-diagonal
terms, and a dimension-free Bessel receiver for any bounded real datum. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem heat1_centered_first {t:ℝ} (ht:0<t) (x:ℝ):
    ∫ y,(y-x)*R245.heat1 t x y=0:=by
  have H:=R245.heat1_gauss_moment_one t 0 x ht le_rfl
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  simp at H
  simp_rw [sub_mul]
  rw [integral_sub hI ((R245.heat1_integrable t x ht).const_mul x),integral_const_mul,R245.heat1_mass t x ht,mul_one,H,sub_self]

theorem heat1_centered_integrable {t:ℝ} (ht:0<t) (x:ℝ):
    Integrable (fun y=>(y-x)*R245.heat1 t x y):=by
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  simpa only [sub_mul] using hI.sub ((R245.heat1_integrable t x ht).const_mul x)

theorem heat1_centered_second_integrable {t:ℝ} (ht:0<t) (x:ℝ):
    Integrable (fun y=>(y-x)^2*R245.heat1 t x y):=by
  have hI2:Integrable (fun y=>y^2*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 2
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by
    simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  apply ((hI2.sub (hI.const_mul (2*x))).add ((R245.heat1_integrable t x ht).const_mul (x^2))).congr
  exact Eventually.of_forall fun y=>by simp only [Pi.add_apply,Pi.sub_apply];ring

theorem heat1_centered_second {t:ℝ} (ht:0<t) (x:ℝ):
    ∫ y,(y-x)^2*R245.heat1 t x y=2*t:=by
  have H1:=R245.heat1_gauss_moment_one t 0 x ht le_rfl
  have H2:=R245.heat1_gauss_moment_two t 0 x ht le_rfl
  simp at H1 H2
  have hI2:Integrable (fun y=>y^2*R245.heat1 t x y):=by simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 2
  have hI:Integrable (fun y=>y*R245.heat1 t x y):=by simpa using R245.heat1_gauss_poly_integrable t 0 x ht le_rfl 1
  have he:(fun y=>(y-x)^2*R245.heat1 t x y)=(fun y=>y^2*R245.heat1 t x y-(2*x)*(y*R245.heat1 t x y)+x^2*R245.heat1 t x y):=funext fun y=>by ring
  rw [he]
  have hA:Integrable (fun y=>y^2*R245.heat1 t x y-(2*x)*(y*R245.heat1 t x y)):=hI2.sub (hI.const_mul (2*x))
  rw [integral_add hA ((R245.heat1_integrable t x ht).const_mul (x^2)),
    integral_sub hI2 (hI.const_mul (2*x)),integral_const_mul,integral_const_mul,R245.heat1_mass t x ht,H1,H2]
  ring

def gaussianPairFactor {d:ℕ} (t:ℝ) (x:R245.HeatSpace d) (i j k:Fin d) (y:ℝ):ℝ:=
    (if k=i then y-x k else 1)*(if k=j then y-x k else 1)*R245.heat1 t (x k) y

theorem gaussianPairFactor_integrable {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (i j k:Fin d):
    Integrable (gaussianPairFactor t x i j k):=by
  change Integrable (fun y=>(if k=i then y-x k else 1)*(if k=j then y-x k else 1)*R245.heat1 t (x k) y)
  by_cases hi:k=i <;> by_cases hj:k=j
  · simpa only [if_pos hi,if_pos hj,←pow_two] using heat1_centered_second_integrable ht (x k)
  · simpa only [if_pos hi,if_neg hj,mul_one] using heat1_centered_integrable ht (x k)
  · simpa only [if_neg hi,if_pos hj,one_mul] using heat1_centered_integrable ht (x k)
  · simpa only [if_neg hi,if_neg hj,one_mul] using R245.heat1_integrable t (x k) ht

theorem gaussianPairFactor_integral {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (i j k:Fin d):
    ∫ y,gaussianPairFactor t x i j k y=if k=i then (if k=j then 2*t else 0) else (if k=j then 0 else 1):=by
  by_cases hi:k=i <;> by_cases hj:k=j
  · simpa only [gaussianPairFactor,if_pos hi,if_pos hj,←pow_two] using heat1_centered_second ht (x k)
  · simpa only [gaussianPairFactor,if_pos hi,if_neg hj,mul_one] using heat1_centered_first ht (x k)
  · simpa only [gaussianPairFactor,if_neg hi,if_pos hj,one_mul] using heat1_centered_first ht (x k)
  · simpa only [gaussianPairFactor,if_neg hi,if_neg hj,one_mul] using R245.heat1_mass t (x k) ht

theorem gaussianPairKernel_eq {d:ℕ} (t:ℝ) (x y:R245.HeatSpace d) (i j:Fin d):
    (∏ k:Fin d,gaussianPairFactor t x i j k (y k))=
      (y i-x i)*(y j-x j)*R245.heatKernel d t x y:=by
  unfold gaussianPairFactor R245.heatKernel
  simp_rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq']

theorem gaussianPairKernel_integrable {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (i j:Fin d):
    Integrable (fun y=>(y i-x i)*(y j-x j)*R245.heatKernel d t x y):=by
  have H:Integrable (fun y:R245.HeatSpace d=>∏ k:Fin d,gaussianPairFactor t x i j k (y k)):=by
    simpa [volume_pi] using (Integrable.fin_nat_prod (fun k:Fin d=>gaussianPairFactor_integrable ht x i j k))
  apply H.congr
  exact Eventually.of_forall (fun y=>gaussianPairKernel_eq t x y i j)

theorem gaussianPairKernel_integral {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (i j:Fin d):
    ∫ y,(y i-x i)*(y j-x j)*R245.heatKernel d t x y=if i=j then 2*t else 0:=by
  simp_rw [←gaussianPairKernel_eq]
  rw [integral_fintype_prod_volume_eq_prod]
  simp_rw [gaussianPairFactor_integral ht]
  by_cases hij:i=j
  · subst j
    have H:∀ k:Fin d,(if k=i then (if k=i then 2*t else 0) else (if k=i then 0 else 1))=(if k=i then 2*t else 1):=fun k=>by by_cases hk:k=i <;> simp [hk]
    simp_rw [H]
    simp [Finset.prod_ite_eq']
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij])

def gaussianLinearScore {d:ℕ} (x y:R245.HeatSpace d) (v:Fin d→ℝ):ℝ:=
    ∑ i,v i*(y i-x i)

theorem gaussianLinearScore_integrable_sq {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun y=>(gaussianLinearScore x y v)^2*R245.heatKernel d t x y):=by
  let F:=fun i j:Fin d=>fun y:R245.HeatSpace d=>v i*v j*((y i-x i)*(y j-x j)*R245.heatKernel d t x y)
  have hI (i j:Fin d):Integrable (F i j):=(gaussianPairKernel_integrable ht x i j).const_mul _
  apply (integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hI i j))).congr
  exact Eventually.of_forall fun y=>by
    dsimp only
    unfold F gaussianLinearScore
    symm
    rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring

theorem gaussianLinearScore_moment {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    ∫ y,(gaussianLinearScore x y v)^2*R245.heatKernel d t x y=2*t*∑ i,(v i)^2:=by
  let F:=fun i j:Fin d=>fun y:R245.HeatSpace d=>v i*v j*((y i-x i)*(y j-x j)*R245.heatKernel d t x y)
  have hI (i j:Fin d):Integrable (F i j):=(gaussianPairKernel_integrable ht x i j).const_mul _
  have he:∀ y:R245.HeatSpace d,(gaussianLinearScore x y v)^2*R245.heatKernel d t x y=∑ i,∑ j,F i j y:=by
    intro y
    unfold F gaussianLinearScore
    rw [pow_two,Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _;ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))]
  have hE:∀ i:Fin d,(∫ y:R245.HeatSpace d,∑ j,F i j y)=∑ j,v i*v j*(if i=j then 2*t else 0):=by
    intro i
    rw [integral_finset_sum _ (fun j _=>hI i j)]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    rw [integral_const_mul,gaussianPairKernel_integral ht]
  simp_rw [hE]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp;ring
  · intro j hj hji;simp [Ne.symm hji]
  · intro hi;exact (hi (Finset.mem_univ i)).elim

end
end R248.Actual
