import Gilbert.JointUpperGaussian
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal NNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 1800000

def selFun {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (j:Fin d) (x:ℝ) : ℝ :=
  if j=i then f x else 1
lemma sel_prod {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (x:Space d) :
    ∏ j,selFun i f j (x j)=f (x i) := by
  rw [Finset.prod_eq_single i]
  · simp [selFun]
  · intro j hj hji; simp [selFun,hji]
  · simp
lemma sel_int_prod {d:ℕ} (i:Fin d) (f:ℝ→ℝ) :
    ∏ j:Fin d, (∫ x,selFun i f j x ∂γ)=∫ x,f x ∂γ := by
  rw [Finset.prod_eq_single i]
  · simp [selFun]
  · intro j hj hji; simp [selFun,hji]
  · simp

lemma sel_meas {d:ℕ} (i j:Fin d) (f:ℝ→ℝ) (hf:Measurable f) : Measurable (selFun i f j) := by
  by_cases h:j=i
  · exact (show Measurable (fun x=>if j=i then f x else (1:ℝ)) by simpa only [if_pos h] using hf)
  · exact (show Measurable (fun x=>if j=i then f x else (1:ℝ)) by simp only [if_neg h]; exact measurable_const)
lemma sel_integrable {d:ℕ} (i j:Fin d) (f:ℝ→ℝ) (hf:Integrable f γ) : Integrable (selFun i f j) γ := by
  by_cases h:j=i
  · exact (show Integrable (fun x=>if j=i then f x else (1:ℝ)) γ by simpa only [if_pos h] using hf)
  · exact (show Integrable (fun x=>if j=i then f x else (1:ℝ)) γ by simp only [if_neg h]; exact integrable_const _)
theorem gaussian_single_integral {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (hf:Measurable f) :
    ∫ x:Space d,f (x i) ∂gaussianSpace d=∫ x,f x ∂γ := by
  simp_rw [←sel_prod i f]
  rw [gaussian_prod (selFun i f) (fun j=>sel_meas i j f hf),sel_int_prod]

theorem gaussian_single_integrable {d:ℕ} (i:Fin d) (f:ℝ→ℝ) (hf:Integrable f γ) :
    Integrable (fun x:Space d=>f (x i)) (gaussianSpace d) := by
  simp_rw [←sel_prod i f]
  exact gaussian_prod_integrable (selFun i f) (fun j=>sel_integrable i j f hf)

lemma double_prod {d:ℕ} (i j:Fin d) (f h:ℝ→ℝ) (x:Space d) :
    ∏ k,selFun i f k (x k)*selFun j h k (x k)=f (x i)*h (x j) := by
  rw [Finset.prod_mul_distrib,sel_prod,sel_prod]
lemma sel_gauss_integral_mul {d:ℕ} (i j:Fin d) (hij:i≠j) (f h:ℝ→ℝ) (k:Fin d) :
    ∫ x,selFun i f k x*selFun j h k x ∂γ=
      (∫ x,selFun i f k x ∂γ)*(∫ x,selFun j h k x ∂γ) := by
  by_cases hi:k=i
  · subst k; simp [selFun,hij]
  · simp [selFun,hi]
theorem gaussian_double_integral {d:ℕ} (i j:Fin d) (hij:i≠j)
    (f h:ℝ→ℝ) (hf:Measurable f) (hh:Measurable h) :
    ∫ x:Space d,f (x i)*h (x j) ∂gaussianSpace d=
      (∫ x,f x ∂γ)*(∫ x,h x ∂γ) := by
  simp_rw [←double_prod i j f h]
  rw [gaussian_prod (fun k x=>selFun i f k x*selFun j h k x) (fun k=>(sel_meas i k f hf).mul (sel_meas j k h hh))]
  simp_rw [sel_gauss_integral_mul i j hij f h]
  rw [Finset.prod_mul_distrib,sel_int_prod,sel_int_prod]

theorem gaussian_double_integrable {d:ℕ} (i j:Fin d) (hij:i≠j)
    (f h:ℝ→ℝ) (hf:Integrable f γ) (hh:Integrable h γ) :
    Integrable (fun x:Space d=>f (x i)*h (x j)) (gaussianSpace d) := by
  simp_rw [←double_prod i j f h]
  apply gaussian_prod_integrable (fun k x=>selFun i f k x*selFun j h k x)
  intro k
  by_cases hi:k=i
  · subst k; simpa [selFun,hij] using hf
  · have H:=sel_integrable j k h hh
    simpa only [selFun,if_neg hi,one_mul] using H

def step (t x:ℝ) : ℝ := if t ≤ x then 1 else 0
lemma step_meas (t:ℝ) : Measurable (step t) := by
  have he : step t = (Ici t).indicator (fun _ => (1:ℝ)) := by ext x; simp [step,Set.indicator]
  rw [he]; exact measurable_const.indicator measurableSet_Ici
lemma step_nonneg (t x:ℝ) : 0 ≤ step t x := by unfold step; split_ifs <;> norm_num
lemma step_le_one (t x:ℝ) : step t x ≤ 1 := by unfold step; split_ifs <;> norm_num
lemma step_int (t:ℝ) : Integrable (step t) γ := (integrable_const (1:ℝ) (μ:=γ)).mono' (step_meas _).aestronglyMeasurable
  (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (step_nonneg _ _)]; exact step_le_one _ _)
lemma integral_step (t:ℝ) : ∫ x,step t x ∂γ=capMass t := by
  have he : step t = (Ici t).indicator (fun _ => (1:ℝ)) := by ext x; simp [step,Set.indicator]
  rw [he,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one]; rfl
lemma step_mul_second_int (t:ℝ) : Integrable (fun x=>step t x*x^2) γ := by
  have he : (fun x=>step t x*x^2)=(Ici t).indicator (fun x=>x^2) := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he]; exact (gaussian_sq_int).indicator measurableSet_Ici
lemma integral_step_second (t:ℝ) : (∫ x,step t x*x^2 ∂γ)=capSecond t := by
  have he : (fun x=>step t x*x^2)=(Ici t).indicator (fun x=>x^2) := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he,integral_indicator measurableSet_Ici]; rfl
lemma step_mul_first_int (t:ℝ) : Integrable (fun x=>step t x*x) γ := by
  have he : (fun x=>step t x*x)=(Ici t).indicator id := by
    ext x; by_cases hx:t ≤ x <;> simp [step,hx,Set.indicator]
  rw [he]
  exact ((memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ:=0) (v:=1) 1)).indicator measurableSet_Ici)

lemma step_first_lower (t:ℝ) : t*capMass t ≤ ∫ x,step t x*x ∂γ := by
  have ht (x:ℝ) : t*step t x ≤ step t x*x := by unfold step; split_ifs with hx <;> simp [hx]
  have H := integral_mono ((step_int t).const_mul _) (step_mul_first_int _) ht
  rw [integral_const_mul,integral_step] at H
  exact H

lemma gsNorm_sq (d:ℕ) (x:Space d) : ‖x‖^2=∑ i, (x i)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs,sq_abs]

lemma gaussian_normsq_int (d:ℕ) : Integrable (fun x:Space d=>‖x‖^2) (gaussianSpace d) := by
  simp_rw [gsNorm_sq]
  exact integrable_finset_sum _ fun i _=>gaussian_single_integrable i _ (gaussian_sq_int)

lemma gaussian_cap_coord {d:ℕ} (i:Fin d) (t:ℝ) :
    ∫ x:Space d, step t (x i) ∂gaussianSpace d=capMass t :=
  (gaussian_single_integral i _ (step_meas t)).trans (integral_step t)

lemma gaussian_cap_normsq_coord {d:ℕ} (i:Fin d) (t:ℝ) :
    ∫ x:Space d,step t (x i)*‖x‖^2 ∂gaussianSpace d=((d:ℝ)-1)*capMass t+capSecond t := by
  classical
  have hi (j:Fin d) : Integrable (fun x:Space d=>step t (x i)*(x j)^2) (gaussianSpace d) := by
    by_cases h:i=j
    · subst j; exact gaussian_single_integrable i _ (step_mul_second_int t)
    · exact gaussian_double_integrable i j h _ _ (step_int t) (gaussian_sq_int)
  simp_rw [gsNorm_sq,Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _=>hi j),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [gaussian_single_integral i (fun x=>step t x*x^2) ((step_meas _).mul (by fun_prop)),integral_step_second]
  have eq : ∀ j∈Finset.univ.erase i,
    (∫ x:Space d,step t (x i)*(x j)^2 ∂gaussianSpace d)=capMass t := by
    intro j hj
    rw [gaussian_double_integral i j (Finset.mem_erase.mp hj).1.symm (step t) (fun x:ℝ=>x^2) (step_meas t) (by fun_prop),
      integral_step,gaussian_square,mul_one]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by have h:=i.isLt; omega),Nat.cast_one]

lemma gaussian_coord_eq_dot {d:ℕ} (i:Fin d) (x:Space d) :
    inner ℝ x (EuclideanSpace.single i (1:ℝ))=x i := by simp [EuclideanSpace.inner_single_right]

def capSelect {d:ℕ} (t:ℝ) (z g:Space d) : ℝ := step (t*‖z‖) (inner ℝ g z)
lemma capSelect_meas {d:ℕ} (t:ℝ) (z:Space d) : Measurable (capSelect t z) :=
  (step_meas _).comp (by fun_prop)

theorem cap_axis {d:ℕ} (hd:0<d) {z:Space d} (hz:z≠0) :
    ∃ (i:Fin d) (T:Space d≃ₗᵢ[ℝ] Space d),
      (∀ g,inner ℝ (T g) z=‖z‖*g i) ∧ ∀ t g,capSelect t z (T g)=step t (g i) := by
  let i : Fin d := ⟨0,hd⟩
  let w : Space d := EuclideanSpace.single i 1
  let u : Space d := ‖z‖⁻¹ • z
  have hnorm : 0<‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖=1 := by dsimp[u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  have hw : ‖w‖=1 := by simp[w]
  let T := (ℝ ∙ (w-u))ᗮ.reflection
  have hT : T w=u := Submodule.reflection_sub (by rw [hw,hu])
  have hz' : ‖z‖ • u=z := by dsimp[u]; rw [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  have he (g:Space d) : inner ℝ (T g) z=‖z‖*g i := by
    conv_lhs => rw [←hz',real_inner_smul_right,←hT,T.inner_map_map]
    exact congrArg (fun z':ℝ=>‖z‖*z') (gaussian_coord_eq_dot i g)
  refine ⟨i,T,he,?_⟩
  intro t g
  unfold capSelect step
  simp only [he]
  by_cases hh:t ≤ g i
  · simp [hh,show t*‖z‖ ≤ ‖z‖*g i by rw [mul_comm ‖z‖];exact mul_le_mul_of_nonneg_right hh hnorm.le]
  · simp [hh,show ¬ t*‖z‖ ≤ ‖z‖*g i by rw [mul_comm ‖z‖]; exact not_le.mpr (mul_lt_mul_of_pos_right (lt_of_not_ge hh) hnorm)]

lemma capSelect_nonneg {d:ℕ} (t:ℝ) (z g:Space d) : 0 ≤ capSelect t z g := step_nonneg _ _
lemma capSelect_le_one {d:ℕ} (t:ℝ) (z g:Space d) : capSelect t z g ≤ 1 := step_le_one _ _
lemma capSelect_int {d:ℕ} (t:ℝ) (z:Space d) : Integrable (capSelect t z) (gaussianSpace d) :=
  (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' (capSelect_meas t z).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (capSelect_nonneg _ _ _)]; exact capSelect_le_one _ _ _)

lemma capSelect_normsq_int {d:ℕ} (t:ℝ) (z:Space d) :
    Integrable (fun x=>capSelect t z x*‖x‖^2) (gaussianSpace d) := by
  apply (gaussian_normsq_int d).mono' ((capSelect_meas _ _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (capSelect_nonneg _ _ _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (capSelect_le_one _ _ _) (sq_nonneg _) |>.trans_eq (one_mul _)

lemma capSelect_inner_int {d:ℕ} (t:ℝ) (z:Space d) :
    Integrable (fun x=>capSelect t z x*inner ℝ x z) (gaussianSpace d) := by
  apply ((gaussian_normsq_int d).add (integrable_const 1) |>.const_mul ‖z‖).mono'
    ((capSelect_meas _ _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (capSelect_nonneg _ _ _)]
  have H := abs_real_inner_le_norm x z
  have H' : ‖x‖ ≤ ‖x‖^2+1 := by nlinarith [sq_nonneg (‖x‖-1)]
  calc
    _ ≤ 1*(‖x‖*‖z‖) := mul_le_mul (capSelect_le_one _ _ _) H (abs_nonneg _) (by norm_num)
    _ ≤ ‖z‖*(‖x‖^2+1) := by rw [one_mul,mul_comm ‖x‖ ‖z‖]; exact mul_le_mul_of_nonneg_left H' (norm_nonneg _)

lemma gaussian_rotate_integral {d:ℕ} (T:Space d≃ₗᵢ[ℝ] Space d) (F:Space d→ℝ)
    (hF:Measurable F) :
    ∫ x,F (T x) ∂gaussianSpace d=∫ x,F x ∂gaussianSpace d := by
  rw [←integral_map T.continuous.measurable.aemeasurable hF.aestronglyMeasurable,gaussian_rotation]

theorem capSelect_moments {d:ℕ} (hd:0<d) {z:Space d} (hz:z≠0) (t:ℝ) :
    ((∫ g,capSelect t z g ∂gaussianSpace d)=capMass t) ∧
    t*capMass t*‖z‖ ≤ ∫ g,capSelect t z g*inner ℝ g z ∂gaussianSpace d ∧
    (∫ g,capSelect t z g*‖g‖^2 ∂gaussianSpace d)=((d:ℝ)-1)*capMass t+capSecond t := by
  obtain ⟨i,T,hT,hcap⟩ := cap_axis hd hz
  constructor
  · rw [←gaussian_rotate_integral T _ (capSelect_meas _ _)]
    simp_rw [hcap]; exact gaussian_cap_coord i t
  constructor
  · rw [←gaussian_rotate_integral T _ ((capSelect_meas _ _).mul (by fun_prop))]
    simp_rw [hcap,hT]
    have he : (fun g:Space d=>step t (g i)*(‖z‖*g i))=(fun g=>‖z‖*(step t (g i)*g i)) := by ext g; ring
    rw [he,integral_const_mul,gaussian_single_integral i (fun x=>step t x*x) ((step_meas _).mul measurable_id)]
    exact (by
      rw [mul_comm (t*capMass t) ‖z‖]
      exact mul_le_mul_of_nonneg_left (step_first_lower t) (norm_nonneg _))
  · rw [←gaussian_rotate_integral T _ ((capSelect_meas _ _).mul (by fun_prop))]
    simp_rw [hcap,T.norm_map]
    exact gaussian_cap_normsq_coord i t
end GS.JointUpper
