import R411.ScalarHilbertL2
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def scalarTail (r : ℝ) (f : ℝ→ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ,sharpTailKernel r (x-y)*f y

lemma scalarTail_star_eq (f : ℝ→ℂ) (x : ℝ) :
    scalarHilbertStar f x=⨆ r : {r : ℝ//0<r},‖scalarTail r.val f x‖ₑ := by
  unfold scalarHilbertStar scalarTail
  simp_rw [scalarTail_change]

lemma scalarTail_add {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (f+g) x=scalarTail r f x+scalarTail r g x := by
  unfold scalarTail
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (scalarTail_integrable r hr x hf hfm) (scalarTail_integrable r hr x hg hgm)]

lemma scalarTail_sub {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (f-g) x=scalarTail r f x-scalarTail r g x := by
  unfold scalarTail
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (scalarTail_integrable r hr x hf hfm) (scalarTail_integrable r hr x hg hgm)]

lemma scalarTail_sum {I : Type*} [Fintype I] (b : I→ℝ→ℂ) (hb : ∀ i,Integrable (b i))
    (hbm : ∀ i,Measurable (b i)) {r : ℝ} (hr : 0<r) (x : ℝ) :
    scalarTail r (∑ i,b i) x=∑ i,scalarTail r (b i) x := by
  unfold scalarTail
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>scalarTail_integrable r hr x (hb i) (hbm i))]

lemma scalarTailKernel_norm_by_dist (r t : ℝ) :
    ‖sharpTailKernel r t‖≤|t|⁻¹ := by
  unfold sharpTailKernel
  by_cases h : t∈symmetricTail r
  · rw [indicator_of_mem h,norm_mul,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have hπ : Real.pi⁻¹≤1 := by
      have H := inv_anti₀ zero_lt_one (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three])
      simpa using H
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (inv_nonneg.mpr (abs_nonneg t))
  · rw [indicator_of_notMem h,norm_zero]
    positivity

lemma scalarKernel_far_difference {r x c y h : ℝ} (hr : 0<r) (hh : 0<h)
    (hx : 2*h<abs (x-c)) (hy : abs (y-c)≤h) (hfar : h< abs (r - abs (x-c))) :
    ‖sharpTailKernel r (x-y)-sharpTailKernel r (x-c)‖≤2*h/((abs (x-c))^2) := by
  let d := |x-c|
  have hd : 0<d := by dsimp [d]; linarith
  have hdist : d-h≤abs (x-y) := by
    have H := abs_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by ring] at H
    dsimp [d]
    linarith
  have hdistU : abs (x-y)≤d+h := by
    have H := abs_add_le (x-c) (c-y)
    rw [show x-c+(c-y)=x-y by ring,abs_sub_comm c y] at H
    exact H.trans (add_le_add_left hy _)
  have hxy : 0<abs (x-y) := by dsimp [d] at hdist; linarith
  have hcases : r<d-h ∨ d+h<r := by
    change h< |r-d| at hfar
    rcases lt_or_ge (r-d) 0 with hh'|hh'
    · rw [abs_of_neg hh'] at hfar
      left; linarith
    · rw [abs_of_nonneg hh'] at hfar
      right; linarith
  rcases hcases with hsmall|hlarge
  · have hy' : x-y∈symmetricTail r := hsmall.trans_le hdist
    have hc' : x-c∈symmetricTail r := by change r<d; linarith
    rw [sharpTailKernel,indicator_of_mem hy',sharpTailKernel,indicator_of_mem hc',← mul_sub,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have Hdiff : ((x-y:ℝ):ℂ)⁻¹-((x-c:ℝ):ℂ)⁻¹=((y-c:ℝ):ℂ)/(((x-y:ℝ):ℂ)*((x-c:ℝ):ℂ)) := by
      have h1 : x-y≠0 := abs_pos.mp hxy
      have h2 : x-c≠0 := abs_pos.mp hd
      rw [inv_sub_inv (show ((x-y:ℝ):ℂ)≠0 by exact_mod_cast h1) (show ((x-c:ℝ):ℂ)≠0 by exact_mod_cast h2)]
      congr 1
      push_cast
      ring
    rw [Hdiff,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    have hπ : Real.pi⁻¹≤1 := by simpa using (inv_anti₀ zero_lt_one (show (1:ℝ)≤Real.pi by linarith [Real.pi_gt_three]))
    refine (mul_le_mul_of_nonneg_right hπ (by positivity)).trans ?_
    rw [one_mul]
    refine (div_le_div_of_nonneg_right hy (by positivity)).trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change 2*h<d at hx
    change h*d^2≤2*h*(abs (x-y)*d)
    have H1 : d≤2*abs (x-y) := by linarith
    have H2 := mul_le_mul_of_nonneg_right H1 (show 0≤h*d by positivity)
    nlinarith
  · have hy' : x-y∉symmetricTail r := fun h'=>not_lt_of_ge (hdistU.trans hlarge.le) h'
    have hc' : x-c∉symmetricTail r := fun h'=>by change r<d at h'; linarith
    rw [sharpTailKernel,indicator_of_notMem hy',sharpTailKernel,indicator_of_notMem hc',sub_zero,norm_zero]
    positivity

lemma scalarBadTail_far (b : ℝ→ℂ) (hb : Integrable b) (hbm : Measurable b)
    (c h : ℝ) (hh : 0<h) (hsupp : ∀ y,abs (y-c)>h →b y=0) (hm : (∫ y,b y)=0)
    {x r : ℝ} (hr : 0<r) (hx : 2*h<abs (x-c)) (hfar : h< abs (r - abs (x-c))) :
    ‖scalarTail r b x‖≤(2*h/((abs (x-c))^2))*(∫ y,‖b y‖) := by
  unfold scalarTail
  have HE : (∫ y : ℝ, sharpTailKernel r (x-y)*b y)=
      ∫ y : ℝ,(sharpTailKernel r (x-y)-sharpTailKernel r (x-c))*b y := by
    simp_rw [sub_mul]
    rw [integral_sub (scalarTail_integrable r hr x hb hbm) (hb.const_mul _),integral_const_mul,hm,mul_zero,sub_zero]
  rw [HE,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hb.norm.const_mul _)
  filter_upwards with y
  by_cases hy : abs (y-c)≤h
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (scalarKernel_far_difference hr hh hx hy hfar) (norm_nonneg _)
  · rw [hsupp y (lt_of_not_ge hy),norm_zero,mul_zero,norm_zero,mul_zero]

lemma scalarBadTail_near (b : ℝ→ℂ) (hb : Integrable b) (hbm : Measurable b)
    (c h : ℝ) (hh : 0<h) (hsupp : ∀ y,abs (y-c)>h →b y=0)
    {x r : ℝ} (hr : 0<r) (hx : 2*h<abs (x-c)) :
    ‖scalarTail r b x‖≤h⁻¹*(∫ y,‖b y‖) := by
  unfold scalarTail
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hb.norm.const_mul _)
  filter_upwards with y
  by_cases hy : abs (y-c)≤h
  · have H := abs_add_le (x-y) (y-c)
    rw [show x-y+(y-c)=x-c by ring] at H
    have hxy : h≤abs (x-y) := by linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((scalarTailKernel_norm_by_dist r _).trans (inv_anti₀ hh hxy)) (norm_nonneg _)
  · rw [hsupp y (lt_of_not_ge hy),norm_zero,mul_zero,norm_zero,mul_zero]


end
end R411
