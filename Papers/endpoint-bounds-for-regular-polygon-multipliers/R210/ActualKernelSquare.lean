import R210.ActualL2Convolution
import R210.ActualSublinearInterpolation
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def packetConv (s:Spectrum) (f:Plane→ℂ) (x:Plane):ℂ:=∫ y,s.inverse (x-y)*f y

def packetSq {ι:Type*} [Fintype ι] (s:ι→Spectrum) (f:Plane→ℂ) (x:Plane):ℝ:=Real.sqrt (∑ j,‖packetConv (s j) f x‖^2)

lemma packetConv_continuous (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):Continuous (packetConv s f):=by
  have hInt:Integrable (fun ξ=>s ξ*F (hf.toLp f) ξ):=s.mem2.integrable_mul (Lp.memLp _)
  have H:packetConv s f=𝓕⁻ (fun ξ=>s ξ*F (hf.toLp f) ξ):=by
    funext x
    exact (actual_L2_convolution_rep s hf x).symm
  rw [H];exact R493.fupInverse_continuous hInt

lemma packetConv_ae (s:Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    packetConv s f=ᵐ[volume] T s.symbol (hf.toLp f):=by
  have hInt:Integrable (fun ξ=>s ξ*F (hf.toLp f) ξ):=s.mem2.integrable_mul (Lp.memLp _)
  have H:packetConv s f=𝓕⁻ (fun ξ=>s ξ*F (hf.toLp f) ξ):=funext fun x=>(actual_L2_convolution_rep s hf x).symm
  rw [H]
  exact R493.fupInverse_ae hInt (frequency_mem s.symbol _)

lemma packetSq_sq {ι:Type*} [Fintype ι] (s:ι→Spectrum) (f:Plane→ℂ) (x:Plane):
    packetSq s f x^2=∑ j,‖packetConv (s j) f x‖^2:=Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)

lemma packetSq_continuous {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f:Plane→ℂ} (hf:MemLp f 2 volume):
    Continuous (packetSq s f):=by
  unfold packetSq
  exact (continuous_finset_sum _ (fun j _=>(packetConv_continuous (s j) hf).norm.pow 2)).sqrt

lemma packetConv_add (s:Spectrum) {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) (x:Plane):
    packetConv s (f+g) x=packetConv s f x+packetConv s g x:=by
  unfold packetConv
  simp_rw [Pi.add_apply,mul_add]
  exact integral_add (kernel_convolution_mem s f hf x) (kernel_convolution_mem s g hg x)

lemma packetSq_add {ι:Type*} [Fintype ι] (s:ι→Spectrum) {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) (x:Plane):
    packetSq s (f+g) x≤packetSq s f x+packetSq s g x:=by
  let a:ι→ℝ:=fun j=>‖packetConv (s j) f x‖
  let b:ι→ℝ:=fun j=>‖packetConv (s j) g x‖
  have H:=Real.sum_mul_le_sqrt_mul_sqrt univ a b
  have HL:packetSq s (f+g) x^2≤(packetSq s f x+packetSq s g x)^2:=by
    rw [packetSq_sq]
    calc
      _≤∑ j,(a j+b j)^2:=by
        apply sum_le_sum
        intro j hj
        rw [packetConv_add _ hf hg]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _=(∑ j,a j^2)+(∑ j,b j^2)+2*(∑ j,a j*b j):=by
        simp_rw [show ∀ j,(a j+b j)^2=a j^2+b j^2+2*(a j*b j) by intro j;ring,sum_add_distrib,mul_sum]
      _≤_:=by
        change ∑ j,a j^2+∑ j,b j^2+2*∑ j,a j*b j≤_
        rw [show ∑ j,a j^2=packetSq s f x^2 from (packetSq_sq s f x).symm,
          show ∑ j,b j^2=packetSq s g x^2 from (packetSq_sq s g x).symm]
        change _≤_
        change ∑ j,a j*b j≤packetSq s f x*packetSq s g x at H
        nlinarith
  have h1:0≤packetSq s (f+g) x:=Real.sqrt_nonneg _
  have h2:0≤packetSq s f x+packetSq s g x:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Actual l² duality for the collection of physical convolutions. The
uniform L¹ bound of all complex linear combinations is the only input. -/
theorem packetSq_top {ι:Type*} [Fintype ι] (s:ι→Spectrum) {B:ℝ} (hB:0≤B)
    (hK:∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(s j).inverse z)∧(∫ z,‖∑ j,c j*(s j).inverse z‖)≤B)
    {f:Plane→ℂ} (hf:MemLp f 2 volume) (a:ℝ) (ha:∀ x,‖f x‖≤a) (x:Plane):
    packetSq s f x≤B*a:=by
  let R:=packetSq s f x
  have hR:0≤R:=Real.sqrt_nonneg _
  have ha0:0≤a:=(norm_nonneg (f (0:Plane))).trans (ha _)
  by_cases h:R=0
  · change R≤_;rw [h];positivity
  let c:ι→ℂ:=fun j=>star (packetConv (s j) f x)/(R:ℂ)
  have hRpos:0<R:=lt_of_le_of_ne hR (Ne.symm h)
  have hC:∑ j,‖c j‖^2≤1:=by
    unfold c
    simp_rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,div_pow,div_eq_mul_inv,←sum_mul]
    rw [←packetSq_sq s f x]
    change R^2*(R^2)⁻¹≤1
    rw [mul_inv_cancel₀ (pow_ne_zero 2 h)]
  have he:∑ j,c j*packetConv (s j) f x=(R:ℂ):=by
    unfold c
    simp_rw [div_mul_eq_mul_div,show ∀ z:ℂ,star z*z=((‖z‖^2:ℝ):ℂ) by intro z;rw [mul_comm,Complex.ofReal_pow];exact Complex.mul_conj' z]
    rw [←sum_div,←Complex.ofReal_sum]
    have HR:∑ j,‖packetConv (s j) f x‖^2=R^2:=(packetSq_sq s f x).symm
    rw [HR,Complex.ofReal_pow,pow_two,mul_div_cancel_left₀ _ (by exact_mod_cast h)]
  have hI:∀ j,Integrable (fun y=>c j*((s j).inverse (x-y)*f y)):=fun j=>(kernel_convolution_mem (s j) f hf x).const_mul _
  have H:(R:ℂ)=∫ y,(∑ j,c j*(s j).inverse (x-y))*f y:=by
    rw [←he]
    unfold packetConv
    simp_rw [←integral_const_mul]
    rw [←integral_finset_sum _ (fun j _=>hI j)]
    apply integral_congr_ae
    filter_upwards with y
    rw [sum_mul]
    apply sum_congr rfl;intro j hj;ring
  let K:Plane→ℝ:=fun z=>‖∑ j,c j*(s j).inverse z‖
  have HK:Integrable K:=(hK c hC).1.norm
  have HQ:Integrable (fun y=>K (x-y)*a):=(HK.comp_sub_left x).mul_const _
  have Hnorm:‖∫ y,(∑ j,c j*(s j).inverse (x-y))*f y‖≤∫ y,K (x-y)*a:=by
    apply norm_integral_le_of_norm_le HQ
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha y) (norm_nonneg _)
  rw [←H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR] at Hnorm
  rw [integral_mul_const,integral_sub_left_eq_self] at Hnorm
  exact Hnorm.trans (mul_le_mul_of_nonneg_right (hK c hC).2 ha0)

end
end R210.Actual
