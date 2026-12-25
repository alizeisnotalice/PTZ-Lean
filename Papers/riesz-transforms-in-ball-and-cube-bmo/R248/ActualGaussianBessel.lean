import R248.ActualGaussianScore
import R248.ActualRealHeatSemigroup

/-! Bessel's inequality for the true Gaussian coordinate scores, proved
from their exact covariance and the nonnegative actual squared residual.
No dimension-dependent coordinate estimate enters the receiver. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem gaussianLinearScore_integrable_abs {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun y=>|gaussianLinearScore x y v| *R245.heatKernel d t x y):=by
  have hI:=gaussianLinearScore_integrable_sq ht x v
  have hK:=R245.heatKernel_integrable t x ht
  have hm:Measurable (fun y=>|gaussianLinearScore x y v| *R245.heatKernel d t x y):=by unfold gaussianLinearScore R245.heatKernel R245.heat1;fun_prop
  apply (hK.add hI).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (R245.heatKernel_nonneg _ _ _))]
    have H:|gaussianLinearScore x y v|≤1+(gaussianLinearScore x y v)^2:=by
      nlinarith [sq_nonneg (|gaussianLinearScore x y v|-1/2),sq_abs (gaussianLinearScore x y v)]
    exact (mul_le_mul_of_nonneg_right H (R245.heatKernel_nonneg _ _ _)).trans_eq (by simp only [Pi.add_apply];ring)

theorem gaussianLinearScore_integrable_mul {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (v:Fin d→ℝ)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤M) (hb:∀ y,|g y|≤M):
    Integrable (fun y=>R245.heatKernel d t x y*g y*gaussianLinearScore x y v):=by
  have hm:Measurable (gaussianLinearScore x · v):=by unfold gaussianLinearScore;fun_prop
  have hk:Measurable (R245.heatKernel d t x):=by unfold R245.heatKernel R245.heat1;fun_prop
  apply ((gaussianLinearScore_integrable_abs ht x v).const_mul M).mono' ((hk.mul hg).mul hm).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
    calc
      _≤(R245.heatKernel d t x y*M)*|gaussianLinearScore x y v|:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb y) (R245.heatKernel_nonneg _ _ _)) (abs_nonneg _)
      _=_:=by ring

theorem heatDK_linear_pair {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d) (v:Fin d→ℝ)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤M) (hb:∀ y,|g y|≤M):
    ∫ y,R245.heatKernel d t x y*g y*gaussianLinearScore x y v=
      2*t*∑ i,v i*R245.heatR_DK t g i x:=by
  have hI (i:Fin d):Integrable (fun y=>R245.heatDK t i x y*g y):=by
    have hm:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht i x).norm.const_mul M).mono' (hm.mul hg).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      rw [norm_mul,Real.norm_eq_abs (g y)]
      exact (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)).trans_eq (by ring)
  have he:∀ y:R245.HeatSpace d,R245.heatKernel d t x y*g y*gaussianLinearScore x y v=
      ∑ i:Fin d,2*t*v i*(R245.heatDK t i x y*g y):=by
    intro y
    unfold gaussianLinearScore
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold R245.heatDK
    field_simp [ht.ne'];ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _=>(hI i).const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  unfold R245.heatR_DK
  ring

theorem actual_heat_score_bessel {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤M) (hb:∀ y,|g y|≤M):
    ∑ i:Fin d,(R245.heatR_DK t g i x)^2≤(∫ y,R245.heatKernel d t x y*g y^2)/(2*t):=by
  let v:=fun i:Fin d=>R245.heatR_DK t g i x
  let K:=R245.heatKernel d t x
  let L:=fun y=>gaussianLinearScore x y v
  have hI:=R245.heatR_bounded_integrable t ht (hg.pow_const (2:ℕ)) (M^2) (sq_nonneg _)
    (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2) x
  have hJ:=gaussianLinearScore_integrable_mul ht x v hg hM hb
  have hS:=gaussianLinearScore_integrable_sq ht x v
  have hE:0≤∫ y,K y*(g y-L y)^2:=integral_nonneg fun y=>mul_nonneg (R245.heatKernel_nonneg _ _ _) (sq_nonneg _)
  have he:(fun y=>K y*(g y-L y)^2)=(fun y=>K y*g y^2-2*(K y*g y*L y)+L y^2*K y):=funext fun y=>by ring
  rw [he] at hE
  have hQ:Integrable (fun y=>K y*g y^2-2*(K y*g y*L y)):=hI.sub (hJ.const_mul 2)
  rw [integral_add hQ hS,integral_sub hI (hJ.const_mul 2),integral_const_mul] at hE
  change 0≤(∫ y,K y*g y^2)-2*(∫ y,K y*g y*gaussianLinearScore x y v)+
    (∫ y,(gaussianLinearScore x y v)^2*K y) at hE
  rw [show K=R245.heatKernel d t x by rfl,heatDK_linear_pair ht x v hg hM hb,gaussianLinearScore_moment ht x v] at hE
  have hv:∑ i:Fin d,v i*R245.heatR_DK t g i x=∑ i,(v i)^2:=by
    apply Finset.sum_congr rfl;intro i _;unfold v;ring
  rw [hv] at hE
  apply (le_div_iff₀ (by positivity : 0<2*t)).mpr
  change (∑ i:Fin d,(v i)^2)*(2*t)≤_
  linarith

theorem actual_heat_score_bessel_bound {d:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d)
    {g:R245.HeatSpace d→ℝ} (hg:Measurable g) {M:ℝ} (hM:0≤M) (hb:∀ y,|g y|≤M):
    ∑ i:Fin d,(R245.heatR_DK t g i x)^2≤M^2/(2*t):=by
  refine (actual_heat_score_bessel ht x hg hM hb).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _≤∫ y:R245.HeatSpace d,R245.heatKernel d t x y*M^2:=by
      apply integral_mono
        (R245.heatR_bounded_integrable t ht (hg.pow_const (2:ℕ)) _ (sq_nonneg _)
          (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2) x)
        ((R245.heatKernel_integrable t x ht).mul_const _)
      intro y
      apply mul_le_mul_of_nonneg_left _ (R245.heatKernel_nonneg _ _ _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
    _=_:=by rw [integral_mul_const,R245.heatKernel_mass t x ht,one_mul]

theorem actual_heat_score_vector_bessel {d k:ℕ} {t:ℝ} (ht:0<t) (x:R245.HeatSpace d)
    (g:Fin k→R245.HeatSpace d→ℝ) (hg:∀ i,Measurable (g i))
    {M:ℝ} (hM:0≤M) (hb:∀ y,∑ i,(g i y)^2≤M^2):
    ∑ i:Fin k,∑ j:Fin d,(R245.heatR_DK t (g i) j x)^2≤M^2/(2*t):=by
  have hbd:∀ i y,|g i y|≤M:=by
    intro i y
    have h:= (Finset.single_le_sum (fun j _=>sq_nonneg (g j y)) (Finset.mem_univ i)).trans (hb y)
    nlinarith [sq_abs (g i y),abs_nonneg (g i y)]
  have hI (i:Fin k):Integrable (fun y=>R245.heatKernel d t x y*(g i y)^2):=
    R245.heatR_bounded_integrable t ht ((hg i).pow_const (2:ℕ)) _ (sq_nonneg _)
      (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hbd i y) 2) x
  calc
    _≤∑ i:Fin k,(∫ y,R245.heatKernel d t x y*(g i y)^2)/(2*t):=
      Finset.sum_le_sum fun i _=>actual_heat_score_bessel ht x (hg i) hM (hbd i)
    _=(∫ y,∑ i:Fin k,R245.heatKernel d t x y*(g i y)^2)/(2*t):=by
      rw [←Finset.sum_div,integral_finset_sum _ (fun i _=>hI i)]
    _≤(∫ y:R245.HeatSpace d,R245.heatKernel d t x y*M^2)/(2*t):=by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply integral_mono (integrable_finset_sum _ (fun i _=>hI i)) ((R245.heatKernel_integrable t x ht).mul_const _)
      intro y
      dsimp only
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb y) (R245.heatKernel_nonneg _ _ _)
    _=_:=by rw [integral_mul_const,R245.heatKernel_mass t x ht,one_mul]

theorem actual_heat_directional_L1 {d:ℕ} {t:ℝ} (ht:0<t) (y:R245.HeatSpace d) (v:Fin d→ℝ):
    (∫ x,|∑ i,R245.heatDK t i x y*v i|)≤ Real.sqrt (∑ i,(v i)^2/(2*t)):=by
  let L:=fun x=>gaussianLinearScore y x v
  let K:=R245.heatKernel d t y
  have hK:=R245.heatKernel_integrable t y ht
  have hA:Integrable (fun x=>K x* (|L x|/(2*t))):=by
    apply ((gaussianLinearScore_integrable_abs ht y v).const_mul ((2*t)⁻¹)).congr
    exact Eventually.of_forall fun x=>by dsimp [L,K];ring
  have hB:Integrable (fun x=>K x*(|L x|/(2*t))^2):=by
    apply ((gaussianLinearScore_integrable_sq ht y v).const_mul ((2*t)^2)⁻¹).congr
    exact Eventually.of_forall fun x=>by dsimp [L,K];rw [div_pow,sq_abs];ring
  have H:=weightedJensen_square (p:=K) (f:=fun x=>|L x|/(2*t))
    (fun x=>R245.heatKernel_nonneg _ _ _) (R245.heatKernel_mass t y ht) hK hA hB
  have hE:∀ x:R245.HeatSpace d,|∑ i,R245.heatDK t i x y*v i|=K x*(|L x|/(2*t)):=by
    intro x
    have he:(∑ i:Fin d,R245.heatDK t i x y*v i)= -(K x/(2*t))*L x:=by
      unfold R245.heatDK L gaussianLinearScore K
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [R245.heatKernel_symm t x y]
      ring
    rw [he,abs_mul,abs_neg,abs_div,abs_of_nonneg (R245.heatKernel_nonneg _ _ _),abs_of_pos (show 0<2*t by positivity)]
    ring
  have hF:∀ x:R245.HeatSpace d,K x*(|L x|/(2*t))^2=((2*t)^2)⁻¹*((gaussianLinearScore y x v)^2*R245.heatKernel d t y x):=by
    intro x;unfold K L;rw [div_pow,sq_abs];ring
  simp_rw [hF,integral_const_mul,gaussianLinearScore_moment ht y v] at H
  have hN:0≤∫ x,K x*(|L x|/(2*t)):=integral_nonneg fun x=>mul_nonneg (R245.heatKernel_nonneg _ _ _) (by positivity)
  simp_rw [hE]
  apply (Real.le_sqrt hN (Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (by positivity))).mpr
  rw [←Finset.sum_div]
  exact H.trans_eq (by field_simp [ht.ne'];ring)

end
end R248.Actual
