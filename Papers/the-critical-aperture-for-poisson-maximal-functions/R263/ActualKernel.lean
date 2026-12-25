import R245.ActualHeatJensen
import R263.UpperBound

namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

abbrev Space (d:ℕ) := R245.HeatSpace d

def radius {d:ℕ} (x:Space d) : ℝ := Real.sqrt (R245.radiusSq x)
lemma radius_nonneg {d:ℕ} (x:Space d) : 0≤radius x := Real.sqrt_nonneg _
lemma radius_sq {d:ℕ} (x:Space d) : radius x ^ 2=R245.radiusSq x :=
  Real.sq_sqrt (R245.radiusSq_nonneg x)
lemma radius_measurable {d:ℕ} : Measurable (radius : Space d→ℝ) := by
  unfold radius R245.radiusSq
  fun_prop
lemma radius_continuous {d:ℕ} : Continuous (radius : Space d→ℝ) := by
  unfold radius R245.radiusSq
  fun_prop

def poissonKernel (d:ℕ) (t:ℝ) (x z:Space d):ℝ :=
  Real.Gamma (((d:ℝ)+1)/2) / Real.pi ^ (((d:ℝ)+1)/2) *
    t / (t^2+R245.radiusSq (x-z))^(((d:ℝ)+1)/2)
def poissonDensity {d:ℕ} (t:ℝ) (x z:Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (poissonKernel d t x z)

lemma poissonKernel_pos {d:ℕ} {t:ℝ} (ht:0<t) (x z:Space d) :
    0<poissonKernel d t x z := by
  unfold poissonKernel
  have hG:=Gamma_pos_of_pos (show 0<((d:ℝ)+1)/2 by positivity)
  have hA:0<t^2+R245.radiusSq (x-z):=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (R245.radiusSq_nonneg _)
  positivity
lemma poissonKernel_measurable {d:ℕ} :
    Measurable (fun z:ℝ×Space d×Space d=>poissonKernel d z.1 z.2.1 z.2.2) := by
  unfold poissonKernel R245.radiusSq
  fun_prop
lemma poissonDensity_measurable {d:ℕ} :
    Measurable (fun z:ℝ×Space d×Space d=>poissonDensity z.1 z.2.1 z.2.2) :=
  poissonKernel_measurable.ennreal_ofReal

lemma integral_inverse_gamma {A m:ℝ} (hA:0 < A) (hm:0 < m) :
    ∫ s in Ioi (0:ℝ), s^(-m-1)*exp (-(A/s)) =
      A^(-m)*Gamma m := by
  let f : ℝ→ℝ := fun s=> A/s
  let f' : ℝ→ℝ := fun s=> -A/s^2
  let g : ℝ→ℝ := fun v=>A^(-m)*(exp (-v)*v^(m-1))
  have hderiv : ∀ s∈Ioi (0:ℝ),HasDerivWithinAt f (f' s) (Ioi 0) s := by
    intro s hs
    have h:0 < s:=hs
    have hd:=((hasDerivAt_inv h.ne').const_mul A).hasDerivWithinAt (s:=Ioi (0:ℝ))
    convert hd using 1
    dsimp [f']; ring
  have hinj:InjOn f (Ioi 0) := by
    intro a ha b hb hab
    dsimp [f] at hab
    have ha0:0 < a:=ha
    have hb0:0 < b:=hb
    have := (div_eq_div_iff ha0.ne' hb0.ne').mp hab
    exact (mul_left_cancel₀ hA.ne' this).symm
  have himage:f '' (Ioi (0:ℝ))=Ioi 0 := by
    ext v; constructor
    · rintro ⟨s,hs,rfl⟩; change 0 < A/s; exact div_pos hA hs
    · intro hv
      have hv0:0 < v:=hv
      refine ⟨A/v,div_pos hA hv0,?_⟩
      dsimp [f]
      field_simp
  have h:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himage] at h
  have hpoint (s:ℝ) (hs:0 < s) : |f' s| • g (f s)=s^(-m-1)*exp (-(A/s)) := by
    dsimp [f,f',g]
    rw [abs_div,abs_neg,abs_of_pos hA,abs_of_nonneg (sq_nonneg s),Real.div_rpow hA.le hs.le]
    rw [show -m-1=-(m+1) by ring,Real.rpow_neg hs.le,Real.rpow_add hs,Real.rpow_one]
    have h1: A^(-m)*A^(m-1)=A^(-1:ℝ) := by rw [← Real.rpow_add hA]; congr 1; ring
    have h2: s^(m-1)=s^m/s := by rw [Real.rpow_sub hs,Real.rpow_one]
    rw [h2,show A / s^2 * (A^(-m)*(exp (-(A/s))*(A^(m-1)/(s^m/s))))=
      (A^(-m)*A^(m-1)) * (A/s^2 * exp (-(A/s))/(s^m/s)) by ring,h1,Real.rpow_neg hA.le,Real.rpow_one]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hs m)]
    <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint] at h
  rw [show (∫ v in Ioi (0:ℝ),g v)=A^(-m)*Gamma m by
    rw [Real.Gamma_eq_integral hm]; exact integral_const_mul _ _] at h
  exact h.symm

lemma kernel_subordination {d:ℕ} {t:ℝ} (ht:0<t) (x z:Space d) :
    ∫ s in Ioi (0:ℝ), k t s * R245.heatKernel d s x z = poissonKernel d t x z := by
  let m:ℝ:=((d:ℝ)+1)/2
  let A:ℝ:=t^2+R245.radiusSq (x-z)
  have hm:0 < m:=by dsimp [m]; positivity
  have hA:0 < A:=add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (R245.radiusSq_nonneg _)
  have hsym:R245.radiusSq (z-x)=R245.radiusSq (x-z):=by
    unfold R245.radiusSq
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]; ring
  let c:ℝ:=t/(2*√Real.pi)*(4*Real.pi)^(-(d:ℝ)/2)
  have hpoint (s:ℝ) (hs:0 < s) :
      k t s * R245.heatKernel d s x z = c*(s^(-m-1)*exp (-(A/4/s))) := by
    rw [R245.heatKernel_exp _ _ _ hs,hsym]
    unfold k
    rw [show 4*Real.pi*s=(4*Real.pi)*s by ring,Real.mul_rpow (by positivity) hs.le]
    dsimp [c,m,A]
    rw [show -(((d:ℝ)+1)/2)-1=-(3/2:ℝ)+(-(d:ℝ)/2) by ring,Real.rpow_add hs,show -((t^2+R245.radiusSq (x-z))/4/s)=-(t^2/(4*s))+(-R245.radiusSq (x-z)/(4*s)) by ring,Real.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,integral_const_mul,integral_inverse_gamma (by positivity : 0 < A/4) hm]
  change c*((A/4)^(-m)*Gamma m)=Gamma m/Real.pi^m*t/A^m
  have hπ:0<Real.pi:=Real.pi_pos
  have hc:c=t / (4:ℝ)^m / Real.pi^m := by
    dsimp [c,m]
    rw [show ((d:ℝ)+1)/2=(d:ℝ)/2+1/2 by ring]
    rw [Real.rpow_add (by norm_num:0<(4:ℝ)),Real.rpow_add hπ,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : (0:ℝ)≤2) |>.mpr (by norm_num : (4:ℝ)=2^2)]
    rw [show 4*Real.pi=(4:ℝ)*Real.pi by ring,Real.mul_rpow (by norm_num) hπ.le,show -(d:ℝ)/2=-((d:ℝ)/2) by ring,Real.rpow_neg (by norm_num:0≤(4:ℝ)) _,Real.rpow_neg hπ.le]
    ring
  rw [hc,Real.div_rpow hA.le (by norm_num),Real.rpow_neg hA.le,Real.rpow_neg (by norm_num:0≤(4:ℝ))]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hA m),ne_of_gt (Real.rpow_pos_of_pos hπ m),ne_of_gt (Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) m)]
  <;> ring

lemma k_measurable (t:ℝ) : Measurable (k t) := by
  have h1:Measurable (fun s:ℝ=>s^(-(3/2:ℝ))) := measurable_id.pow_const _
  have h2:Measurable (fun s:ℝ=>-(t^2/(4*s))) :=
    (measurable_const.div (measurable_const.mul measurable_id)).neg
  exact (measurable_const.mul h1).mul (Real.continuous_exp.measurable.comp h2)

set_option maxHeartbeats 8000000 in
lemma jointDensity_measurable {d:ℕ} (t:ℝ) (x:Space d) :
    Measurable (fun z:ℝ×Space d=>ENNReal.ofReal (k t z.1)*R245.heatDensity z.1 x z.2) := by
  have h1:Measurable (fun z:ℝ×Space d=>ENNReal.ofReal (k t z.1)) :=
    (k_measurable t).ennreal_ofReal.comp measurable_fst
  let F : ℝ×Space d → ℝ×Space d×Space d := fun z=>(z.1,x,z.2)
  have h2 : Measurable F :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h3 : Measurable ((fun w:ℝ×Space d×Space d=>R245.heatDensity w.1 w.2.1 w.2.2) ∘ F) :=
    R245.heatDensity_measurable.comp h2
  have h4 : Measurable (fun z:ℝ×Space d=>R245.heatDensity z.1 x z.2) := h3
  exact Measurable.mul h1 h4

lemma kernel_subordination_density {d:ℕ} {t:ℝ} (ht:0<t) (x z:Space d) :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (k t s)*R245.heatDensity s x z =
      poissonDensity t x z := by
  have hi:IntegrableOn (fun s=>k t s*R245.heatKernel d s x z) (Ioi 0) := by
    by_contra hx
    exact (poissonKernel_pos ht x z).ne' ((kernel_subordination ht x z).symm.trans (integral_undef hx))
  have ha:=ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi
    fun s hs=>mul_nonneg (k_nonneg ht.le hs) (R245.heatKernel_nonneg _ _ _))
  rw [kernel_subordination ht x z] at ha
  rw [poissonDensity,ha]
  apply setLIntegral_congr_fun measurableSet_Ioi
  refine Eventually.of_forall fun s hs => ?_
  exact (ENNReal.ofReal_mul (k_nonneg ht.le hs)).symm

lemma poissonDensity_mass {d:ℕ} {t:ℝ} (ht:0<t) (x:Space d) :
    ∫⁻ z,poissonDensity t x z=1 := by
  simp_rw [← kernel_subordination_density ht x]
  rw [lintegral_lintegral_swap]
  · calc
      _ = ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (k t s) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        refine Eventually.of_forall fun s hs=>?_
        rw [lintegral_const_mul _ (R245.heatDensity_section_measurable _ _),R245.heatDensity_mass _ _ hs,mul_one]
      _=1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_k ht)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs=>k_nonneg ht.le hs),integral_k ht,ENNReal.ofReal_one]
  · exact (jointDensity_measurable t x |>.comp measurable_swap).aemeasurable

def poissonPos {d:ℕ} (t:ℝ) (g:Space d→ℝ≥0∞) (x:Space d):ℝ≥0∞ :=
  ∫⁻ z,poissonDensity t x z * g z

def poissonP {d:ℕ} (t:ℝ) (f:Space d→ℂ) (x:Space d):ℂ :=
  ∫ z,(poissonKernel d t x z:ℂ)*f z

lemma poissonPos_subordination {d:ℕ} {t:ℝ} (ht:0<t) {g:Space d→ℝ≥0∞}
    (hg:Measurable g) (x:Space d) :
    poissonPos t g x = ∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (k t s)*R245.heatPos s g x := by
  unfold poissonPos
  simp_rw [← kernel_subordination_density ht x]
  calc
    _ = ∫⁻ z,∫⁻ s in Ioi (0:ℝ),ENNReal.ofReal (k t s)*R245.heatDensity s x z*g z := by
      apply lintegral_congr
      intro z
      rw [lintegral_mul_const]
      exact ((jointDensity_measurable t x).comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ s in Ioi (0:ℝ),∫⁻ z, ENNReal.ofReal (k t s)*R245.heatDensity s x z*g z := by
      apply lintegral_lintegral_swap
      exact ((jointDensity_measurable t x |>.comp measurable_swap).mul (hg.comp measurable_fst)).aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      refine Eventually.of_forall fun s hs=>?_
      have hs0:0<s:=hs
      simp only [R245.heatPos,if_neg hs0.ne']
      change (∫⁻ z,ENNReal.ofReal (k t s)*R245.heatDensity s x z*g z) = _
      simp_rw [mul_assoc]
      rw [lintegral_const_mul _ ((R245.heatDensity_section_measurable _ _).mul hg)]
      rfl

lemma poissonPos_joint_measurable {d:ℕ} {g:Space d→ℝ≥0∞} (hg:Measurable g):
    Measurable (fun z:ℝ×Space d=>poissonPos z.1 g z.2) := by
  unfold poissonPos
  have h1:Measurable (fun z:(ℝ×Space d)×Space d=>(z.1.1,z.1.2,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h:Measurable (fun z:(ℝ×Space d)×Space d=>poissonDensity z.1.1 z.1.2 z.2*g z.2) :=
    (poissonDensity_measurable.comp h1).mul (hg.comp measurable_snd)
  exact h.lintegral_prod_right'


lemma poissonPos_mono {d:ℕ} (t:ℝ) (x:Space d) {g h:Space d→ℝ≥0∞} (hgh:∀ z,g z≤h z):
    poissonPos t g x≤poissonPos t h x := lintegral_mono (fun z=>mul_le_mul_left' (hgh z) _)

lemma poissonPos_ae_congr {d:ℕ} (t:ℝ) (x:Space d) {g h:Space d→ℝ≥0∞} (hgh:g=ᵐ[volume]h):
    poissonPos t g x=poissonPos t h x := by
  apply lintegral_congr_ae
  filter_upwards [hgh] with z hz using by rw [hz]

lemma poissonP_norm_le {d:ℕ} {t:ℝ} (ht:0<t) (f:Space d→ℂ) (x:Space d) :
    ‖poissonP t f x‖ₑ≤poissonPos t (fun z=>‖f z‖ₑ) x := by
  unfold poissonP poissonPos
  apply (enorm_integral_le_lintegral_enorm _).trans_eq
  congr 1
  funext z
  rw [enorm_mul,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (poissonKernel_pos ht x z).le]
  rfl

end
end R263
