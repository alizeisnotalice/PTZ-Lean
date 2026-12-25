import R245.ActualHeatGaussian
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heat1_symm (t x y:ℝ) : heat1 t x y=heat1 t y x := by
  unfold heat1
  rw [show (y-x)^2=(x-y)^2 by ring]

lemma heatKernel_symm {d:ℕ} (t:ℝ) (x y:HeatSpace d) : heatKernel d t x y=heatKernel d t y x := by
  unfold heatKernel
  apply Finset.prod_congr rfl
  intro i _
  exact heat1_symm _ _ _

lemma heat1_bridge (s t x y z:ℝ) (hs:0<s) (ht:0<t) :
    heat1 s x z*heat1 t z y=
      heat1 (s+t) x y*heat1 (s*t/(s+t)) ((t*x+s*y)/(s+t)) z := by
  have hst:0<s+t:=by positivity
  have hq:0<s*t/(s+t):=by positivity
  unfold heat1
  have he : -(z-x)^2/(4*s)+(-(y-z)^2/(4*t))=
      -(y-x)^2/(4*(s+t))+ (-(z-(t*x+s*y)/(s+t))^2/(4*(s*t/(s+t)))) := by
    field_simp [ne_of_gt hs,ne_of_gt ht,ne_of_gt hst]
    ring
  have hn : Real.sqrt (4*Real.pi*s)*Real.sqrt (4*Real.pi*t)=
      Real.sqrt (4*Real.pi*(s+t))*Real.sqrt (4*Real.pi*(s*t/(s+t))) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hst]
    ring
  calc
    _ = (Real.sqrt (4*Real.pi*s)*Real.sqrt (4*Real.pi*t))⁻¹ *
        Real.exp (-(z-x)^2/(4*s)+(-(y-z)^2/(4*t))) := by rw [mul_inv,Real.exp_add]; ring
    _ = _ := by rw [hn,he,mul_inv,Real.exp_add]; ring

lemma heatKernel_bridge {d:ℕ} (s t:ℝ) (x y z:HeatSpace d) (hs:0<s) (ht:0<t) :
    heatKernel d s x z*heatKernel d t z y=
      heatKernel d (s+t) x y*heatKernel d (s*t/(s+t)) (fun i=>(t*x i+s*y i)/(s+t)) z := by
  unfold heatKernel
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact heat1_bridge _ _ _ _ _ hs ht

def heatDensity {d:ℕ} (t:ℝ) (x y:HeatSpace d) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel d t x y)

lemma heatDensity_measurable {d:ℕ} :
    Measurable (fun z:ℝ×HeatSpace d×HeatSpace d=>heatDensity z.1 z.2.1 z.2.2) :=
  heatKernel_measurable.ennreal_ofReal

lemma heatDensity_fixed_measurable {d:ℕ} (t:ℝ) :
    Measurable (fun z:HeatSpace d×HeatSpace d=>heatDensity t z.1 z.2) := by
  unfold heatDensity heatKernel heat1
  fun_prop

lemma heatDensity_section_measurable {d:ℕ} (t:ℝ) (x:HeatSpace d) :
    Measurable (heatDensity t x) := by
  unfold heatDensity heatKernel heat1
  fun_prop

lemma heatDensity_mass {d:ℕ} (t:ℝ) (x:HeatSpace d) (ht:0<t) :
    ∫⁻ y,heatDensity t x y=1 := by
  unfold heatDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (heatKernel_integrable t x ht)
    (Eventually.of_forall fun y=>heatKernel_nonneg t x y),heatKernel_mass t x ht,ENNReal.ofReal_one]

lemma heatDensity_symm {d:ℕ} (t:ℝ) (x y:HeatSpace d) :
    heatDensity t x y=heatDensity t y x := congrArg ENNReal.ofReal (heatKernel_symm t x y)

lemma heatDensity_comp {d:ℕ} (s t:ℝ) (x y:HeatSpace d) (hs:0<s) (ht:0<t) :
    ∫⁻ z,heatDensity s x z*heatDensity t z y=heatDensity (s+t) x y := by
  have he (z:HeatSpace d) : heatDensity s x z*heatDensity t z y=
      heatDensity (s+t) x y*heatDensity (s*t/(s+t)) (fun i=>(t*x i+s*y i)/(s+t)) z := by
    unfold heatDensity
    rw [← ENNReal.ofReal_mul (heatKernel_nonneg _ _ _),heatKernel_bridge _ _ _ _ _ hs ht,
      ENNReal.ofReal_mul (heatKernel_nonneg _ _ _)]
  simp_rw [he]
  rw [lintegral_const_mul _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ (by positivity),mul_one]

lemma heatPos_zero {d:ℕ} (g:HeatSpace d→ℝ≥0∞) : heatPos 0 g=g := by
  funext x
  rw [heatPos,if_pos rfl]

lemma heatPos_measurable {d:ℕ} (t:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    Measurable (heatPos t g) := by
  by_cases ht:t=0
  · subst t
    rw [heatPos_zero]; exact hg
  · unfold heatPos
    simp only [if_neg ht]
    exact ((heatDensity_fixed_measurable t).mul (hg.comp measurable_snd)).lintegral_prod_right'

lemma heatPos_joint_measurable {d:ℕ} {g:ℝ×HeatSpace d→ℝ≥0∞} (hg:Measurable g) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatPos tx.1 (fun y=>g (tx.1,y)) tx.2) := by
  unfold heatPos
  apply Measurable.ite
  · exact measurableSet_eq_fun measurable_fst measurable_const
  · exact hg
  · have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.1.2,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>heatDensity z.1.1 z.1.2 z.2*g (z.1.1,z.2)) :=
      ((heatDensity_measurable (d:=d)).comp h1).mul (hg.comp h2)
    exact h.lintegral_prod_right'

lemma heatPos_preserves_mass {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) : ∫⁻ x,heatPos t g x=∫⁻ x,g x := by
  by_cases h:t=0
  · subst t; rw [heatPos_zero]
  have hs:0<t:=lt_of_le_of_ne ht (Ne.symm h)
  unfold heatPos
  simp only [if_neg h]
  change (∫⁻ x,∫⁻ y,heatDensity t x y*g y)=_
  rw [lintegral_lintegral_swap ((heatDensity_fixed_measurable t).mul (hg.comp measurable_snd)).aemeasurable]
  apply lintegral_congr
  intro y
  simp_rw [heatDensity_symm t _ y]
  rw [lintegral_mul_const _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ hs,one_mul]

/-- Tonelli + exact Gaussian transition bridge prove the actual heat
semigroup identity for all nonnegative measurable data, even infinite. -/
theorem heatPos_semigroup {d:ℕ} (s t:ℝ) (hs:0≤s) (ht:0≤t)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d) :
    heatPos s (heatPos t g) x=heatPos (s+t) g x := by
  by_cases h0:s=0
  · subst s; rw [heatPos_zero,zero_add]
  by_cases h1:t=0
  · subst t; rw [heatPos_zero,add_zero]
  have hsp:0<s:=lt_of_le_of_ne hs (Ne.symm h0)
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm h1)
  have hst:s+t≠0:=ne_of_gt (by positivity)
  unfold heatPos
  simp only [if_neg h0,if_neg h1,if_neg hst]
  change (∫⁻ z,heatDensity s x z*(∫⁻ y,heatDensity t z y*g y))=_
  have he (z:HeatSpace d) : heatDensity s x z*(∫⁻ y,heatDensity t z y*g y)=
      ∫⁻ y,(heatDensity s x z*heatDensity t z y)*g y := by
    calc
      _ = ∫⁻ y,heatDensity s x z*(heatDensity t z y*g y) := (lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hg)).symm
      _ = _ := by simp_rw [mul_assoc]
  simp_rw [he]
  have hh : Measurable (fun z:HeatSpace d×HeatSpace d=>(heatDensity s x z.1*heatDensity t z.1 z.2)*g z.2) :=
    (((heatDensity_section_measurable _ _).comp measurable_fst).mul (heatDensity_fixed_measurable _)).mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hh.aemeasurable]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun z:HeatSpace d=>heatDensity t z y) := by
    simp_rw [heatDensity_symm t _ y]
    exact heatDensity_section_measurable t y
  calc
    _ = (∫⁻ z,heatDensity s x z*heatDensity t z y)*g y := lintegral_mul_const _ ((heatDensity_section_measurable s x).mul hm)
    _ = _ := by rw [heatDensity_comp _ _ _ _ hsp htp]; rfl

/-- Actual reversible heat identity on nonnegative functions, integrated
against Lebesgue measure; this is the exact finite Rota law ingredient. -/
theorem heatPos_reversible {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (hh:Measurable h) :
    ∫⁻ x,g x*heatPos t h x=∫⁻ x,h x*heatPos t g x := by
  by_cases ht:t=0
  · subst t; rw [heatPos_zero,heatPos_zero]; simp_rw [mul_comm]
  unfold heatPos
  simp only [if_neg ht]
  change (∫⁻ x,g x*(∫⁻ y,heatDensity t x y*h y))=_
  have he (x:HeatSpace d) : g x*(∫⁻ y,heatDensity t x y*h y)=
      ∫⁻ y,g x*(heatDensity t x y*h y) := by
    exact (lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hh)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap ((hg.comp measurable_fst).mul
    ((heatDensity_fixed_measurable _).mul (hh.comp measurable_snd))).aemeasurable]
  apply lintegral_congr
  intro y
  have he' (x:HeatSpace d) : g x*(heatDensity t x y*h y)=h y*(heatDensity t y x*g x) := by
    rw [heatDensity_symm t x y]; ring
  simp_rw [he']
  exact lintegral_const_mul _ ((heatDensity_section_measurable _ _).mul hg)

end
end R245
