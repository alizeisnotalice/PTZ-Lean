import R17.KernelTranslation
import Mathlib.MeasureTheory.Integral.Prod

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- Total-mass size bound, using actual Bochner integral and no regularity
of the averaging kernel except measurable boundedness. -/
theorem centerKernel_abs_le {f κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hκ:Measurable κ) (hB:0≤B) (hKb:∀ y,‖κ y‖≤B)
    (u:ℝ) (y:X d) :
    |centerKernel f κ u y|≤B*(∫ z,‖f z‖ ∂volume) := by
  rw [←Real.norm_eq_abs,centerKernel]
  have hI:=centerKernel_integrable hB hκ hKb hf u y
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := integral_mono hI.norm (hf.norm.mul_const B) (fun z=>by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _))
  rw [integral_mul_const,mul_comm] at hm
  exact hm

lemma centerKernel_measurable_param {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ):
    Measurable (fun p:ℝ×X d=>centerKernel f κ p.1 p.2) := by
  have h : Measurable (fun q:(ℝ×X d)×X d=> f q.2*κ (q.1.2+q.1.1 • q.2)) := by
    exact (hf.comp measurable_snd).mul (hκ.comp (by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The literal kernel integrated along admissible trajectories, with
signed centre velocity already absorbed in v. -/
def sweptKernel (f κ:X d→ℝ) (ε:ℝ) (v y:X d) (t:ℝ):ℝ :=
  ∫ l in Ioc 0 t,centerKernel f κ (ε*l) (y+l • v) ∂volume

lemma sweptKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hf:Integrable f volume)
    (hfm:Measurable f) (hκ:Measurable κ) (hB:0≤B) (hKb:∀y,‖κ y‖≤B)
    (ε:ℝ) (v y:X d) (t:ℝ):
    IntegrableOn (fun l:ℝ=>centerKernel f κ (ε*l) (y+l • v)) (Ioc 0 t) volume := by
  apply (integrableOn_const (C:=B*(∫z,‖f z‖ ∂volume)) measure_Ioc_lt_top.ne).mono'
  · exact ((centerKernel_measurable_param hfm hκ).comp
      (show Measurable (fun l:ℝ=>(ε*l,y+l • v)) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun l=>by
      rw [Real.norm_eq_abs];exact centerKernel_abs_le hf hκ hB hKb (ε*l) _

/-- Uniform one-half-Hölder modulus of the actual time-integrated
centre-smoothed kernel. The proof splits at λ=√‖h‖ (equivalent to the
source's min(1,‖h‖/λ) integral), and uses no fictitious derivative of κ. -/
theorem sweptKernel_half_holder {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀y,‖κ y‖≤B) (he:0<ε):
    ∃ C:ℝ,0≤C ∧ ∀ v y h:X d,∀{t:ℝ},0≤t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*C*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  obtain ⟨C,hC,hmod⟩:=centerKernel_modulus hf hS hκ hB hKb
  refine ⟨C,hC,?_⟩
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤F l := by
    intro l hl
    have hlp:0<l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17
