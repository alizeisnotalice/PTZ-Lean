import Caloric.ActualRenewalFluxEnvelope
import Caloric.ActualEntropyCertificateConst

/-! Exact total older-window envelope η from the published two
infinite series. Combined with the actual jointly measurable physical
return kernels, this is the steady density bound 1≤a≤(1−η)⁻¹. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory Function

def olderWindowDistance (n:ℕ) : ℝ := ((n+1:ℕ):ℝ)*pairSpacing-1

lemma olderWindowDistance_pos (n:ℕ) : 0<olderWindowDistance n := by
  unfold olderWindowDistance pairSpacing
  push_cast
  have hn : (0:ℝ)≤n := by positivity
  linarith

def olderWindowFluxIntegral (n:ℕ) : ℝ :=
  2/(3*π*(olderWindowDistance n)^(3/2:ℝ))+
    16*pairWidth^2/(π^3*(olderWindowDistance n)^2)

lemma olderWindowFluxIntegral_nonneg (n:ℕ) : 0≤olderWindowFluxIntegral n := by
  unfold olderWindowFluxIntegral
  have hp := olderWindowDistance_pos n
  positivity

lemma olderWindowDistance_affine (n:ℕ) : olderWindowDistance n=pairSpacing-1+pairSpacing*n := by
  unfold olderWindowDistance
  push_cast;ring

lemma olderWindowRpow_eq (n:ℕ) (a:ℝ) :
    (olderWindowDistance n)^(-a)=affineDecay (pairSpacing-1) pairSpacing a n := by
  unfold affineDecay
  rw [olderWindowDistance_affine]

lemma olderWindow_summable (a:ℝ) (ha:1<a) :
    Summable (fun n:ℕ=>(olderWindowDistance n)^(-a)) := by
  simp_rw [olderWindowRpow_eq]
  exact affineDecay_summable (by norm_num [pairSpacing]) (by norm_num [pairSpacing]) ha

lemma olderWindow_power32_bound :
    (∑' n:ℕ,(olderWindowDistance n)^(-(3/2):ℝ))≤pairS 12 (-1) := by
  have h := (literal_renewal_tail_bounds (r:=-1) (by norm_num)).2
  have he (n:ℕ) : (olderWindowDistance n)^(-(3/2):ℝ)=
      pairPower (-1+(n+1:ℕ)*pairSpacing) := by
    have hEq : olderWindowDistance n= -1+(n+1:ℕ)*pairSpacing := by unfold olderWindowDistance;ring
    rw [←hEq,pairPower_rpow (olderWindowDistance_pos n)]
    congr 1 <;> ring
  simpa only [he] using h

lemma olderWindow_power2_bound :
    (∑' n:ℕ,(olderWindowDistance n)^(-2:ℝ))≤1/25^2+1/(26*25) := by
  rw [show (fun n:ℕ=>(olderWindowDistance n)^(-2:ℝ))=(fun n:ℕ=>affineDecay (pairSpacing-1) pairSpacing 2 n) from funext (fun n=>olderWindowRpow_eq n 2)]
  have hA := affineDecay_antitone (c:=pairSpacing-1) (P:=pairSpacing) (a:=2)
    (by norm_num [pairSpacing]) (by norm_num [pairSpacing]) (by norm_num)
  have hi := affineDecay_integrable (c:=pairSpacing-1) (P:=pairSpacing) (a:=2)
    (by norm_num [pairSpacing]) (by norm_num [pairSpacing]) (by norm_num)
  have h := hA.tsum_le_integral hi
    (fun t ht=>affineDecay_nonneg (by norm_num [pairSpacing]) (by norm_num [pairSpacing]) ht.le)
  rw [affineDecay_integral (c:=pairSpacing-1) (P:=pairSpacing) (a:=2)
    (by norm_num [pairSpacing]) (by norm_num [pairSpacing]) (by norm_num)] at h
  have h0 : affineDecay (pairSpacing-1) pairSpacing 2 0=(1/25^2:ℝ) := by
    unfold affineDecay pairSpacing
    rw [show ((26:ℝ)-1+26*0)=25 by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤25)]
    norm_num
  rw [h0] at h
  have hI : (pairSpacing-1)^(1-(2:ℝ))/(pairSpacing*(2-1))=1/(26*25) := by
    unfold pairSpacing
    rw [show (26:ℝ)-1=25 by norm_num,show (1-(2:ℝ)) = -1 by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤25)]
    norm_num
  rw [hI] at h
  exact h

lemma olderWindowFluxIntegral_rewrite (n:ℕ) :
    olderWindowFluxIntegral n=(2/(3*π))*(olderWindowDistance n)^(-(3/2):ℝ)+
      (16*pairWidth^2/π^3)*(olderWindowDistance n)^(-2:ℝ) := by
  unfold olderWindowFluxIntegral
  have h := olderWindowDistance_pos n
  rw [Real.rpow_neg h.le,show (-2:ℝ)= -(2:ℝ) by ring,Real.rpow_neg h.le]
  rw [Real.rpow_two,←inv_pow]
  ring

theorem olderWindowFluxIntegral_summable : Summable olderWindowFluxIntegral := by
  rw [funext olderWindowFluxIntegral_rewrite]
  exact ((olderWindow_summable (3/2) (by norm_num)).mul_left _).add
    ((olderWindow_summable 2 (by norm_num)).mul_left _)

theorem actual_renewal_eta_sum_bound :
    (∑' n:ℕ,ENNReal.ofReal (olderWindowFluxIntegral n))≤ENNReal.ofReal pairEta := by
  rw [←ENNReal.ofReal_tsum_of_nonneg olderWindowFluxIntegral_nonneg olderWindowFluxIntegral_summable]
  apply ENNReal.ofReal_le_ofReal
  rw [show (∑' n:ℕ,olderWindowFluxIntegral n)=_ from tsum_congr olderWindowFluxIntegral_rewrite]
  rw [Summable.tsum_add ((olderWindow_summable (3/2) (by norm_num)).mul_left _)
    ((olderWindow_summable 2 (by norm_num)).mul_left _),tsum_mul_left,tsum_mul_left]
  unfold pairEta
  exact add_le_add (by
    convert mul_le_mul_of_nonneg_left olderWindow_power32_bound (by positivity : 0≤2/(3*π)) using 1
    ring) (mul_le_mul_of_nonneg_left olderWindow_power2_bound (by positivity))

/-- This exact finite rational upper cap is computable independently
of the long appendix panel sum. Kernel checking the elementary
certificate is required; it is not inferred from the Python replay. -/
theorem actual_pairEta_cap_scalar :
    pairEta<1 ∧ pairCap<101/100 := by
  have hOK : certSHiOK 12 (-1) := entropy_full_const_OK.1
  have hE : certEtaHi<1 := entropy_full_const_OK.2
  have hCH : certCapHi<101/100 := by decide +kernel
  obtain ⟨he,hC⟩ := certCapHi_ge hOK hE
  have hCH' : (certCapHi:ℝ)<((101/100:ℚ):ℝ) := by exact_mod_cast hCH
  exact ⟨he,hC.trans_lt (by simpa using hCH')⟩

lemma actual_pairCap_ENNReal_budget :
    1+ENNReal.ofReal pairEta*ENNReal.ofReal pairCap≤ENNReal.ofReal pairCap := by
  have he := actual_pairEta_cap_scalar.1
  have hp : 0≤pairCap := zero_le_one.trans (pairCap_ge_one he)
  have hE := pairEta_nonneg
  rw [←ENNReal.ofReal_mul hE,←ENNReal.ofReal_one,←ENNReal.ofReal_add (by norm_num) (mul_nonneg hE hp)]
  apply ENNReal.ofReal_le_ofReal
  unfold pairCap
  have hD : 0<1-pairEta := by linarith
  field_simp [hD.ne']
  linarith

theorem actual_steadyRelease_cap_from_rows (μ:Measure (ℤ×ℝ)) [SFinite μ]
    {K:(ℤ×ℝ)→(ℤ×ℝ)→ℝ≥0∞} (hK:Measurable (uncurry K))
    {B:ℤ×ℝ→ℝ≥0∞}
    (hRow:∀ t,kernelRow μ K t≤ENNReal.ofReal pairEta)
    (hB:∀ t,B t≤1) :
    ∀ t,positiveRenewalSteady μ K B t≤ENNReal.ofReal pairCap :=
  positiveRenewalSteady_cap μ hK hRow hB actual_pairCap_ENNReal_budget

end Caloric.Actual
