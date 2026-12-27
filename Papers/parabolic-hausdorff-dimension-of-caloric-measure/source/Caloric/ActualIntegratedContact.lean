import Caloric.ActualOpeningFubini
import Caloric.ActualLiteralRateLemma

/-! Literal Proposition 1 for the true graph contact construction:
I/2≤Y≤H+O(log(2+ell)). Uniform across positive smoothing scales;
the logarithmic correction follows from the actually integrated
source-subtracted opening inequality, not a comparison assumption.
Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

def physicalContactEnergy {n : ℕ} (ψ v : OrdinaryST n→ℝ) :=
  ∫ z,ψ z*physGradientSq v z/v z

def physicalContactMass {n : ℕ} (ψ v : OrdinaryST n→ℝ) :=
  ∫ z,ψ z*physDefect v z

def physicalContactEntropy {n : ℕ} (ψ v : OrdinaryST n→ℝ) :=
  ∫ z,ψ z*physDefect v z*log (physDefect v z)

def physicalContactOpeningIntegral {n : ℕ} (ψ v : OrdinaryST n→ℝ) (a0 : ℝ) :=
  ∫ z,ψ z*contactOpening v a0 z

/-- The true integrated contact bound uniformly over all graphs with
the original fixed-cutoff analytic conditions (these conditions
are individually proved for the actual regularized Green graph). -/
theorem actual_integrated_contact_uniform {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφN : (tsupport φ).Nonempty) {B t0 m A : ℝ}
    (hB : 0<B) (hm : 0<m) (hA : 0≤A)
    (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ C : ℝ,0≤C ∧
      ∀ v : OrdinaryST n→ℝ,ContDiff ℝ 2 v → (∀ z,0<v z) →
      (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
      (∀ z,t0<z.2→0≤physDefect v z) →
      ∀ ℓ≥(0:ℝ),
      let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
      m≤physicalContactMass ψ v → physicalContactMass ψ v≤1 →
      physicalContactEntropy ψ v≤A*(1+ℓ) →
      physicalContactEnergy ψ v/2≤physicalContactOpeningIntegral ψ v a0 ∧
        physicalContactOpeningIntegral ψ v a0≤physicalContactEntropy ψ v+C*log (2+ℓ) := by
  let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
  have hψ : ContDiff ℝ 2 ψ := hφ.pow 2
  have hψ0 (z) : 0≤ψ z := sq_nonneg _
  have hψc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro z hz
    exact subset_tsupport _ (fun h=>hz (by simp [ψ,h]))
  have hψS : tsupport ψ⊆tsupport φ := by
    apply closure_mono
    intro z hz;exact fun h=>hz (by simp [ψ,h])
  obtain ⟨a0,ha0,D,C0,hD,hK,hDtime,hTD,hC0,hLoss⟩ :=
    actual_contact_loss_uniform hφ hφc hφN hB hTime
  let K := a0*(∫ z,ψ z)+((n+1:ℕ):ℝ)/2+2*C0
  have hP0 : 0≤∫ z,ψ z := integral_nonneg hψ0
  have hK0 : 0≤K := by unfold K;positivity
  obtain ⟨C,hC,hLog⟩ := opening_entropy_log_budget hm hK0 hA
  refine ⟨a0,ha0,C,hC,?_⟩
  intro v hv hV hBound hF ℓ hℓ
  dsimp only
  intro hM hM1 hH
  let ν : Measure (OrdinaryST n) := volume.restrict D
  let L := contactOpening v a0
  let f := physDefect v
  let M := physicalContactMass ψ v
  let Y := physicalContactOpeningIntegral ψ v a0
  let H := physicalContactEntropy ψ v
  have hMpos : 0<M := hm.trans_le hM
  have hFD (z) (hz:z∈D) : 0≤f z := hF z (hDtime (subset_closure hz))
  have hS (z) (hz:z∉D) : ψ z=0 :=
    image_eq_zero_of_notMem_tsupport (fun h=>hz (hTD (hψS h)))
  have hPM : (∫ z,ψ z*f z ∂ν)=M :=
    integral_restrict_of_point_support hD.measurableSet (fun z hz=>by simp [hS z hz])
  have hPY : (∫ z,ψ z*L z ∂ν)=Y :=
    integral_restrict_of_point_support hD.measurableSet (fun z hz=>by simp [hS z hz])
  have hPH : (∫ z,ψ z*f z*log (f z) ∂ν)=H :=
    integral_restrict_of_point_support hD.measurableSet (fun z hz=>by simp [hS z hz])
  have hPψ : (∫ z,ψ z ∂ν)=∫ z,ψ z :=
    integral_restrict_of_point_support hD.measurableSet hS
  have hLc : Continuous L := contactOpening_continuous hv hV a0
  have hL0 (z) : 0<L z := zero_lt_one.trans_le (ha0.trans (contactOpening_ge v a0 z))
  have hfc : Continuous f := physDefect_continuous hv
  have hIM : Integrable (fun z=>ψ z*f z) ν :=
    ((hψ.continuous.mul hfc).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIY : Integrable (fun z=>ψ z*L z) ν :=
    ((hψ.continuous.mul hLc).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIH : Integrable (fun z=>ψ z*f z*log (f z)) ν := by
    have hc : Continuous (fun z=>ψ z*(f z*log (f z))) :=
      hψ.continuous.mul (Real.continuous_mul_log.comp hfc)
    change IntegrableOn (fun z=>ψ z*f z*log (f z)) D
    simpa only [←mul_assoc] using (hc.continuousOn.integrableOn_compact hK).mono_set (show D⊆closure D from subset_closure)
  have hIJ : Integrable (fun z=>ψ z*f z*log (L z)) ν :=
    (((hψ.continuous.mul hfc).mul (hLc.log (fun z=>(hL0 z).ne'))).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hMY : M≤((n+1:ℕ):ℝ)*Y := by
    rw [←hPM,←hPY,←integral_const_mul]
    apply integral_mono_ae hIM (hIY.const_mul _)
    filter_upwards with z
    have h := mul_le_mul_of_nonneg_left (contactOpening_defect_cap hv hV ha0 z) (hψ0 z)
    nlinarith
  have hYpos : 0<Y := by
    by_contra! h
    have hx := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (n+1):0≤((n+1:ℕ):ℝ)) h
    linarith
  have hLoss' : ∀ a≥a0,contactLossIntegral ψ v D a0 a≤M/a+C0/(a*√a) :=
    fun a ha=>(hLoss v hv hBound hF hM1 a ha).2
  have hR := actual_opening_integrated_receiver hv hV hψ.continuous hψ0 hD hK hFD ha0 hC0
    (fun a ha=>by rw [hPM];exact hLoss' a ha)
  rw [hPY,hPM] at hR
  change Y≤(∫ z,ψ z*f z*log (L z) ∂ν)+a0*(∫ z,ψ z ∂ν)+
      ((n+1:ℕ):ℝ)*M/2+2*C0 at hR
  have hj := weighted_opening_entropy ν (ae_of_all _ hψ0)
    ((ae_restrict_mem hD.measurableSet).mono hFD) (ae_of_all _ hL0)
    hIM hIY hIH hIJ (by rwa [hPM]) (by rwa [hPY])
  rw [hPH,hPM,hPY] at hj
  have hY0 : Y≤H+M*log (Y/M)+K := by
    rw [hPψ] at hR
    have hh := mul_le_mul_of_nonneg_left (show M≤1 from hM1) (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ)/2)
    unfold K
    linarith
  have hLog' := hLog hM hM1 hYpos hℓ hH hY0
  refine ⟨?_,hLog'⟩
  unfold physicalContactEnergy physicalContactOpeningIntegral
  rw [←integral_div]
  have hiE : Integrable (fun z=>ψ z*physGradientSq v z/v z/2) := by
    have hc : Continuous (fun z=>ψ z*physGradientSq v z/v z/2) :=
      ((hψ.continuous.mul (actual_physGradientSq_continuous hv)).div hv.continuous
        (fun z=>(hV z).ne')).div_const _
    exact hc.integrable_of_hasCompactSupport (by
      apply HasCompactSupport.of_support_subset_isCompact hψc
      intro z hz
      exact subset_tsupport _ (fun h=>hz (by simp [h])))
  have hiYL : Integrable (fun z=>ψ z*L z) :=
    (hψ.continuous.mul hLc).integrable_of_hasCompactSupport hψc.mul_right
  apply integral_mono hiE hiYL
  intro z
  change ψ z*physGradientSq v z/v z/2≤ψ z*L z
  rw [←(contact_ordinary_jets hv z).2]
  have hh := mul_le_mul_of_nonneg_left (contactOpening_slope v a0 z) (hψ0 z)
  change ψ z*(‖spatialGradient v z‖^2/(2*v z))≤ψ z*L z at hh
  convert hh using 1 <;> ring

end Caloric.Actual
