import Caloric.ActualOpeningPointwise
import Caloric.ActualOpeningEntropy
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual integrated opening receiver. The signed density f/a is
subtracted before Fubini; no infinite cancellation or unproved
multiplicity integral. The upper endpoint is chosen by compactness
for each fixed physical graph. Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function Matrix intervalIntegral

theorem actual_opening_product_integrable {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) (hψ : Continuous ψ)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hF : ∀ z∈D,0≤physDefect v z)
    {a0 b : ℝ} (ha0 : 1≤a0) (hb : a0≤b) :
    Integrable (fun w : OrdinaryST n×ℝ=>
      ψ w.1*(contactOpeningLoss v a0 w.1 w.2-physDefect v w.1/w.2))
      ((volume.restrict D).prod (volume.restrict (Ioc a0 b))) := by
  let ν : Measure (OrdinaryST n) := volume.restrict D
  let η : Measure ℝ := volume.restrict (Ioc a0 b)
  have hDfin : volume D≠⊤ := ne_top_of_le_ne_top hK.measure_ne_top (measure_mono subset_closure)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hDfin
  letI : IsFiniteMeasure η := Real.isFiniteMeasure_restrict_Ioc _ _
  have hEm := contactOpeningLoss_measurable hv hV a0
  have hf := physDefect_continuous hv
  have hM : Measurable (fun w : OrdinaryST n×ℝ=>
      ψ w.1*(contactOpeningLoss v a0 w.1 w.2-physDefect v w.1/w.2)) :=
    (hψ.measurable.comp measurable_fst).mul
      (hEm.sub ((hf.measurable.comp measurable_fst).div measurable_snd))
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let F (w : OrdinaryST n×ℝ) := ψ w.1*(contactOpeningLoss v a0 w.1 w.2-physDefect v w.1/w.2)
  have hAE : ∀ᵐ w ∂ν.prod η,w∈D×ˢ Ioc a0 b := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hD.measurableSet.prod measurableSet_Ioc)).mpr
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact ⟨hz,ha⟩
  apply Integrable.mono' (integrable_const (max 0 A*(1+max 0 B))) hM.aestronglyMeasurable
  filter_upwards [hAE] with w hw
  obtain ⟨hz,ha⟩ := hw
  have ha1 : 1≤w.2 := ha0.trans ha.1.le
  have hE := (contactOpeningLoss_bounds hv hV ha0 ha.1.le w.1 (hF _ hz)).1
  have hf' : ‖physDefect v w.1/w.2‖≤max 0 B := by
    rw [norm_div,Real.norm_of_nonneg (zero_le_one.trans ha1)]
    exact (div_le_self (norm_nonneg _) ha1).trans ((hB w.1 (subset_closure hz)).trans (le_max_right _ _))
  change ‖F w‖≤_
  unfold F
  rw [norm_mul]
  apply mul_le_mul ((hA w.1 (subset_closure hz)).trans (le_max_right _ _)) _ (norm_nonneg _) (le_max_left _ _)
  calc
    _≤‖contactOpeningLoss v a0 w.1 w.2‖+‖physDefect v w.1/w.2‖ := norm_sub_le _ _
    _≤1+max 0 B := add_le_add (by rw [Real.norm_of_nonneg hE.1];exact hE.2) hf'

theorem actual_opening_inside_integral {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) (hψ : Continuous ψ)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hF : ∀ z∈D,0≤physDefect v z)
    {a0 a : ℝ} (ha0 : 1≤a0) (ha : a0≤a) :
    (∫ z in D,ψ z*(contactOpeningLoss v a0 z a-physDefect v z/a))=
      contactLossIntegral ψ v D a0 a-(∫ z in D,ψ z*physDefect v z)/a := by
  let E := contactLoss v a0 a
  have hE := contactLoss_bounds_on (a0:=a0) hv (zero_lt_one.trans_le (ha0.trans ha)) hF
  have hEm : Measurable E := contactLoss_measurable hv a0 a
  have hEb (z) (hz:z∈D) : ‖E z‖≤1 := by rw [Real.norm_of_nonneg (hE z hz).1];exact (hE z hz).2
  have hIE : IntegrableOn (fun z=>ψ z*E z) D := by
    simpa only [mul_comm] using compact_restrict_bounded_mul hD hK hEm zero_le_one hEb hψ
  have hIF : IntegrableOn (fun z=>ψ z*physDefect v z) D :=
    ((hψ.mul (physDefect_continuous hv)).continuousOn.integrableOn_compact hK).mono_set subset_closure
  simp_rw [contactOpeningLoss_eq hv hV ha0 ha,mul_sub,←mul_div_assoc]
  rw [integral_sub hIE (hIF.div_const a),MeasureTheory.integral_div]
  rfl

/-- Genuine integrated opening inequality before applying entropy
Jensen. The cutoff mass and first-order loss constant are fixed;
only a finite upper endpoint is chosen from the given graph. -/
theorem actual_opening_integrated_receiver {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hV : ∀ z,0<v z) (hψ : Continuous ψ)
    (hψ0 : ∀ z,0≤ψ z)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hF : ∀ z∈D,0≤physDefect v z)
    {a0 C : ℝ} (ha0 : 1≤a0) (hC : 0≤C)
    (hLoss : ∀ a≥a0,contactLossIntegral ψ v D a0 a≤
      (∫ z in D,ψ z*physDefect v z)/a+C/(a*√a)) :
    (∫ z in D,ψ z*contactOpening v a0 z)≤
      (∫ z in D,ψ z*physDefect v z*log (contactOpening v a0 z))+
      a0*(∫ z in D,ψ z)+((n+1:ℕ):ℝ)*(∫ z in D,ψ z*physDefect v z)/2+2*C := by
  let f := physDefect v
  let L := contactOpening v a0
  let ν : Measure (OrdinaryST n) := volume.restrict D
  let X := contactLossIntegral ψ v D a0
  let M := ∫ z,ψ z*f z ∂ν
  let Y := ∫ z,ψ z*L z ∂ν
  let J := ∫ z,ψ z*f z*log (L z) ∂ν
  have hLc : Continuous L := contactOpening_continuous hv hV a0
  have hL0 (z) : 0<L z := zero_lt_one.trans_le (ha0.trans (contactOpening_ge v a0 z))
  have fc : Continuous f := physDefect_continuous hv
  obtain ⟨T,hT⟩ := hK.exists_bound_of_continuousOn hLc.continuousOn
  let b := max a0 T+1
  have hb : a0≤b := by unfold b;linarith [le_max_left a0 T]
  have hbL (z) (hz:z∈D) : L z≤b :=
    (le_abs_self _).trans ((hT z (subset_closure hz)).trans (by
      unfold b;linarith [le_max_right a0 T]))
  let η : Measure ℝ := volume.restrict (Ioc a0 b)
  let K (z : OrdinaryST n) (a : ℝ) := ψ z*(contactOpeningLoss v a0 z a-f z/a)
  have hI : Integrable (Function.uncurry K) (ν.prod η) :=
    actual_opening_product_integrable hv hV hψ hD hK hF ha0 hb
  have hSwap := integral_integral_swap hI
  have hInside : ∀ᵐ a ∂η,(∫ z,K z a ∂ν)=X a-M/a :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun a ha=>actual_opening_inside_integral
      hv hV hψ hD hK hF ha0 ha.1.le)
  have hIab : Integrable (fun a=>X a-M/a) η := hI.integral_prod_right.congr hInside
  have hIntError := opening_integrable_error ha0 hb hC
  have hA : (∫ a,X a-M/a ∂η)≤2*C := by
    refine (integral_mono_ae hIab (intervalIntegrable_iff_integrableOn_Ioc_of_le hb |>.mp hIntError.1) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have h := hLoss a ha.1.le
      change X a≤M/a+C/(a*√a) at h
      linarith
    · simpa [η,intervalIntegral.integral_of_le hb] using hIntError.2
  have hUpper : (∫ z,∫ a,K z a ∂η ∂ν)≤2*C := by
    rw [hSwap,integral_congr_ae hInside]
    exact hA
  let lower (z : OrdinaryST n) := ψ z*(L z-f z*log (L z)-a0-((n+1:ℕ):ℝ)*f z/2)
  have hlower : Continuous lower := by
    unfold lower
    exact hψ.mul (((hLc.sub (fc.mul (hLc.log (fun z=>(hL0 z).ne')))).sub continuous_const).sub
      ((continuous_const.mul fc).div_const _))
  have hIL : Integrable lower ν := (hlower.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hPoint : ∀ᵐ z ∂ν,lower z≤∫ a,K z a ∂η := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have h := actual_opening_pointwise_integral hv hV ha0 z (hF z hz) (hbL z hz)
    have hh := mul_le_mul_of_nonneg_left h (hψ0 z)
    unfold lower K
    rw [intervalIntegral.integral_of_le hb,←MeasureTheory.integral_const_mul] at hh
    exact hh
  have hLower := (integral_mono_ae hIL hI.integral_prod_left hPoint).trans hUpper
  have hIY : Integrable (fun z=>ψ z*L z) ν :=
    ((hψ.mul hLc).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIJ : Integrable (fun z=>ψ z*f z*log (L z)) ν :=
    (((hψ.mul fc).mul (hLc.log (fun z=>(hL0 z).ne'))).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIP : Integrable ψ ν := (hψ.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIM : Integrable (fun z=>ψ z*f z) ν :=
    ((hψ.mul fc).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hExpand : lower=(fun z=>ψ z*L z-ψ z*f z*log (L z)-a0*ψ z-
      ((n+1:ℕ):ℝ)/2*(ψ z*f z)) := by
    funext z
    unfold lower
    ring
  have hSub1 : (∫ z,ψ z*L z-ψ z*f z*log (L z)-a0*ψ z-
      ((n+1:ℕ):ℝ)/2*(ψ z*f z) ∂ν)=
      (∫ z,ψ z*L z-ψ z*f z*log (L z)-a0*ψ z ∂ν)-
      (((n+1:ℕ):ℝ)/2)*M := by
    have hh := integral_sub ((hIY.sub hIJ).sub (hIP.const_mul a0))
      (hIM.const_mul (((n+1:ℕ):ℝ)/2))
    simp only [Pi.sub_apply] at hh
    rw [MeasureTheory.integral_const_mul] at hh
    exact hh
  have hSub2 : (∫ z,ψ z*L z-ψ z*f z*log (L z)-a0*ψ z ∂ν)=
      (∫ z,ψ z*L z-ψ z*f z*log (L z) ∂ν)-a0*(∫ z,ψ z ∂ν) := by
    have hh := integral_sub (hIY.sub hIJ) (hIP.const_mul a0)
    simp only [Pi.sub_apply] at hh
    rw [MeasureTheory.integral_const_mul] at hh
    exact hh
  rw [hExpand,hSub1,hSub2,integral_sub hIY hIJ] at hLower
  change Y-J-a0*(∫ z,ψ z ∂ν)-((n+1:ℕ):ℝ)/2*M≤2*C at hLower
  change Y≤J+a0*(∫ z,ψ z ∂ν)+((n+1:ℕ):ℝ)*M/2+2*C
  simp only [div_eq_mul_inv] at hLower ⊢
  linarith only [hLower]

end Caloric.Actual
