import Caloric.ActualContactTaylor
import Caloric.ActualEntropyEnergy
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Uniform true local gradient budget and exact cutoff first-order
energy, using physical square-chain integration by parts. Draft. -/
noncomputable section
open scoped Topology BigOperators InnerProductSpace MeasureTheory ENNReal
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

theorem compact_plateau_above_time {n : ℕ} {K : Set (OrdinaryST n)}
    (hK : IsCompact K) {t0 : ℝ} (hT : K⊆{z | t0<z.2}) :
    ∃ ζ : OrdinaryST n→ℝ,ContDiff ℝ 2 ζ ∧ HasCompactSupport ζ ∧
      (∀ z,0≤ζ z ∧ ζ z≤1) ∧ (∀ z∈K,ζ z=1) ∧
      tsupport ζ⊆{z | t0<z.2} := by
  have hOpen : IsOpen {z : OrdinaryST n | t0<z.2} :=
    isOpen_lt continuous_const continuous_snd
  obtain ⟨r,hr,hR⟩ := hK.exists_cthickening_subset_open hOpen hT
  obtain ⟨r',hr',hR'⟩ := hK.exists_isCompact_cthickening
  let R := min r r'
  have hRpos : 0<R := lt_min hr hr'
  let O := thickening R K
  have hO : IsOpen O := isOpen_thickening
  have hKO : K⊆O := self_subset_thickening hRpos _
  have hCl : closure O⊆cthickening R K := closure_thickening_subset_cthickening _ _
  have hC : IsCompact (cthickening R K) :=
    hR'.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  obtain ⟨ζ,hζ,hζRange,hζS,hζK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n:=2) hO hK.isClosed hKO
  have hζC : HasCompactSupport ζ := by
    apply HasCompactSupport.of_support_subset_isCompact hC
    rw [hζS]
    exact subset_closure.trans hCl
  refine ⟨ζ,hζ,hζC,fun z=>hζRange (mem_range_self z),fun z hz=>(hζK z).mp hz,?_⟩
  rw [tsupport,hζS]
  exact hCl.trans ((cthickening_mono (min_le_left _ _) K).trans hR)

theorem actual_square_heat_chain {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    (z : OrdinaryST n) :
    physDefect (fun w=>v w^2) z=2*v z*physDefect v z+2*physGradientSq v z := by
  have hh := actual_phys_chain hv (F:=fun x=>x^2) (F1:=fun x=>2*x) (F2:=fun _=>2)
    (fun w=>by
      have hh := (hasDerivAt_id (v w)).pow 2
      change HasDerivAt (id^2) (2*v w) (v w)
      simpa using hh)
    (fun w=>by simpa using (hasDerivAt_id (v w)).const_mul 2)
    (hv.pow 2) z
  simpa [Function.comp_def] using hh

theorem integral_restrict_of_point_support {n : ℕ} {D : Set (OrdinaryST n)}
    (hD : MeasurableSet D) {f : OrdinaryST n→ℝ}
    (hSupp : ∀ z,z∉D→f z=0) :
    (∫ z in D,f z)=∫ z,f z := by
  rw [←integral_indicator hD]
  congr 1
  funext z
  by_cases hz:z∈D
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz,hSupp z hz]

/-- Uniform true gradient and graph-square budget throughout D
for every physical graph with a common bound on the upper half-space
and nonnegative heat defect there. -/
theorem actual_contact_local_energy {n : ℕ} {D : Set (OrdinaryST n)}
    (hD : IsOpen D) (hK : IsCompact (closure D)) {B t0 : ℝ} (hB : 0<B)
    (hTime : closure D⊆{z | t0<z.2}) :
    ∃ Q : ℝ,0≤Q ∧ ∀ v : OrdinaryST n→ℝ,ContDiff ℝ 2 v →
      (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
      (∀ z,t0<z.2→0≤physDefect v z) →
      (∫ z in D,‖spatialGradient v z‖^2+v z^2)≤Q := by
  have hDfin : volume D≠⊤ := ne_top_of_le_ne_top hK.measure_ne_top (measure_mono subset_closure)
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDfin
  obtain ⟨ζ,hζ,hζc,hζRange,hζD,hζTime⟩ := compact_plateau_above_time hK hTime
  let Q := B^2*((∫ z,|physAdjoint ζ z|)/2+(volume D).toReal)
  refine ⟨Q,by unfold Q;positivity,?_⟩
  intro v hv hV hF
  let g := physGradientSq v
  have hgc : Continuous g := actual_physGradientSq_continuous hv
  have hgD : IntegrableOn g D := (hgc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hvD : IntegrableOn (fun z=>v z^2) D :=
    ((hv.continuous.pow 2).continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hgi : Integrable (fun z=>ζ z*g z) :=
    (hζ.continuous.mul hgc).integrable_of_hasCompactSupport hζc.mul_right
  have hfi : Integrable (fun z=>ζ z*(v z*physDefect v z)) :=
    (hζ.continuous.mul (hv.continuous.mul (physDefect_continuous hv))).integrable_of_hasCompactSupport hζc.mul_right
  have hJ : Integrable (fun z=>v z^2*physAdjoint ζ z) :=
    ((hv.continuous.pow 2).mul (physAdjoint_continuous hζ)).integrable_of_hasCompactSupport (physAdjoint_compact hζc).mul_left
  have hf0 : ∀ z,0≤ζ z*(v z*physDefect v z) := by
    intro z
    by_cases he:ζ z=0
    · simp [he]
    · have ht := hζTime (subset_tsupport _ he)
      exact mul_nonneg (hζRange z).1 (mul_nonneg (hV z ht.le).1.le (hF z ht))
  have hChain := actual_phys_IBP hζ hζc (hv.pow 2)
  have he : (fun z=>ζ z*physDefect (fun w=>v w^2) z) =
      (fun z=>2*(ζ z*(v z*physDefect v z))+2*(ζ z*g z)) := by
    funext z
    rw [actual_square_heat_chain hv]
    unfold g
    ring
  rw [he,integral_add (hfi.const_mul _) (hgi.const_mul _),
    integral_const_mul,integral_const_mul] at hChain
  have h0 : 0≤(∫ z,ζ z*(v z*physDefect v z)) := integral_nonneg hf0
  have hRight : (∫ z,v z^2*physAdjoint ζ z)≤B^2*(∫ z,|physAdjoint ζ z|) := by
    rw [←integral_const_mul]
    apply integral_mono hJ (((physAdjoint_continuous hζ).integrable_of_hasCompactSupport
      (physAdjoint_compact hζc)).abs.const_mul _)
    intro z
    by_cases h:physAdjoint ζ z=0
    · simp [h]
    · have ht := hζTime (show z∈tsupport ζ from by
        by_contra hh;exact h (physAdjoint_zero_off_tsupport hh))
      have hh := hV z ht.le
      have hV2 : v z^2≤B^2 := pow_le_pow_left₀ hh.1.le hh.2 2
      calc
        _ ≤ v z^2*|physAdjoint ζ z| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hV2 (abs_nonneg _)
  have hgUpper : (∫ z,ζ z*g z)≤B^2*(∫ z,|physAdjoint ζ z|)/2 := by linarith
  have hgD' : (∫ z in D,g z)≤∫ z,ζ z*g z := by
    have hh : (∫ z in D,g z)=(∫ z in D,ζ z*g z) := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hz
      change g z=ζ z*g z
      rw [hζD z (subset_closure hz),one_mul]
    rw [hh]
    exact setIntegral_le_integral hgi (ae_of_all _ fun z=>
      mul_nonneg (hζRange z).1 (physGradientSq_nonneg v z))
  have hvBound : (∫ z in D,v z^2)≤B^2*(volume D).toReal := by
    have he : (∫ _ in D,B^2)=B^2*(volume D).toReal := by
      rw [MeasureTheory.integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
    rw [←he]
    apply integral_mono_ae hvD
      (integrable_const (B^2))
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have ht := hTime (subset_closure hz)
    exact pow_le_pow_left₀ (hV z ht.le).1.le (hV z ht.le).2 2
  have hjet : (fun z=>‖spatialGradient v z‖^2+v z^2)=(fun z=>g z+v z^2) := by
    funext z
    rw [(contact_ordinary_jets hv z).2]
  rw [hjet,integral_add hgD hvD]
  unfold Q
  linarith

theorem contactB_eq_ordinary_sum {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ) (z : OrdinaryST n) :
    contactB ψ v z=-(∑ i : Fin n,
      ordinaryPartial (physSpaceDir n i) ψ z*ordinaryPartial (physSpaceDir n i) v z)+
      ordinaryPartial (physTimeDir n) ψ z*v z := by
  unfold contactB
  rw [←(spaceBasis n).sum_inner_mul_inner (spatialGradient ψ z) (spatialGradient v z)]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_comm (spatialGradient v z) (spaceBasis n i),
      spatialGradient_eq_restriction (hψ.differentiable (by norm_num) z),
      spatialGradient_eq_restriction (hv.differentiable (by norm_num) z),
      gradientRestriction_inner,gradientRestriction_inner]
    rfl

/-- Exact first-order integrated mass M with the original gradient
and time derivative terms. No loss in the leading coefficient. -/
theorem actual_contactB_integral {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    {D : Set (OrdinaryST n)} (hD : MeasurableSet D) (hSupp : tsupport ψ⊆D) :
    (∫ z in D,contactB ψ v z)=∫ z,ψ z*physDefect v z := by
  have hs : ∀ z,z∉D→contactB ψ v z=0 := by
    intro z hz
    have ht : z∉tsupport ψ := fun h=>hz (hSupp h)
    rw [contactB_eq_ordinary_sum hv hψ]
    unfold ordinaryPartial
    simp [fderiv_of_notMem_tsupport ℝ ht]
  rw [integral_restrict_of_point_support hD hs]
  simp_rw [contactB_eq_ordinary_sum hv hψ]
  have hi (i : Fin n) : Integrable (fun z=>ordinaryPartial (physSpaceDir n i) ψ z*
      ordinaryPartial (physSpaceDir n i) v z) :=
    ((ordinaryPartial_continuous _ (hψ.of_le (by norm_num))).mul
      (ordinaryPartial_continuous _ (hv.of_le (by norm_num)))).integrable_of_hasCompactSupport (ordinaryPartial_compact hψc _).mul_right
  have hiT : Integrable (fun z=>ordinaryPartial (physTimeDir n) ψ z*v z) :=
    ((ordinaryPartial_continuous _ (hψ.of_le (by norm_num))).mul hv.continuous).integrable_of_hasCompactSupport (ordinaryPartial_compact hψc _).mul_right
  have hiT' : Integrable (fun z=>ψ z*ordinaryPartial (physTimeDir n) v z) :=
    (hψ.continuous.mul (ordinaryPartial_continuous _ (hv.of_le (by norm_num)))).integrable_of_hasCompactSupport hψc.mul_right
  have hi' (i : Fin n) : Integrable (fun z=>ψ z*ordinarySecond (physSpaceDir n i) v z) :=
    (hψ.continuous.mul (ordinarySecond_continuous _ hv)).integrable_of_hasCompactSupport hψc.mul_right
  change (∫ z,(-(fun z=>∑ i : Fin n,ordinaryPartial (physSpaceDir n i) ψ z*ordinaryPartial (physSpaceDir n i) v z)) z+ordinaryPartial (physTimeDir n) ψ z*v z)=_
  rw [integral_add ((integrable_finsetSum _ (fun i _=>hi i)).neg) hiT]
  change (∫ z,-(∑ i : Fin n,ordinaryPartial (physSpaceDir n i) ψ z*ordinaryPartial (physSpaceDir n i) v z))+(∫ z,ordinaryPartial (physTimeDir n) ψ z*v z)=_
  rw [integral_neg,integral_finsetSum _ (fun i _=>hi i)]
  unfold physDefect physLap
  simp_rw [mul_sub,Finset.mul_sum]
  rw [integral_sub (integrable_finsetSum _ (fun i _=>hi' i)) hiT',
    integral_finsetSum _ (fun i _=>hi' i)]
  have hT := actual_IBP_one (hψ.of_le (by norm_num)) hψc (hv.of_le (by norm_num)) (physTimeDir n)
  have hS (i : Fin n) := actual_IBP_one (hψ.of_le (by norm_num)) hψc
    (ordinaryPartial_contDiff (physSpaceDir n i) hv) (physSpaceDir n i)
  unfold ordinarySecond
  simp_rw [hS]
  rw [Finset.sum_neg_distrib,hT,sub_neg_eq_add]

end Caloric.Actual
