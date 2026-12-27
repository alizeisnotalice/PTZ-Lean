import Caloric.ActualLossCauchy
import Caloric.ActualLossScalar

/-! Literal Lemma 4: the leading coefficient of M/a is one, with the
remaining error uniform in smoothing and a. Derived from the actual
weighted area inequality, physical Taylor, actual energy and IBP.
Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

theorem actual_contact_loss_taylor_integral {n : ℕ}
    {v ψ : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    {a0 a : ℝ} (ha : 0<a) (hF : ∀ z∈D,0≤physDefect v z)
    (hv0 : ∀ z∈D,0<v z)
    {C : ℝ} (hC : 0≤C)
    (hTaylor : ∀ z,0<v z → ‖spatialGradient v z‖^2≤2*a*v z →
      |ψ (contactMap v a z)-ψ z-contactB ψ v z/a| ≤ C*contactJetEnergy v z/a^2) :
    (∫ z in D,(1-contactLoss v a0 a z)*(ψ (contactMap v a z)-ψ z))≤
      (∫ z in D,contactB ψ v z)/a-
      (∫ z in D,contactLoss v a0 a z*contactB ψ v z)/a+
      C*(∫ z in D,contactJetEnergy v z)/a^2 := by
  let E := contactLoss v a0 a
  let P := contactMap v a
  let G := contactJetEnergy v
  let B := contactB ψ v
  have hE := contactLoss_bounds_on (a0:=a0) hv ha hF
  have hEm : Measurable E := contactLoss_measurable hv a0 a
  have hEb (z) (hz:z∈D) : ‖E z‖≤1 := by
    rw [Real.norm_of_nonneg (hE z hz).1]
    exact (hE z hz).2
  have h1Eb (z) (hz:z∈D) : ‖1-E z‖≤1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hE z hz).2)]
    linarith [(hE z hz).1]
  have hGc : Continuous G := contactJetEnergy_continuous hv
  have hBc : Continuous B := contactB_continuous hv hψ
  have hDiff : Continuous (fun z=>ψ (P z)-ψ z) :=
    (hψ.continuous.comp (contactMap_continuous hv a)).sub hψ.continuous
  have hI : IntegrableOn (fun z=>(1-E z)*(ψ (P z)-ψ z)) D :=
    compact_restrict_bounded_mul hD hK (measurable_const.sub hEm) zero_le_one h1Eb hDiff
  have hIB : IntegrableOn B D := (hBc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hIEB : IntegrableOn (fun z=>E z*B z) D :=
    compact_restrict_bounded_mul hD hK hEm zero_le_one hEb hBc
  have hIG : IntegrableOn G D := (hGc.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hPoint : ∀ z∈D,(1-E z)*(ψ (P z)-ψ z)≤
      B z/a-E z*B z/a+C*G z/a^2 := by
    intro z hz
    have hG0 : 0≤G z := by unfold G contactJetEnergy;positivity
    by_cases hc:contactAdmissible v a0 a z
    · have ht := hTaylor z (hv0 z hz) hc.2.2.2
      have ht' := (le_abs_self _).trans ht
      have hZE := hE z hz
      have hb := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hZE.2)
      have hG' : 0≤C*G z/a^2 := by positivity
      have hx := mul_le_mul_of_nonneg_right (show 1-E z≤1 by linarith [hZE.1]) hG'
      change (1-E z)*(ψ (P z)-ψ z-B z/a)≤(1-E z)*(C*G z/a^2) at hb
      simp only [div_eq_mul_inv] at hb hx ⊢
      linarith only [hb,hx]
    · have he : E z=1 := by unfold E contactLoss;rw [indicator_of_notMem hc];simp
      rw [he]
      simp
      positivity
  have hiR : IntegrableOn (fun z=>B z/a-E z*B z/a+C*G z/a^2) D :=
    ((hIB.div_const a).sub (hIEB.div_const a)).add ((hIG.const_mul C).div_const (a^2))
  have h := integral_mono_ae hI hiR ((ae_restrict_mem hD.measurableSet).mono hPoint)
  have hIntAdd : (∫ z in D,B z/a-E z*B z/a+C*G z/a^2)=
      (∫ z in D,B z/a-E z*B z/a)+(∫ z in D,C*G z/a^2) := by
    simpa only [Pi.sub_apply] using integral_add
      ((hIB.div_const a).sub (hIEB.div_const a)) ((hIG.const_mul C).div_const (a^2))
  have hIntSub : (∫ z in D,B z/a-E z*B z/a)=
      (∫ z in D,B z/a)-(∫ z in D,E z*B z/a) :=
    integral_sub (hIB.div_const a) (hIEB.div_const a)
  rw [hIntAdd,hIntSub,integral_div,integral_div,integral_div,integral_const_mul] at h
  exact h

/-- Uniform areal loss for every physical smooth positive graph with
a common positive-time bound and nonnegative heat defect. The
cutoff, a0, D and constant are fixed independently of v. -/
theorem actual_contact_loss_uniform {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφN : (tsupport φ).Nonempty) {B t0 : ℝ} (hB : 0<B)
    (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ D : Set (OrdinaryST n),∃ C : ℝ,
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0<z.2} ∧
      tsupport φ⊆D ∧ 0≤C ∧
      ∀ v : OrdinaryST n→ℝ,ContDiff ℝ 2 v →
        (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
        (∀ z,t0<z.2→0≤physDefect v z) →
        let M := ∫ z,φ z^2*physDefect v z
        M≤1 → ∀ a≥a0,
          0≤contactLossIntegral (fun z=>φ z^2) v D a0 a ∧
          contactLossIntegral (fun z=>φ z^2) v D a0 a≤M/a+C/(a*√a) := by
  let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
  have hψ : ContDiff ℝ 2 ψ := hφ.pow 2
  have hψc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact hφc
    intro z hz
    apply subset_tsupport
    exact fun h=>hz (by simp [ψ,h])
  have hψS : tsupport ψ⊆tsupport φ := by apply closure_mono;intro z hz;exact fun h=>hz (by simp [ψ,h])
  obtain ⟨a0,ha0,D,hD,hK,hDtime,hTD,hCover⟩ :=
    actual_contact_cover hB hφc hφN hTime
  obtain ⟨Q,hQ,hQ'⟩ := actual_contact_local_energy hD hK hB hDtime
  obtain ⟨Ct,hCt,hT⟩ := contactMap_taylor_bound hψ hψc
  obtain ⟨Cb,hCb,hBC⟩ := contactB_square_bound hφ hφc
  let K := max (Ct*Q) (Cb*√Q)
  have hK0 : 0≤K := (mul_nonneg hCt hQ).trans (le_max_left _ _)
  let C := K*√(2+2*K+K^2)+K
  have hC0 : 0≤C := by unfold C;positivity
  refine ⟨a0,ha0,D,C,hD,hK,hDtime,hTD,hC0,?_⟩
  intro v hv hV hF M hM a ha
  have ha1 := ha0.trans ha
  have ha' : 0<a := zero_lt_one.trans_le ha1
  have hFD (z) (hz:z∈D) : 0≤physDefect v z := hF z (hDtime (subset_closure hz))
  have hVpos (z) (hz:z∈D) : 0<v z := (hV z (hDtime (subset_closure hz)).le).1
  have hA := actual_contact_area_loss_difference hv hψ.continuous hψc (fun z=>sq_nonneg (φ z))
    hD hK (hψS.trans hTD) ha' hFD (hψS.trans (hCover v hv hV a ha))
  have hBmass := actual_contactB_integral hv hψ hψc hD.measurableSet (hψS.trans hTD)
  have hEn := hQ' v hv hV hF
  have hEn' : (∫ z in D,contactJetEnergy v z)≤Q := hEn
  have hCauchy := contactLoss_weighted_cauchy (a0:=a0) hv hφ hφc hD hK ha' hFD hCb hQ
    (fun z=>hBC v z) hEn'
  have hTaylor := actual_contact_loss_taylor_integral (a0:=a0) hv hψ hD hK ha' hFD hVpos hCt
    (fun z=>hT v ha' z)
  let X := contactLossIntegral ψ v D a0 a
  have hX0 : 0≤X := hA.1
  have hX := hA.2.trans hTaylor
  have hCauchy' : -(∫ z in D,contactLoss v a0 a z*contactB ψ v z)≤Cb*√Q*√X :=
    (neg_le_abs _).trans hCauchy
  have hCauchy'' : -(∫ z in D,contactLoss v a0 a z*contactB ψ v z)/a≤K*√X/a :=
    div_le_div_of_nonneg_right (hCauchy'.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))) ha'.le
  have hEnergyTerm : Ct*(∫ z in D,contactJetEnergy v z)/a^2≤K/a^2 :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hEn' hCt).trans (le_max_left _ _)) (sq_nonneg _)
  have hM0 : 0≤M := by
    unfold M
    apply integral_nonneg
    intro z
    by_cases he:ψ z=0
    · change 0≤ψ z*physDefect v z
      simp [he]
    · exact mul_nonneg (sq_nonneg _) (hF z (hTime z (hψS (subset_tsupport _ he))))
  change (∫ z in D,contactB ψ v z)=M at hBmass
  have hR : X≤M/a+K*√X/a+K/a^2 := by
    rw [hBmass] at hX
    change X≤_ at hX
    rw [neg_div] at hCauchy''
    linarith only [hX,hCauchy'',hEnergyTerm]
  exact ⟨hX0,opening_loss_absorb ha1 hM0 hM hK0 hX0 hR⟩

end Caloric.Actual
