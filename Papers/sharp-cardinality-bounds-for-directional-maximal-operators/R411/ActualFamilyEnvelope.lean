import R411.SimplexCoordinateReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Countable actual family maximum as an extended measurable function. -/
def actualFamilyMax {n : ℕ} {Q : Type*} (F : Q→ActualL2 n) (x : DVec n) : ℝ≥0∞ :=
  ⨆ a : Q, ‖F a x‖ₑ

lemma actualFamilyMax_measurable {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n) :
    Measurable (actualFamilyMax F) :=
  Measurable.iSup (fun a=>(Lp.stronglyMeasurable (F a)).measurable.enorm)

lemma actualOutputLp_two_square {n : ℕ} (g : DVec n→ℝ≥0∞) :
    (actualOutputLp 2 g)^2=∫⁻ x,g x^2 := by
  unfold actualOutputLp
  norm_num [ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast _ 2,← ENNReal.rpow_mul]
  norm_num

lemma actualFamilyMax_finite_ae {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    ∀ᵐ x : DVec n ∂volume, actualFamilyMax F x<⊤ := by
  have H : (∫⁻ x,(actualFamilyMax F x)^2)<⊤ := by
    rw [← actualOutputLp_two_square]
    exact ENNReal.pow_lt_top hF
  filter_upwards [ae_lt_top ((actualFamilyMax_measurable F).pow_const 2) H.ne] with x hx
  by_contra h
  rw [not_lt,top_le_iff] at h
  simp [h] at hx

lemma actualFamilyMax_real_norm {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    eLpNorm (fun x=>(actualFamilyMax F x).toReal) 2 volume =
      actualOutputLp 2 (actualFamilyMax F) := by
  unfold actualOutputLp
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  norm_num [ENNReal.rpow_ofNat]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [actualFamilyMax_finite_ae F hF] with x hx
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]

lemma actualFamilyMax_real_memLp {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    MemLp (fun x=>(actualFamilyMax F x).toReal) 2 volume := by
  refine ⟨(ENNReal.measurable_toReal.comp (actualFamilyMax_measurable F)).aestronglyMeasurable,?_⟩
  rw [actualFamilyMax_real_norm F hF]
  exact hF

def actualFamilyEnvelopeLp {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) : ActualRealL2 n :=
  (actualFamilyMax_real_memLp F hF).toLp (fun x=>(actualFamilyMax F x).toReal)

lemma actualFamilyEnvelopeLp_norm {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) :
    ‖actualFamilyEnvelopeLp F hF‖=(actualOutputLp 2 (actualFamilyMax F)).toReal := by
  rw [actualFamilyEnvelopeLp,Lp.norm_toLp,actualFamilyMax_real_norm F hF]

lemma actualFamilyEnvelopeLp_majorizes {n : ℕ} {Q : Type*} [Countable Q] (F : Q→ActualL2 n)
    (hF : actualOutputLp 2 (actualFamilyMax F)<⊤) (a : Q) :
    ∀ᵐ x : DVec n ∂volume, ‖F a x‖≤actualFamilyEnvelopeLp F hF x := by
  filter_upwards [(actualFamilyMax_real_memLp F hF).coeFn_toLp,actualFamilyMax_finite_ae F hF] with x h1 hx
  change actualFamilyEnvelopeLp F hF x=(actualFamilyMax F x).toReal at h1
  rw [h1]
  have H := ENNReal.toReal_mono hx.ne (le_iSup (fun a : Q=>‖F a x‖ₑ) a)
  simpa [actualFamilyMax,← ofReal_norm] using H

/-- Actual real L² envelope from any proved maximal-family bound. This
discharges the local-envelope representation in the abstract telescope. -/
theorem actualFamilyEnvelope_of_bound {n : ℕ} {Q : Type*} [Countable Q]
    (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ u : ActualL2 n, actualOutputLp 2 (fun x=>⨆ a : Q,‖actualFourierMultiplier (m a) u x‖ₑ)≤
      ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :
    ∃ env : ActualL2 n→ActualRealL2 n,
      (∀ u,‖env u‖≤K*‖u‖) ∧
      ∀ a u,∀ᵐ x : DVec n ∂volume, ‖actualFourierMultiplier (m a) u x‖≤env u x := by
  let F (u : ActualL2 n) (a : Q) := actualFourierMultiplier (m a) u
  have hF (u : ActualL2 n) : actualOutputLp 2 (actualFamilyMax (F u))<⊤ :=
    (h u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  refine ⟨fun u=>actualFamilyEnvelopeLp (F u) (hF u),?_,?_⟩
  · intro u
    rw [actualFamilyEnvelopeLp_norm]
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (h u)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal (norm_nonneg u)] using H
  · exact fun a u=>actualFamilyEnvelopeLp_majorizes (F u) (hF u) a

end
end R411
