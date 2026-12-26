import Directional.ActualCharacterizationObstruction
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
namespace Directional
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For nonnegative data, the actual strong Lp energy inequality plus
AE measurability, equivalent to the norm inequality for p>0. -/
def StrongEnergy (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V) (p C:ℝ):Prop:=
  ∀ f:V→ℝ≥0∞,AEMeasurable f μ→(∫⁻ x,f x^p ∂μ)≠⊤→
    AEMeasurable (T f) μ ∧
    (∫⁻ x,T f x^p ∂μ)≤ENNReal.ofReal (C^p)*(∫⁻ x,f x^p ∂μ)

def UniformStrongLine (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→StrongEnergy (lineMax (↑W:Set V)) μ p C

def UniformStrongTube (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→StrongEnergy (tubeMax μ (↑W:Set V)) μ p C

theorem actual_strong_implies_weak (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V)
    {p C:ℝ} (hp:0<p) (hC:0≤C) (hs:StrongEnergy T μ p C):
    WeakIndicator T μ p C:=by
  classical
  intro E hE hEp hEf α hα
  have hf:AEMeasurable (ind E) μ:=aemeasurable_const.indicator₀ hE
  have hpow:(fun x=>ind E x^p)=ind E:=by
    funext x
    by_cases hx:x∈E
    · simp [ind,hx]
    · simp [ind,hx,ENNReal.zero_rpow_of_pos hp]
  have hmass:(∫⁻ x,ind E x^p ∂μ)=μ E:=by
    rw [hpow,ind,lintegral_indicator_const₀ hE,one_mul]
  obtain ⟨hTm,hT⟩:=hs (ind E) hf (by rw [hmass];exact hEf)
  rw [hmass] at hT
  let a:ℝ≥0∞:=ENNReal.ofReal (α^p)
  have ha:0<a:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα _)
  have haf:a≠⊤:=ENNReal.ofReal_ne_top
  have hsub:{x|ENNReal.ofReal α<T (ind E) x}⊆{x|a≤T (ind E) x^p}:=by
    intro x hx
    change ENNReal.ofReal (α^p)≤T (ind E) x^p
    rw [←ENNReal.ofReal_rpow_of_nonneg hα.le hp.le]
    exact ENNReal.rpow_le_rpow hx.le hp.le
  have hmp:AEMeasurable (fun x=>T (ind E) x^p) μ:=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hTm
  have H:μ {x|a≤T (ind E) x^p}≤(∫⁻ x,T (ind E) x^p ∂μ)/a:=
    meas_ge_le_lintegral_div hmp ha.ne' haf
  have hdiv:(ENNReal.ofReal (C^p)*μ E)/a=ENNReal.ofReal ((C/α)^p)*μ E:=by
    rw [Real.div_rpow hC hα.le,ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hα _),
      ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
    change a⁻¹*(ENNReal.ofReal (C^p)*μ E)=_
    rw [mul_assoc]
  calc
    distribution T μ E α≤μ {x|a≤T (ind E) x^p}:=measure_mono hsub
    _≤(∫⁻ x,T (ind E) x^p ∂μ)/a:=H
    _≤(ENNReal.ofReal (C^p)*μ E)/a:=by gcongr
    _=_:=hdiv

theorem actual_strongLine_implies_weak (μ:Measure V) (S:Set V) {p C:ℝ}
    (hp:0<p) (hC:0≤C) (hs:UniformStrongLine μ S p C):
    UniformWeakLine μ S p C:=
  fun W hW=>actual_strong_implies_weak _ μ hp hC (hs W hW)

theorem actual_strongTube_implies_weak (μ:Measure V) (S:Set V) {p C:ℝ}
    (hp:0<p) (hC:0≤C) (hs:UniformStrongTube μ S p C):
    UniformWeakTube μ S p C:=
  fun W hW=>actual_strong_implies_weak _ μ hp hC (hs W hW)

/-- Strong estimate for either single exponent p>1 implies the finite
rank obstruction. In particular Theorem B item (3) implies item (2). -/
theorem actual_single_strong_implies_rank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1<p) (hC:0≤C)
    (hs:UniformStrongLine volume S p C∨UniformStrongTube volume S p C):
    HasFiniteRank η S:=
  actual_weak_implies_finiteRank hD S hη hη1 hp.le hC
    (hs.imp (actual_strongLine_implies_weak volume S (by linarith) hC)
      (actual_strongTube_implies_weak volume S (by linarith) hC))
end
end Directional
