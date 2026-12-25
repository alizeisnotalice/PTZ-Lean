import R466.ActualHardyConclusion
import Mathlib.Analysis.Complex.Polynomial.Basic
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- Actual quasi-Banach Hardy membership, valid for every real positive p. -/
def HardyClass {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):Prop:=
  PolydiscAnalytic f∧hardyPowerIntegral d p f≠∞

def RawSimplyInterpolating {ι:Type u} {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ):Prop:=
  ∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,HardyClass p f∧
    ∀ i,b i=(↑(hardyWeight (z i)^(1/p)):ℂ)*f (z i)

def AnalyticHardyCarleson {ι:Type u} {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ):Prop:=
  ∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,HardyClass p f→
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^p))≤C*hardyPowerIntegral d p f

theorem actual_SI_implies_raw_SI {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hSI:SimplyInterpolating (p:=p) z):RawSimplyInterpolating p z:=by
  intro b hb
  obtain ⟨f,hf⟩:=hSI ⟨b,hb⟩
  have hp:0<p:=by linarith [(Fact.out : 1≤p)]
  exact ⟨f.val,⟨f.property.1,ne_top_of_le_ne_top
    (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1)) (hardyPowerIntegral_le_norm_power f.val hp)⟩,hf⟩

theorem polynomial_power_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (k:ℕ):
    PolydiscAnalytic (fun z=>f z^k):=
  ⟨hf.1.pow k,fun z hz j=>(hf.2 z hz j).pow k⟩

theorem norm_pow_rpow (v:ℂ) (k:ℕ) (p:ℝ):‖v^k‖^p=‖v‖^((k:ℝ)*p):=by
  rw [norm_pow,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]

/-- Exact norm-power identity, including p<1 and no boundary trace premise. -/
theorem hardy_power_integral_identity {d:ℕ} (f:(Fin d→ℂ)→ℂ) (k:ℕ) (p:ℝ):
    hardyPowerIntegral d p (fun z=>f z^k)=hardyPowerIntegral d ((k:ℝ)*p) f:=by
  unfold hardyPowerIntegral
  simp only [norm_pow_rpow]

theorem hardy_class_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (k:ℕ) (p:ℝ)
    (hf:HardyClass ((k:ℝ)*p) f):HardyClass p (fun z=>f z^k):=
  ⟨polynomial_power_analytic f hf.1 k,by rw [hardy_power_integral_identity];exact hf.2⟩

theorem normalized_trace_power {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:(Fin d→ℂ)→ℂ) (k:ℕ) (hk:0<k) {p:ℝ} (hp:0<p):
    ((↑(hardyWeight z^(1/((k:ℝ)*p))):ℂ)*f z)^k=(↑(hardyWeight z^(1/p)):ℂ)*f z^k:=by
  have hK:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  rw [mul_pow,←Complex.ofReal_pow,←Real.rpow_natCast,←Real.rpow_mul (hardyWeight_pos _ hz).le,
    show 1/((k:ℝ)*p)*(k:ℝ)=1/p by field_simp [hK,hp.ne']]

/-- The paper's subunit power reduction for SI: coordinatewise complex roots
of genuine l^p data, then actual H^{kp} interpolation. -/
theorem raw_SI_power_lower {ι:Type u} {d:ℕ} {p:ℝ} (hp:0<p) (k:ℕ) (hk:0<k)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:RawSimplyInterpolating ((k:ℝ)*p) z):RawSimplyInterpolating p z:=by
  intro b hb
  choose c hc using (fun i=>IsAlgClosed.exists_pow_nat_eq (b i) hk)
  have hK:0<(k:ℝ):=by exact_mod_cast hk
  have ha:0<(k:ℝ)*p:=mul_pos hK hp
  have hhp:0<(ENNReal.ofReal p).toReal:=by rw [ENNReal.toReal_ofReal hp.le];exact hp
  have hha:0<(ENNReal.ofReal ((k:ℝ)*p)).toReal:=by rw [ENNReal.toReal_ofReal ha.le];exact ha
  have hsum:=hb.summable hhp
  rw [ENNReal.toReal_ofReal hp.le] at hsum
  have he:∀ i,‖c i‖^((k:ℝ)*p)=‖b i‖^p:=fun i=>by rw [←norm_pow_rpow, hc i]
  have hmem:Memℓp c (ENNReal.ofReal ((k:ℝ)*p)):=by
    apply (memℓp_gen_iff hha).mpr
    rw [ENNReal.toReal_ofReal ha.le]
    simpa only [he] using hsum
  obtain ⟨g,hg,hinterp⟩:=hSI c hmem
  refine ⟨fun w=>g w^k,hardy_class_power g k p hg,?_⟩
  intro i
  rw [←hc i,hinterp i,normalized_trace_power _ (hz i) g k hk hp]

/-- Any H^p Carleson embedding forces H^{kp} Carleson by testing powers. -/
theorem analytic_carleson_power_raise {ι:Type u} {d:ℕ} {p:ℝ} (k:ℕ)
    (z:ι→Fin d→ℂ) (h:AnalyticHardyCarleson p z):AnalyticHardyCarleson ((k:ℝ)*p) z:=by
  obtain ⟨C,hC,H⟩:=h
  refine ⟨C,hC,?_⟩
  intro f hf
  have Htest:=H (fun w=>f w^k) (hardy_class_power f k p hf)
  simpa only [norm_pow_rpow,hardy_power_integral_identity] using Htest

/-- Exact conditional implication using the paper's cited external negative
construction. This theorem DOES NOT assert a Lean proof of CD's example. -/
theorem subunit_negative_power_transfer {ι:Type u} {d:ℕ} {p:ℝ} (hp:0<p) (k:ℕ) (hk:0<k)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:RawSimplyInterpolating ((k:ℝ)*p) z)
    (hNonCarleson:¬AnalyticHardyCarleson ((k:ℝ)*p) z):
    RawSimplyInterpolating p z ∧ ¬AnalyticHardyCarleson p z:=
  ⟨raw_SI_power_lower hp k hk z hz hSI,
    fun h=>hNonCarleson (analytic_carleson_power_raise k z h)⟩

end
end R466
