import R466.ActualHardyEmbedding
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
universe u

theorem radial_norm_power_eq {d:ℕ} (f:(Fin d→ℂ)→ℂ) (p:ℝ) (hp:0<p) (R:HardyRadius):
    (∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^p) ∂torusMeasure d)=
      (eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d))^p:=by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro ξ
  rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem hardyPowerIntegral_le_norm_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) {p:ℝ} (hp:0<p):
    hardyPowerIntegral d p f≤(hardyENorm d p f)^p:=by
  apply iSup_le
  intro R
  rw [radial_norm_power_eq f p hp R]
  exact ENNReal.rpow_le_rpow (radial_eLpNorm_le p f R) hp.le

theorem traceCoordinate_power {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:HardySpace d p):
    ‖traceCoordinate z f‖^p=hardyWeight z*‖f.val z‖^p:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  have ha:0<hardyWeight z:=hardyWeight_pos _ hz
  unfold traceCoordinate
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (norm_nonneg _),←Real.rpow_mul ha.le,one_div_mul_cancel hp.ne',Real.rpow_one]

/-- Actual bounded trace into l^p, including construction of the trace as
an l^p member rather than assuming this in the domain. -/
theorem hardy_embedding_bounded_trace {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ≥0∞) (hC:C≠∞)
    (hEmbed:∀ f:HardySpace d p,
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p))≤C*hardyPowerIntegral d p f.val):
    ∀ f:HardySpace d p,∃ b:TraceLp ι p,(∀ i,b i=traceCoordinate (z i) f)∧‖b‖≤C.toReal^(1/p)*‖f‖:=by
  intro f
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  let E:ℝ≥0∞:=C*(hardyENorm d p f.val)^p
  have hE:E≠∞:=ENNReal.mul_ne_top hC (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1))
  have H:∀ J:Finset ι,∑ i∈J,‖traceCoordinate (z i) f‖^p≤E.toReal:=by
    intro J
    have H':ENNReal.ofReal (∑ i∈J,‖traceCoordinate (z i) f‖^p)≤E:=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _=∑ i∈J,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p):=by
          apply Finset.sum_congr rfl
          intro i _
          rw [traceCoordinate_power (z i) (hz i),ENNReal.ofReal_mul (hardyWeight_pos _ (hz i)).le]
        _≤_:=ENNReal.sum_le_tsum _
        _≤_:=hEmbed f
        _≤_:=mul_le_mul_left' (hardyPowerIntegral_le_norm_power f.val hp) _
    have Hreal:=ENNReal.toReal_mono hE H'
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _))] at Hreal
  have hmem:Memℓp (fun i=>traceCoordinate (z i) f) (ENNReal.ofReal p):=
    memℓp_gen' (fun J=>by rw [ENNReal.toReal_ofReal hp.le];exact H J)
  let b:TraceLp ι p:=⟨fun i=>traceCoordinate (z i) f,hmem⟩
  refine ⟨b,fun i=>rfl,?_⟩
  have hp':0<(ENNReal.ofReal p).toReal:=by rw [ENNReal.toReal_ofReal hp.le];exact hp
  rw [lp.norm_eq_tsum_rpow hp',ENNReal.toReal_ofReal hp.le]
  calc
    _≤E.toReal^(1/p):=Real.rpow_le_rpow (tsum_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))
      ((by
        have Hsum:=hmem.summable hp'
        rw [ENNReal.toReal_ofReal hp.le] at Hsum
        exact Hsum.tsum_le_of_sum_le H)) (by positivity)
    _=_:=by
      unfold E
      rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←hardyNorm_def,
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ←Real.rpow_mul (norm_nonneg _),mul_one_div_cancel hp.ne',Real.rpow_one]

def UniversallyInterpolating {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  SimplyInterpolating (p:=p) z ∧
  ∃ C:ℝ,0≤C∧∀ f:HardySpace d p,∃ b:TraceLp ι p,(∀ i,b i=traceCoordinate (z i) f)∧‖b‖≤C*‖f‖

/-- Actual all-positive-s analytic embedding and universal interpolation,
both from the original simple interpolation assumption p>2. -/
theorem hardySI_analytic_and_universal {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:SimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*hardyPowerIntegral d s f) ∧ UniversallyInterpolating (p:=p) z:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let C:ℝ≥0∞:=ENNReal.ofReal P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^2*(32:ℝ≥0∞)^d
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (ENNReal.pow_ne_top (by norm_num))
  have H:∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*hardyPowerIntegral d s f:=fun s hs f hf=>hardy_analytic_embedding_from_packing z hz θ hθ N (ENNReal.ofReal P) hPack s hs f hf
  refine ⟨⟨C,hC,H⟩,hSI,C.toReal^(1/p),Real.rpow_nonneg ENNReal.toReal_nonneg _,?_⟩
  exact hardy_embedding_bounded_trace z hz C hC (fun f=>H p (by linarith) f.val f.property.1)
end
end R466
