import R466.ActualBergmanEmbedding
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000
universe u

theorem bergmanPowerIntegral_eq_norm_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) {p:ℝ} (hp:0<p):
    bergmanPowerIntegral d p f=(bergmanENorm d p f)^p:=by
  unfold bergmanPowerIntegral bergmanENorm
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,←ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [←ofReal_norm_eq_enorm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem bergmanTraceCoordinate_power {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:Fin d→ℂ) (hz:z∈polydisc d 1)
    (f:BergmanSpace d p):
    ‖bergmanTraceCoordinate z f‖^p=bergmanWeight z*‖f.val z‖^p:=by
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  have ha:0<bergmanWeight z:=bergmanWeight_pos _ hz
  unfold bergmanTraceCoordinate
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ha.le _),
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (norm_nonneg _),←Real.rpow_mul ha.le,one_div_mul_cancel hp.ne',Real.rpow_one]

/-- Actual bounded trace into l^p, including construction of the trace as
an l^p member rather than assuming this in the domain. -/
theorem bergman_embedding_bounded_trace {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ≥0∞) (hC:C≠∞)
    (hEmbed:∀ f:BergmanSpace d p,
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p))≤C*bergmanPowerIntegral d p f.val):
    ∀ f:BergmanSpace d p,∃ b:TraceLp ι p,(∀ i,b i=bergmanTraceCoordinate (z i) f)∧‖b‖≤C.toReal^(1/p)*‖f‖:=by
  intro f
  have hp:0<p:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (Fact.out : 1≤p)
  let E:ℝ≥0∞:=C*(bergmanENorm d p f.val)^p
  have hE:E≠∞:=ENNReal.mul_ne_top hC (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hp.le f.property.2.1))
  have H:∀ J:Finset ι,∑ i∈J,‖bergmanTraceCoordinate (z i) f‖^p≤E.toReal:=by
    intro J
    have H':ENNReal.ofReal (∑ i∈J,‖bergmanTraceCoordinate (z i) f‖^p)≤E:=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _=∑ i∈J,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f.val (z i)‖^p):=by
          apply Finset.sum_congr rfl
          intro i _
          rw [bergmanTraceCoordinate_power (z i) (hz i),ENNReal.ofReal_mul (bergmanWeight_pos _ (hz i)).le]
        _≤_:=ENNReal.sum_le_tsum _
        _≤_:=hEmbed f
        _≤_:=mul_le_mul_left' ((bergmanPowerIntegral_eq_norm_power f.val hp).le) _
    have Hreal:=ENNReal.toReal_mono hE H'
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (norm_nonneg _) _))] at Hreal
  have hmem:Memℓp (fun i=>bergmanTraceCoordinate (z i) f) (ENNReal.ofReal p):=
    memℓp_gen' (fun J=>by rw [ENNReal.toReal_ofReal hp.le];exact H J)
  let b:TraceLp ι p:=⟨fun i=>bergmanTraceCoordinate (z i) f,hmem⟩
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
      rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←bergmanNorm_def,
        Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ←Real.rpow_mul (norm_nonneg _),mul_one_div_cancel hp.ne',Real.rpow_one]

def BergmanUniversallyInterpolating {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ):Prop:=
  BergmanSimplyInterpolating (p:=p) z ∧
  ∃ C:ℝ,0≤C∧∀ f:BergmanSpace d p,∃ b:TraceLp ι p,(∀ i,b i=bergmanTraceCoordinate (z i) f)∧‖b‖≤C*‖f‖


/-- Proposition 6.1 of paper R466, literal actual product Bergman area spaces:
all d≥1, all finite real p>2, actual simple interpolation not assumed bounded
on all A^p before proof; positive all-s embeddings and universally interpolating
trace at original exponent. -/
theorem paper_R466_bergman_prop {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)]
    (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f) ∧ BergmanUniversallyInterpolating (p:=p) z:=by
  obtain ⟨N,P,hP,hPack⟩:=bergmanSI_receiver_packing hd hp z hz hSI
  let C:ℝ≥0∞:=ENNReal.ofReal P*(bergmanMaxFactor N d)^2*(128:ℝ≥0∞)^d
  have hF:bergmanMaxFactor N d≠∞:=by
    unfold bergmanMaxFactor
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hC:C≠∞:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hF))
      (ENNReal.pow_ne_top (by norm_num))
  have H:∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f:=fun s hs f hf=>bergman_embedding_from_packing z hz N (ENNReal.ofReal P) hPack s hs f hf
  refine ⟨⟨C,hC,H⟩,hSI,C.toReal^(1/p),Real.rpow_nonneg ENNReal.toReal_nonneg _,?_⟩
  exact bergman_embedding_bounded_trace z hz C hC (fun f=>H p (by linarith) f.val f.property.1)
end
end R466
