import R466.ActualV5
import R466.ActualBergmanFinal
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

/-- Every ordinarily (complex Fréchet) holomorphic function on the genuine
polydisc belongs to the separately holomorphic analytic class used in the proof. -/
theorem classical_holomorphic_is_polydiscAnalytic {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:DifferentiableOn ℂ f (polydisc d 1)):PolydiscAnalytic f:=by
  refine ⟨hf.continuousOn,?_⟩
  intro z hz j
  have H:Differentiable ℂ (fun a:ℂ=>Function.update z j a):=by
    rw [differentiable_pi]
    intro k
    by_cases h:k=j
    · subst k
      simpa only [Function.update_self] using (differentiable_id : Differentiable ℂ (id:ℂ→ℂ))
    · simpa only [Function.update_of_ne h] using (differentiable_const (𝕜:=ℂ) (c:=z k))
  exact hf.comp H.differentiableOn (fun a ha k=>by
    by_cases he:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using ha
    · simpa [Function.update_of_ne he] using hz k)

theorem hardy_norm_finite_of_power_integral {d:ℕ} {p:ℝ} (hp:0<p)
    (f:(Fin d→ℂ)→ℂ) (h:hardyPowerIntegral d p f≠∞):hardyENorm d p f≠∞:=by
  have H:hardyENorm d p f≤(hardyPowerIntegral d p f)^(1/p):=by
    apply iSup_le
    intro R
    have hR:(eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d))^p≤hardyPowerIntegral d p f:=by
      rw [←radial_norm_power_eq f p hp R]
      exact le_iSup (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^p) ∂torusMeasure d) R
    have H:=ENNReal.rpow_le_rpow hR (by positivity : 0≤1/p)
    rwa [←ENNReal.rpow_mul,mul_one_div_cancel hp.ne',ENNReal.rpow_one] at H
  exact ne_top_of_le_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) h)) H

/-- Every actual Hardy analytic function with finite power-integral has its
zero-extended representative in the Banach realization. -/
theorem hardy_class_has_hardySpace_representative {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hg:HardyClass p g):
    ∃ f:HardySpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨hg.1.1.congr he,?_⟩
    intro z hz j
    apply (hg.1.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  have hNorm:hardyENorm d p F=hardyENorm d p g:=by
    unfold hardyENorm
    congr 1
    funext R
    exact eLpNorm_congr_ae (ae_of_all _ (fun ξ=>he _ (radialPoint_mem _ R.2.1.le R.2.2 ξ)))
  let f:HardySpace d p:=⟨F,⟨hF,by rw [hNorm];exact hardy_norm_finite_of_power_integral (by linarith [(Fact.out : 1≤p)]) g hg.2,
    fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

theorem actual_SI_iff_raw_SI {ι:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1):
    SimplyInterpolating (p:=p) z↔RawSimplyInterpolating p z:=by
  refine ⟨actual_SI_implies_raw_SI z,?_⟩
  intro h b
  obtain ⟨g,hg,hinterp⟩:=h b.val b.property
  obtain ⟨f,hf⟩:=hardy_class_has_hardySpace_representative g hg
  exact ⟨f,fun i=>by rw [traceCoordinate,hf _ (hz i)];exact hinterp i⟩

/-- Source-level theorem from the usual complex Fréchet differentiability
convention for every actual H^p interpolant, instead of a separate-slice
representation. The output applies even to the larger separately analytic
class; the original jointly holomorphic onto property is already the premise. -/
theorem R466_V5_theorem_1_1_classical_analytic {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,
      DifferentiableOn ℂ f (polydisc d 1)∧hardyPowerIntegral d p f≠∞∧
        ∀ i,b i=(↑(hardyWeight (z i)^(1/p)):ℂ)*f (z i)):
    HardyCarlesonConclusionsV5 z∧UniversallyInterpolating (p:=p) z:=by
  apply R466_V5_theorem_1_1 hd hp z hz hinj
  apply (actual_SI_iff_raw_SI z hz).mpr
  intro b hb
  obtain ⟨f,hf,hN,hD⟩:=hSI b hb
  exact ⟨f,⟨classical_holomorphic_is_polydiscAnalytic f hf,hN⟩,hD⟩

/-- Canonical manuscript-labelled Proposition 6.1, the exact actual
normalized-area Bergman theorem for every finite/countable sequence. -/
theorem R466_V5_proposition_6_1 {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:BergmanSimplyInterpolating (p:=p) z):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f)∧BergmanUniversallyInterpolating (p:=p) z:=
  paper_R466_bergman_prop hd hp z hz hSI
/-- Actual finite-area classical analytic functions have the same zero-
extended Banach representative, with no norm or interpolation assumption
beyond the finite source integral. -/
theorem bergman_class_has_banach_representative {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hg:PolydiscAnalytic g) (hN:bergmanPowerIntegral d p g≠∞):
    ∃ f:BergmanSpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨hg.1.congr he,?_⟩
    intro z hz j
    apply (hg.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  have hNorm:bergmanENorm d p F=bergmanENorm d p g:=by
    unfold bergmanENorm bergmanDiskMeasure
    apply eLpNorm_congr_ae
    exact ae_restrict_of_forall_mem (polydisc_isOpen d 1).measurableSet he
  have hp:0<p:=by linarith [(Fact.out : 1≤p)]
  have hgN:bergmanENorm d p g≠∞:=by
    intro hgTop
    rw [bergmanPowerIntegral_eq_norm_power g hp,hgTop,ENNReal.top_rpow_of_pos hp] at hN
    exact hN rfl
  let f:BergmanSpace d p:=⟨F,⟨hF,by rw [hNorm];exact hgN,fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

/-- Original Prop. 6.1 from ordinary joint complex holomorphicity and the
actual area integrals, with the stronger all-separately-holomorphic output. -/
theorem R466_V5_proposition_6_1_classical_analytic {ι:Type u} [Countable ι] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (hp:2<p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z)
    (hSI:∀ b:ι→ℂ,Memℓp b (ENNReal.ofReal p)→∃ f:(Fin d→ℂ)→ℂ,
      DifferentiableOn ℂ f (polydisc d 1)∧bergmanPowerIntegral d p f≠∞∧
        ∀ i,b i=(↑(bergmanWeight (z i)^(1/p)):ℂ)*f (z i)):
    (∃ C:ℝ≥0∞,C≠∞∧∀ s:ℝ,0<s→∀ f:(Fin d→ℂ)→ℂ,PolydiscAnalytic f→
      (∑' i,ENNReal.ofReal (bergmanWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
        C*bergmanPowerIntegral d s f)∧BergmanUniversallyInterpolating (p:=p) z:=by
  apply R466_V5_proposition_6_1 hd hp z hz hinj
  intro b
  obtain ⟨g,hg,hN,hD⟩:=hSI b.val b.property
  obtain ⟨f,hf⟩:=bergman_class_has_banach_representative g (classical_holomorphic_is_polydiscAnalytic g hg) hN
  exact ⟨f,fun i=>by rw [bergmanTraceCoordinate,hf _ (hz i)];exact hD i⟩
end
end R466
