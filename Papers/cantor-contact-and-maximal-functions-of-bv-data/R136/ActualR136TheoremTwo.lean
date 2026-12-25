import R136.ActualMaxJumpFormula
import R136.BVAbsoluteValueBudget
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact separate input, Theorem 1.1 of the cited endpoint Sobolev
paper (Hexagon 2612.07139v2): genuine all-radius positive-aperture
maximal output variation. This is a proposition, not an axiom. -/
def PositiveApertureGlobalBV (n:ℕ) (α:ℝ):Prop:=
    ∃ C:ℝ,0<C ∧ ∀g:BVSpace (n+1)→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,(∀x,0≤g x)→
    LocallyIntegrable (actualMaxReal α g) volume ∧
    ∃ K:PolarGradient univ (actualMaxReal α g),K.mass univ≤ENNReal.ofReal C*G.mass univ

lemma actualMax_mass_ac_of_variation_ae {n:ℕ} (hn:1≤n) {α:ℝ} (hα:1≤α)
    {g:BVSpace (n+1)→ℝ} (hg:Integrable g volume) (hN:∀y,0≤g y)
    (G:PolarGradient univ g) (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):K.mass≪volume:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (BVSpace (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have hM:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun hM x)
  exact actualMax_mass_ac_of_variation hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))

/-- Literal vector singular-part formula for every actual signed BV
input, after applying the separately cited global endpoint theorem.
The normal is the genuine polar of |u|, which is proved to be the
higher-trace direction on its actual approximate jump set. -/
theorem actual_R136_theorem_1_2_jump_after_endpoint {n:ℕ} (hn:1≤n) (α:ℝ) (hα:0<α)
    (hEnd:PositiveApertureGlobalBV n α):
    ∀u:BVSpace (n+1)→ℝ,Integrable u volume→
    ∀G:PolarGradient univ u,
    let g:=fun y=>|u y|
    let U:=actualMaxReal α g
    LocallyIntegrable U volume ∧ ∃ (H:PolarGradient univ g)(K:PolarGradient univ U),
      let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
      K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (H.polar x) v ∂ν):=by
  obtain ⟨C,hC,hB⟩:=hEnd
  intro u hu G
  obtain ⟨H,_⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  obtain ⟨hLoc,K,hBudget⟩:=hB _ hu.abs H (fun _=>abs_nonneg _)
  exact ⟨hLoc,H,K,actual_maximal_jump_formula hn hα hu.abs (fun _=>abs_nonneg _) H hLoc K⟩

/-- The precise threshold for global integrable weak gradient on all
actual signed BV data. The failure branch needs no endpoint theorem.
The positive branch uses exactly the separately cited global BV bound. -/
theorem actual_R136_theorem_1_2_threshold_after_endpoint {n:ℕ} (hn:1≤n) (α:ℝ) (hα:0<α)
    (hEnd:PositiveApertureGlobalBV n α):
    (∃ C:ℝ,0<C ∧ ∀u:BVSpace (n+1)→ℝ,Integrable u volume→∀G:PolarGradient univ u,
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧
      ∃ F:BVSpace (n+1)→BVSpace (n+1),Integrable F volume ∧
        (∫ x,‖F x‖)≤C*(G.mass univ).toReal ∧
        ∀ (φ:BVSpace (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
          ∀v:BVSpace (n+1),-(∫ x,U x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v) ↔ 1≤α:=by
  constructor
  · rintro ⟨C,hC,hAll⟩
    by_contra! h
    obtain ⟨g,hg,hN,hBad⟩:=actual_aperture_lt_one_counterexample (n:=n) hα h
    obtain ⟨gi,⟨G⟩⟩:=hg
    obtain ⟨loc,F,hF,hBound,hIBP⟩:=hAll g gi G
    have hEq:(fun x=>|g x|)=g:=funext fun x=>abs_of_nonneg (hN x)
    rw [hEq] at loc hIBP
    exact hBad ⟨loc,F,hF,hIBP⟩
  · intro h1
    obtain ⟨C,hC,hB⟩:=hEnd
    refine ⟨C*(6*((n+1:ℕ):ℝ)),by positivity,?_⟩
    intro u hu G
    obtain ⟨H,hH⟩:=actualBV_absolute_polar_budget hu.locallyIntegrable G
    obtain ⟨hLoc,K,hBudget⟩:=hB _ hu.abs H (fun _=>abs_nonneg _)
    have hAC:=actualMax_mass_ac_of_variation_ae hn h1 hu.abs (fun _=>abs_nonneg _) H hLoc K
    obtain ⟨_,F,hF,hNorm,hIBP⟩:=actualW11_of_ac_polar hLoc K hAC
    refine ⟨hLoc,F,hF,?_,hIBP⟩
    have HBound:K.mass univ≤ENNReal.ofReal (C*(6*((n+1:ℕ):ℝ)))*G.mass univ:=by
      apply hBudget.trans
      rw [ENNReal.ofReal_mul hC.le,mul_assoc]
      exact mul_le_mul_left' hH _
    have hb:ENNReal.ofReal (C*(6*((n+1:ℕ):ℝ)))*G.mass univ≠⊤:=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
    have HH:=ENNReal.toReal_mono hb HBound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←hNorm] at HH
    exact HH

end
end R136
