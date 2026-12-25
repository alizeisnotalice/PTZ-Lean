import R17.ActualEndpoint
import R136.ActualMaxJumpFormula
import R136.BVAbsoluteValueBudget
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000

/-- Genuine sharper full-ball singular bound obtained from the actual
normalized Hausdorff jump identity of R136. At every actual jump step
the maximal value is at least its low trace, hence its surviving jump
is never higher than the input jump. Only full radii for Euclidean
balls are covered here, not arbitrary restricted bands or kernels. -/
theorem actual_ball_singular_domination_measurable {n:ℕ}(hn:1≤n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀y,0≤g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass.singularPart volume≤G.mass.singularPart volume:=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let J:=actualJumpCore g
  let surf:=surfaceMeasure n
  have hJm:MeasurableSet J:=(strongContinuityLocus_local_measurable hg.locallyIntegrable).compl
  have hJv:volume J=0:=actualJumpCore_volume_null hn hm hg.locallyIntegrable hN G
  have hJAe:(actualJumpSet g) =ᵐ[surf] J:=
    (surfaceMeasure_ac_hausdorff n).ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G)
  have hU:= (actual_maximal_jump_formula hn hα hg hN G hUloc K).1
  have hG:=actual_jump_measure_exact hn hm hg.locallyIntegrable hN G
  have hWeights: (maximalJumpWeight α g)≤ᵐ[surf.restrict J] BVJumpHeight G.mass:=by
    have hSAC:(surf.restrict J)≪(μH[(n:ℝ)]:Measure (X (n+1))):=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans (surfaceMeasure_ac_hausdorff n)
    filter_upwards [ae_restrict_mem (μ:=surf) hJm,
      hSAC.ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G),
      hSAC.ae_le (actualBV_jump_polar_density_hausdorff_ae hn hm hg.locallyIntegrable G)] with x hx hxJ hD
    have hJump:x∈actualJumpSet g:=Eq.mpr hxJ hx
    obtain ⟨a,b,e,he,hab,hE⟩:=hJump
    have ha:=step_trace_nonneg hm hN x e he hab.le hE
    have hFin:posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
      step_model_finite_value hα.le ha hab.le hm hg hN x e hE
    have hLow:ENNReal.ofReal a≤posMax α (fun y=>ENNReal.ofReal (g y)) x:=
      (le_add_of_nonneg_right (zero_le _)).trans (step_model_contact_lower hα.le ha hab.le hm hN x e he hE)
    have hUlow:a≤actualMaxReal α g x:=by
      have H:ENNReal.ofReal a≤ENNReal.ofReal (actualMaxReal α g x):=by
        unfold actualMaxReal
        rw [ENNReal.ofReal_toReal hFin]
        exact hLow
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H
    have hTrace:=actualApproxUpper_eq_step_upper hm x e he hab.le hE
    have H:=hD a b e he hab hE
    have hHeight:=BVJumpHeight_eq_of_density G.mass x (sub_nonneg.mpr hab.le) H.2
    unfold maximalJumpWeight
    rw [hTrace,EReal.toReal_coe,hHeight]
    apply ENNReal.ofReal_le_ofReal
    exact max_le (by linarith) (sub_nonneg.mpr hab.le)
  have hRestr:G.mass.restrict J≤G.mass.singularPart volume:=by
    have hAC:actualACMass G.mass J=0:=actualACMass_ac G.mass hJv
    have he:=G.mass.rnDeriv_add_singularPart volume
    change actualACMass G.mass+G.mass.singularPart volume=G.mass at he
    calc
      _=(actualACMass G.mass+G.mass.singularPart volume).restrict J:=congrArg (fun ρ:Measure (X (n+1))=>ρ.restrict J) he.symm
      _=(G.mass.singularPart volume).restrict J:=by rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hAC,zero_add]
      _≤_:=Measure.restrict_le_self
  calc
    _=((surf.restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)):=hU
    _=(surf.restrict J).withDensity (maximalJumpWeight α g):=congrArg (fun ρ=>ρ.withDensity (maximalJumpWeight α g)) (Measure.restrict_congr_set hJAe)
    _≤(surf.restrict J).withDensity (BVJumpHeight G.mass):=withDensity_mono hWeights
    _=G.mass.restrict J:=hG.symm
    _≤_:=hRestr

/-- Removes measurable representative restriction while retaining all
actual full-ball positive-aperture quantifiers. -/
theorem actual_ball_singular_domination {n:ℕ}(hn:1≤n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass.singularPart volume≤G.mass.singularPart volume:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (X (n+1)))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have h:=posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:actualMaxReal α g=actualMaxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun h x)
  exact actual_ball_singular_domination_measurable hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))

/-- Actual full-ball maximal derivative is absolutely continuous if
the genuine nonnegative input derivative is absolutely continuous. -/
theorem actual_ball_output_ac {n:ℕ}(hn:1≤n){α:ℝ}(hα:0<α)
    {g:X (n+1)→ℝ}(hg:Integrable g volume)(hN:∀y,0≤g y)
    (G:PolarGradient univ g)(hG:G.mass≪volume)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    K.mass≪volume:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  have HS:=actual_ball_singular_domination hn hα hg hN G hUloc K
  have hS:G.mass.singularPart volume=0:=Measure.singularPart_eq_zero_of_ac hG
  rw [hS] at HS
  have he:K.mass.singularPart volume=0:=le_antisymm HS bot_le
  have hDec:=K.mass.rnDeriv_add_singularPart volume
  rw [he,add_zero] at hDec
  rw [←hDec]
  exact withDensity_absolutelyContinuous _ _

/-- True finite signed/input BV bound with additional preservation
of absolute continuity. Uniform over every compact positive aperture
range; no assumed weak Sobolev chain rule for the absolute value. -/
theorem actual_ball_BV_with_ac (n:ℕ)(hn:1≤n)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀u:X (n+1)→ℝ,Integrable u volume→
      ∀G:PolarGradient univ u,
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧ ∃ K:PolarGradient univ U,
        K.mass univ≤ENNReal.ofReal C*G.mass univ ∧ (G.mass≪volume→K.mass≪volume):=by
  obtain ⟨C,hC,H⟩:=actual_positive_aperture_BV (n+1) (by omega) a A ha hA
  refine ⟨C*(6*((n+1:ℕ):ℝ)),by positivity,?_⟩
  intro α hαa hαA u hu G
  obtain ⟨G',hG'⟩:=actualBV_absolute_polar_budget hu.locallyIntegrable G
  obtain ⟨hLoc,K,hK⟩:=H α hαa hαA _ hu.abs G' (fun _=>abs_nonneg _)
  refine ⟨hLoc,K,?_,?_⟩
  · exact hK.trans (by rw [ENNReal.ofReal_mul hC.le,mul_assoc];exact mul_le_mul_left' hG' _)
  · intro hAC
    obtain ⟨G'',hG''⟩:=actualBV_absolute_polar hu.locallyIntegrable G
    have he:=polarGradient_mass_unique G' G''
    have hAC':G'.mass≪volume:=by rw [he];exact hG''.trans hAC
    exact actual_ball_output_ac hn (ha.trans_le hαa) hu.abs (fun _=>abs_nonneg _) G' hAC' hLoc K

/-- Actual integration-by-parts W11 input certifies an absolutely
continuous polar derivative with total variation exactly its gradient
L¹ norm. -/
lemma actual_W11_input_polar {d:ℕ}{u:X d→ℝ}(F:X d→X d)(hFi:Integrable F volume)
    (hIBP:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀v:X d,-(∫x,u x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (F x) v):
    ∃ G:PolarGradient univ u,G.mass≪volume∧(G.mass univ).toReal=∫x,‖F x‖:=by
  let V:=hFi.1.mk F
  have hVm:Measurable V:=hFi.1.stronglyMeasurable_mk.measurable
  have he:F=ᵐ[(volume:Measure (X d))]V:=hFi.1.ae_eq_mk
  have hVi:Integrable V volume:=hFi.congr he
  let G:=densityPolar volume V hVm hVi (fun φ hφ hK v=>by
    rw [hIBP φ hφ hK v]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx])
  refine ⟨G,withDensity_absolutelyContinuous _ _,?_⟩
  change (vectorDensity volume V univ).toReal=_
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hVi.norm (Eventually.of_forall fun _=>norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- Original R17 Theorem 1.1 W11 endpoint part: all d≥2, compact
positive aperture ranges, real signed integrable input and actual
integrable weak gradient. The output is actually locally W11 with
global integrable gradient and uniform exact-form L¹ bound. -/
theorem actual_ball_W11_endpoint (n:ℕ)(hn:1≤n)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃ C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀u:X (n+1)→ℝ,Integrable u volume→
      ∀F:X (n+1)→X (n+1),Integrable F volume→
      (∀(φ:X (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
        ∀v:X (n+1),-(∫x,u x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (F x) v)→
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧ ∃ H:X (n+1)→X (n+1),Integrable H volume ∧
        (∫x,‖H x‖)≤C*(∫x,‖F x‖) ∧
        (∀(φ:X (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
          ∀v:X (n+1),-(∫x,U x*fderiv ℝ φ x v)=∫x,φ x*@inner ℝ _ _ (H x) v):=by
  obtain ⟨C,hC,H⟩:=actual_ball_BV_with_ac n hn a A ha hA
  refine ⟨C,hC,?_⟩
  intro α ha' hA' u hu F hFi hIBP
  obtain ⟨G,hG,hNorm⟩:=actual_W11_input_polar F hFi hIBP
  obtain ⟨hLoc,K,hK,hKAC⟩:=H α ha' hA' u hu G
  obtain ⟨_,V,hVi,hVnorm,hVibp⟩:=actualW11_of_ac_polar hLoc K (hKAC hG)
  refine ⟨hLoc,V,hVi,?_,hVibp⟩
  have ht:ENNReal.ofReal C*G.mass univ≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top G.finite.ne
  have HH:=ENNReal.toReal_mono ht hK
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le,hNorm,←hVnorm] at HH

end
end R17
