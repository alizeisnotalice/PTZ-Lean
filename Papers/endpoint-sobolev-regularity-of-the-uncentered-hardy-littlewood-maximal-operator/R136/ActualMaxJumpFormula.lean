import R136.ActualMaxJumpAE
import R136.BVActualW11
import R136.ActualR136TheoremOne
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Exact positive weight on the genuine approximate jump set, using
the actual approximate upper limit rather than an abstract trace. -/
def maximalJumpWeight {n:ℕ} (α:ℝ) (g:BVSpace (n+1)→ℝ):BVSpace (n+1)→ℝ≥0∞:=
  fun x=>ENNReal.ofReal (max ((actualApproxUpperRep g x).toReal-actualMaxReal α g x) 0)

/-- Theorem 1.2's vector measure formula whenever the actual output
has its finite BV certificate: the separate endpoint paper supplies
the latter. The normalized H^(d-1) jump weight and the polar orientation
are both actual, and yield every component on every measurable set. -/
theorem actual_maximal_jump_formula_measurable {n:ℕ} (hn:1≤n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀ y,0≤g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let U:=actualMaxReal α g
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let U:=actualMaxReal α g
  let σ:=K.mass.singularPart volume
  let surf:=surfaceMeasure n
  let ν:=(surf.restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
  have hUm:Measurable U:=actualMaxReal_measurable hα.le g
  have hUN:∀y,0≤U y:=fun _=>ENNReal.toReal_nonneg
  have hJU:MeasurableSet (actualJumpCore U):=(strongContinuityLocus_local_measurable hUloc).compl
  have hJG:MeasurableSet (actualJumpCore g):=(strongContinuityLocus_local_measurable hg.locallyIntegrable).compl
  have hCant:=actual_maximal_no_Cantor hα hg hN G hUloc K
  have hCore:=actualSingular_mass_of_noCantor hn hUm hUloc hUN K hCant
  have hJump:=actual_jump_measure_exact hn hUm hUloc hUN K
  have hAE:=actualMax_jump_ae hn hα hm hg hN G hUloc K
  have hCoreEq:σ=(surf.restrict (actualJumpCore U)).withDensity (BVJumpHeight K.mass):=hCore.trans hJump
  have hAeJ:(actualJumpSet g) =ᵐ[surf] (actualJumpCore g):=
    (surfaceMeasure_ac_hausdorff n).ae_le (actualJumpSet_eq_continuity_complement_ae hn hm hg.locallyIntegrable hN G)
  have hνJ:ν=(surf.restrict (actualJumpCore g)).withDensity (maximalJumpWeight α g):=by
    unfold ν
    rw [Measure.restrict_congr_set hAeJ]
  have hMeasures:σ=ν:=by
    rw [hCoreEq,hνJ,←withDensity_indicator hJU,←withDensity_indicator hJG]
    apply withDensity_congr_ae
    filter_upwards [hAE] with x hx
    exact hx.1
  refine ⟨hMeasures,?_⟩
  have hσSurf:σ≪surf:=by
    rw [hCoreEq]
    exact (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hσJ:∀ᵐ x ∂σ,x∈actualJumpCore U:=by
    change ∀ᵐ x ∂(K.mass.singularPart volume),x∈actualJumpCore U
    rw [hCore]
    exact ae_restrict_mem hJU
  have hEq:∀ᵐ x ∂σ,K.polar x=G.polar x:=by
    filter_upwards [hσSurf.ae_le hAE,hσJ] with x hx hy
    exact hx.2 hy
  intro v S
  change (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂σ)=∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν
  rw [←hMeasures]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with x hx
  rw [hx]

lemma actualApproxUpperRep_ae_eq {d:ℕ} {u w:BVSpace d→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace d))]w):actualApproxUpperRep u=actualApproxUpperRep w:=by
  funext x
  unfold actualApproxUpperRep
  congr 1
  ext z
  constructor
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.fun_comp (fun y:ℝ=>if t<y then 1 else 0)) ht⟩
  · rintro ⟨t,rfl,ht⟩
    exact ⟨t,rfl,strongApproxValue_ae_congr (h.symm.fun_comp (fun y:ℝ=>if t<y then 1 else 0)) ht⟩

lemma actualJumpSet_ae_eq {n:ℕ} {u w:BVSpace (n+1)→ℝ}
    (h:u=ᵐ[(volume:Measure (BVSpace (n+1)))]w):actualJumpSet u=actualJumpSet w:=by
  have he(a b:ℝ)(x e:BVSpace (n+1))(r:ℝ):
      posBallAvg (stepError u a b x e) x r=posBallAvg (stepError w a b x e) x r:=by
    unfold posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with y hy
    simp [stepError,hy]
  ext x
  constructor <;> rintro ⟨a,b,e,he',hab,hE⟩ <;> refine ⟨a,b,e,he',hab,?_⟩
  · exact hE.congr (he a b x e)
  · exact hE.congr (fun r=>(he a b x e r).symm)

/-- Full nonnegative integrable input scope, with arbitrary a.e.
representatives. Only the genuinely separate global output BV
existence is a hypothesis here. -/
theorem actual_maximal_jump_formula {n:ℕ} (hn:1≤n) {α:ℝ} (hα:0<α)
    {g:BVSpace (n+1)→ℝ}(hg:Integrable g volume)(hN:∀ y,0≤g y)
    (G:PolarGradient univ g)(hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (K:PolarGradient univ (actualMaxReal α g)):
    let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
    K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (G.polar x) v ∂ν):=by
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
  have hJ:=actualJumpSet_ae_eq he
  have hApprox:=actualApproxUpperRep_ae_eq he
  have hw:maximalJumpWeight α g=maximalJumpWeight α g':=by unfold maximalJumpWeight;rw [hApprox,hU]
  have H:=actual_maximal_jump_formula_measurable hn hα hm' hi' (fun _=>abs_nonneg _)
    (polarGradient_ae_congr G he) (hU ▸ hUloc)
    (polarGradient_ae_congr K (Eventually.of_forall fun x=>congrFun hU x))
  dsimp [polarGradient_ae_congr] at H
  rw [hJ,hw]
  exact H

end
end R136
