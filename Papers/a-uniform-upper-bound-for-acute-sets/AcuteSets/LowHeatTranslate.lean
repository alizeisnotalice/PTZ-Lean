import AcuteSets.ExteriorGainBound

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {S : Finset (Point (n+1))}

theorem mass_filter_eq_sum' (U : Finset (Edge n)) (p : Edge n→Prop) [DecidablePred p] :
    matchingMassE (U.filter p)=∑ e∈U,(if p e then massWeightE n else 0) := by
  rw [matchingMassE_count,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem matchingMassE_sum_subset {E U : Finset (Edge n)} (hEU : E⊆U) :
    matchingMassE E=∑ e∈U,(if e∈E then massWeightE n else 0) := by
  have he : U.filter (fun e=>e∈E)=E := by ext e;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hEU h,h⟩⟩
  rw [←mass_filter_eq_sum',he]

theorem lowCandidates_subset (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (x' : Point (n+1)) (h : ℝ) :
    lowCandidates W lam S x' h⊆S.product S := Finset.filter_subset _ _

theorem survivalPairs_subset (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (x' z : Point (n+1)) (h : ℝ) :
    survivalPairs W lam S x' z h⊆S.product S := (Finset.filter_subset _ _).trans (lowCandidates_subset W lam x' h)

theorem lowArrows_subset (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (x : Point (n+1)) (h : ℝ) :
    lowArrows W lam S x h⊆S.product S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

theorem lowArrows_mem_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h : ℝ) (e : Edge n) :
    MeasurableSet {x : Point (n+1) | e∈lowArrows W lam S x h} := by
  have he : {x : Point (n+1) | e∈lowArrows W lam S x h}=
      {x | HasArrow W lam S x e.1 e.2}∩{x | edgeHeight W lam S x e≤h} := by
    ext x; simp [lowArrows,mem_arrows_iff]
  rw [he]
  exact (arrow_pred_measurable W lam e.1 e.2).inter (measurableSet_le (heatEdgeHeight_continuous W lam S e).measurable measurable_const)

theorem lowCandidates_mem_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h : ℝ) (e : Edge n) :
    MeasurableSet {x' : Point (n+1) | e∈lowCandidates W lam S x' h} := by
  let w := secondMap W lam (e.2-e.1)
  by_cases he : e∈S.product S
  · have hs : {x' : Point (n+1) | e∈lowCandidates W lam S x' h}=
        (fun x'=>x'+w) ⁻¹' ((secondBody W lam S)ᶜ∩{x | edgeHeight W lam S x e≤h}) := by
      ext x'; simp [lowCandidates,(Finset.mem_product.mp he).1,(Finset.mem_product.mp he).2,w]
    rw [hs]
    exact ((secondBody_compact W lam (S:=S)).measurableSet.compl.inter
      (measurableSet_le (heatEdgeHeight_continuous W lam S e).measurable measurable_const)).preimage (continuous_id.add continuous_const).measurable
  · have hs : {x' : Point (n+1) | e∈lowCandidates W lam S x' h}=∅ := by
      ext x'; change (e∈lowCandidates W lam S x' h)↔False
      exact ⟨fun hx=>he ((Finset.mem_filter.mp hx).1),False.elim⟩
    rw [hs];exact MeasurableSet.empty

theorem survival_mem_joint_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h t : ℝ) (e : Edge n) :
    MeasurableSet {p : Point (n+1)×Point (n+1) | e∈survivalPairs W lam S p.1 (p.1+t • p.2) h} := by
  let w := secondMap W lam (e.2-e.1)
  have hs : {p : Point (n+1)×Point (n+1) | e∈survivalPairs W lam S p.1 (p.1+t • p.2) h}=
      (Prod.fst ⁻¹' {x' | e∈lowCandidates W lam S x' h})∩
      ((fun p : Point (n+1)×Point (n+1)=>p.1+t • p.2+w) ⁻¹' interior (secondBody W lam S)) := by
    ext p;simp [survivalPairs,w]
  rw [hs]
  exact ((lowCandidates_mem_measurable W lam h e).preimage measurable_fst).inter
    (isOpen_interior.measurableSet.preimage ((continuous_fst.add (continuous_const.smul continuous_snd)).add continuous_const).measurable)

theorem survivalMassE_joint_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h t : ℝ) :
    Measurable (fun p : Point (n+1)×Point (n+1)=>matchingMassE (reversedSurvival W lam S p.1 (p.1+t • p.2) h)) := by
  have he (p : Point (n+1)×Point (n+1)) :
      matchingMassE (reversedSurvival W lam S p.1 (p.1+t • p.2) h)=
      ∑ e∈S.product S,if e∈survivalPairs W lam S p.1 (p.1+t • p.2) h then massWeightE n else 0 := by
    rw [matchingMassE_count,reversedSurvival_card,←matchingMassE_count]
    exact matchingMassE_sum_subset (survivalPairs_subset W lam p.1 (p.1+t • p.2) h)
  have heq : (fun p : Point (n+1)×Point (n+1)=>matchingMassE (reversedSurvival W lam S p.1 (p.1+t • p.2) h))=_
    := funext he
  rw [heq]
  exact Finset.measurable_sum _ (fun (e : Edge n) _=>measurable_const.piecewise (survival_mem_joint_measurable W lam h t e) measurable_const)

def survivalExpectationE (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (t h : ℝ) (x' : Point (n+1)) : ℝ≥0∞ :=
  ∫⁻ G,matchingMassE (reversedSurvival W lam S x' (x'+t • G) h) ∂standardGaussian (n+1)

theorem survivalExpectationE_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam t h : ℝ) :
    Measurable (survivalExpectationE W lam S t h) :=
  (survivalMassE_joint_measurable W lam h t).lintegral_prod_right' (ν:=standardGaussian (n+1))

/-- Positive Gaussian hitting ignores the compact convex body's null
frontier for every actual starting point. -/
theorem hitE_eq_interior_probability {C : Set (Point (n+1))} (hC : IsCompact C) (hconv : Convex ℝ C)
    (x : Point (n+1)) {t : ℝ} (ht : 0<t) :
    hitE C t x=standardGaussian (n+1) ((fun g=>x+t • g) ⁻¹' interior C) := by
  have hf := hconv.addHaar_frontier (volume : Measure (Point (n+1)))
  rw [frontier,hC.isClosed.closure_eq] at hf
  have hnull := gaussian_hit_null hf x ht
  have he : (fun g : Point (n+1)=>x+t • g) ⁻¹' C=ᵐ[standardGaussian (n+1)]
      (fun g=>x+t • g) ⁻¹' interior C := by
    apply ae_eq_set.mpr
    constructor
    · exact hnull
    · rw [diff_eq_empty.mpr (preimage_mono interior_subset),measure_empty]
  rw [hitE,hitProbability,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),measure_congr he]

/-- One low pair is translated from its original exterior point to its
literal common interior endpoint. -/
theorem lowPair_translation (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h t : ℝ) (e : Edge n) :
    (∫⁻ x in (secondBody W lam S)ᶜ, if e∈lowArrows W lam S x h then hitE (secondBody W lam S) t x else 0)=
      ∫⁻ x' in interior (secondBody W lam S), if e∈lowCandidates W lam S x' h then hitE (secondBody W lam S) t (x'+secondMap W lam (e.2-e.1)) else 0 := by
  let C := secondBody W lam S
  let a := secondMap W lam (e.2-e.1)
  let A := {x : Point (n+1) | e∈lowArrows W lam S x h}
  let B := {x' : Point (n+1) | e∈lowCandidates W lam S x' h}
  have hA := lowArrows_mem_measurable W lam h (S:=S) e
  have hB := lowCandidates_mem_measurable W lam h (S:=S) e
  have heA : (fun x=>if e∈lowArrows W lam S x h then hitE C t x else 0)=A.indicator (hitE C t) := by
    funext x;by_cases hx : e∈lowArrows W lam S x h
    · rw [if_pos hx,indicator_of_mem (show x∈A from hx)]
    · rw [if_neg hx,indicator_of_notMem (show x∉A from hx)]
  have heB : (fun x'=>if e∈lowCandidates W lam S x' h then hitE C t (x'+a) else 0)=B.indicator (fun x'=>hitE C t (x'+a)) := by
    funext x';by_cases hx : e∈lowCandidates W lam S x' h
    · rw [if_pos hx,indicator_of_mem (show x'∈B from hx)]
    · rw [if_neg hx,indicator_of_notMem (show x'∉B from hx)]
  change (∫⁻ x in Cᶜ,if e∈lowArrows W lam S x h then hitE C t x else 0)=∫⁻ x' in interior C,if e∈lowCandidates W lam S x' h then hitE C t (x'+a) else 0
  rw [show (fun x=>if e∈lowArrows W lam S x h then hitE C t x else 0)=_ from heA,show (fun x'=>if e∈lowCandidates W lam S x' h then hitE C t (x'+a) else 0)=_ from heB]
  rw [lintegral_indicator hA,Measure.restrict_restrict hA,lintegral_indicator hB,Measure.restrict_restrict hB]
  have hpres := measurePreserving_add_right (volume : Measure (Point (n+1))) a
  have hpre : (fun x' : Point (n+1)=>x'+a) ⁻¹' (A∩Cᶜ)=B∩interior C := by
    ext x'
    change (e∈lowArrows W lam S (x'+a) h ∧ x'+a∉C)↔
      (e∈lowCandidates W lam S x' h ∧ x'∈interior C)
    rw [lowArrows,Finset.mem_filter,mem_arrows_iff,lowCandidates,Finset.mem_filter]
    rw [show e∈S.product S↔e.1∈S ∧ e.2∈S from Finset.mem_product]
    change ((e.1∈S ∧ e.2∈S ∧ x'+a-a∈interior C) ∧ edgeHeight W lam S (x'+a) e≤h) ∧ x'+a∉C↔_
    rw [add_sub_cancel_right]
    tauto
  rw [←hpres.setLIntegral_comp_preimage (hA.inter ((secondBody_compact W lam (S:=S)).measurableSet.compl)) (hitE_measurable (secondBody_compact W lam (S:=S)).measurableSet t),hpre]

/-- One actual low candidate's entry probability equals its survival
event under the common Gaussian, using the literal null frontier. -/
theorem lowPair_survival_probability (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam h : ℝ) (e : Edge n)
    (x' : Point (n+1)) {t : ℝ} (ht : 0<t) :
    (if e∈lowCandidates W lam S x' h then hitE (secondBody W lam S) t (x'+secondMap W lam (e.2-e.1)) else 0)=
      ∫⁻ G,if e∈survivalPairs W lam S x' (x'+t • G) h then (1:ℝ≥0∞) else 0 ∂standardGaussian (n+1) := by
  let C := secondBody W lam S
  let a := secondMap W lam (e.2-e.1)
  by_cases he : e∈lowCandidates W lam S x' h
  · rw [if_pos he,hitE_eq_interior_probability (secondBody_compact W lam) (secondBody_convex W lam) _ ht]
    let A := (fun g : Point (n+1)=>x'+a+t • g) ⁻¹' interior C
    have hA : MeasurableSet A := isOpen_interior.measurableSet.preimage ((continuous_const.add (continuous_const.smul continuous_id))).measurable
    have hfun : (fun G : Point (n+1)=>if e∈survivalPairs W lam S x' (x'+t • G) h then (1:ℝ≥0∞) else 0)=A.indicator (fun _=>1) := by
      funext G
      have he' : e∈survivalPairs W lam S x' (x'+t • G) h↔G∈A := by
        rw [survivalPairs,Finset.mem_filter,and_iff_right he]
        change x'+t • G+a∈interior C↔x'+a+t • G∈interior C
        rw [show x'+t • G+a=x'+a+t • G by module]
      by_cases hG : G∈A
      · rw [if_pos (he'.mpr hG),indicator_of_mem hG]
      · rw [if_neg (fun h=>hG (he'.mp h)),indicator_of_notMem hG]
    rw [hfun,lintegral_indicator hA,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]
  · rw [if_neg he]
    have hf (G : Point (n+1)) : (if e∈survivalPairs W lam S x' (x'+t • G) h then (1:ℝ≥0∞) else 0)=0 :=
      if_neg (fun h=>he ((Finset.mem_filter.mp h).1))
    simp_rw [hf];rw [lintegral_zero]

end AcuteSets
