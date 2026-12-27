import Caloric.ActualMarkovTests
import Caloric.ActualFullFutureIndependence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Data.Finset.Max

/-! Orthogonal invariance of the actual vector Wiener path. This source
uses radial heat transition densities and genuine deterministic Markov
independence, then a finite-time marginal induction and the continuous
path Borel structure; it does not assume joint Gaussian isotropy of the
exit law. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Filter Metric

def orthogonalPath {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (p : SpatialPath n) : SpatialPath n where
  toFun t := U (p t)
  continuous_toFun := U.continuous.comp p.continuous

@[simp] theorem orthogonalPath_apply {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (p : SpatialPath n) (t : ℝ≥0) : orthogonalPath U p t=U (p t) := rfl

theorem orthogonalPath_measurable {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n) :
    Measurable (orthogonalPath U) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact U.continuous.measurable.comp (ContinuousMap.measurable_eval t)

theorem isotropicHeat_map {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n) (t : ℝ) :
    Measure.map U ((volume : Measure (Spatial n)).withDensity
      (fun y=>ENNReal.ofReal (heatKernel y t))) =
      (volume : Measure (Spatial n)).withDensity (fun y=>ENNReal.ofReal (heatKernel y t)) := by
  let f : Spatial n→ℝ≥0∞ := fun y=>ENNReal.ofReal (heatKernel y t)
  have hf : Measurable f := (heatKernel_measurable.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hU := U.measurePreserving
  ext E hE
  rw [Measure.map_apply U.continuous.measurable hE,withDensity_apply _ (hE.preimage U.continuous.measurable),
    withDensity_apply _ hE]
  change (∫⁻ y in U ⁻¹' E,f y)=∫⁻ y in E,f y
  have he : (fun y=>f (U y))=f := by
    funext y
    simp [f,heatKernel,U.norm_map]
  rw [←hU.setLIntegral_comp_preimage hE hf,he]

theorem orthogonal_physicalIncrement_map {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (s : ℝ≥0) {u : ℝ≥0} (hu : 0<u) :
    Measure.map (fun p : SpatialPath n=>U (physicalIncrement s u p)) (wienerMeasure n)=
      Measure.map (physicalIncrement s u) (wienerMeasure n) := by
  change Measure.map (U ∘ physicalIncrement s u) (wienerMeasure n)=_
  rw [←Measure.map_map U.continuous.measurable (physicalIncrement_measurable s u)]
  change Measure.map U (Measure.map (fun p : SpatialPath n=>√(2:ℝ) • (p (s+u)-p s))
    (wienerMeasure n))=_
  rw [actual_increment_heatLaw (wienerLaw_actual n) s hu]
  change Measure.map U ((volume : Measure (Spatial n)).withDensity
    (fun y=>ENNReal.ofReal (heatKernel y (u:ℝ)))) =
      Measure.map (fun p : SpatialPath n=>√(2:ℝ) • (p (s+u)-p s)) (wienerMeasure n)
  rw [actual_increment_heatLaw (wienerLaw_actual n) s hu,isotropicHeat_map]

def physicalRestriction {n : ℕ} (I : Finset ℝ≥0) (p : SpatialPath n) :
    I→Spatial n := fun t=>√(2:ℝ) • p t.val

theorem physicalRestriction_measurable {n : ℕ} (I : Finset ℝ≥0) :
    Measurable (@physicalRestriction n I) := by
  apply measurable_pi_iff.mpr
  intro t
  exact (ContinuousMap.measurable_eval t.val).const_smul (√(2:ℝ))

def rotatedRestriction {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (I : Finset ℝ≥0) (p : SpatialPath n) : I→Spatial n :=
  fun t=>U (physicalRestriction I p t)

theorem rotatedRestriction_measurable {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (I : Finset ℝ≥0) : Measurable (rotatedRestriction U I) :=
  measurable_pi_iff.mpr (fun t=>U.continuous.measurable.comp
    ((measurable_pi_apply t).comp (physicalRestriction_measurable I)))

theorem physicalRestriction_indep_increment {n : ℕ} (I : Finset ℝ≥0) {s : ℝ≥0}
    (hs : ∀ t∈I,t≤s) (u : ℝ≥0) :
    IndepFun (physicalRestriction I) (physicalIncrement s u) (wienerMeasure n) := by
  let G (q : CoordinatePast n s) (t : I) : Spatial n :=
    √(2:ℝ) • spatialPastFromCoord q ⟨t.val,hs t.val t.property⟩
  have hG : Measurable G := measurable_pi_iff.mpr
    (fun t=>(past_eval_measurable ⟨t.val,hs t.val t.property⟩).const_smul (√(2:ℝ)))
  have he : G∘coordPast s=physicalRestriction I := by
    funext p t
    simp only [G,Function.comp_apply,spatialPastFromCoord_path,physicalRestriction]
  rw [←he]
  exact ((physicalIncrement_indep_past (wienerLaw_actual n) s u).symm).comp hG measurable_id

/-- A single actual physical evaluation has invariant distribution.
The zero time is handled using the almost-sure Brownian starting value. -/
theorem orthogonal_physicalEval_map {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (a : ℝ≥0) :
    Measure.map (fun p : SpatialPath n=>U (√(2:ℝ) • p a)) (wienerMeasure n)=
      Measure.map (fun p : SpatialPath n=>√(2:ℝ) • p a) (wienerMeasure n) := by
  by_cases ha : a=0
  · subst a
    apply Measure.map_congr
    filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
    simp [hp]
  · have h1 : (fun p : SpatialPath n=>U (physicalIncrement 0 a p))=ᵐ[wienerMeasure n]
        (fun p=>U (√(2:ℝ) • p a)) := by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      simp [physicalIncrement,hp]
    have h2 : (physicalIncrement 0 a : SpatialPath n→Spatial n)=ᵐ[wienerMeasure n]
        (fun p=>√(2:ℝ) • p a) := by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      simp [physicalIncrement,hp]
    rw [←Measure.map_congr h1,←Measure.map_congr h2]
    exact orthogonal_physicalIncrement_map U 0 (pos_iff_ne_zero.mpr ha)

/-- Finite-dimensional distribution invariance. The induction inserts
the largest deterministic time; all prior physical evaluations are
measurable functions of the genuine Brownian past, hence independent
of the new physical Gaussian increment. -/
theorem orthogonal_finite_restriction {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n)
    (J : Finset ℝ≥0) :
    Measure.map (rotatedRestriction U J) (wienerMeasure n)=
      Measure.map (physicalRestriction J) (wienerMeasure n) := by
  classical
  induction J using Finset.induction_on_max with
  | empty =>
      congr 1
      funext p t
      exact False.elim (Finset.notMem_empty _ t.property)
  | insert a I hmax ih =>
      by_cases hI : I.Nonempty
      · let s := I.max' hI
        have hsI : s∈I := Finset.max'_mem _ _
        have hsa : s<a := hmax s hsI
        let u := a-s
        have hu : 0<u := tsub_pos_of_lt hsa
        have hsu : s+u=a := add_tsub_cancel_of_le hsa.le
        let X := @physicalRestriction n I
        let Y := @physicalIncrement n s u
        let X' := rotatedRestriction U I
        let Y' := fun p : SpatialPath n=>U (Y p)
        have hX := physicalRestriction_measurable (n:=n) I
        have hY := physicalIncrement_measurable (n:=n) s u
        have hX' := rotatedRestriction_measurable U I
        have hY' : Measurable Y' := U.continuous.measurable.comp hY
        have hInd : IndepFun X Y (wienerMeasure n) :=
          physicalRestriction_indep_increment I (fun t ht=>Finset.le_max' I t ht) u
        let F (w : (I→Spatial n)×Spatial n) (t : (insert a I : Finset ℝ≥0)) : Spatial n :=
          if ht : t.val=a then w.1 ⟨s,hsI⟩+w.2
          else w.1 ⟨t.val,(Finset.mem_insert.mp t.property).resolve_left ht⟩
        have hF : Measurable F := by
          apply measurable_pi_iff.mpr
          intro t
          by_cases ht : t.val=a
          · simp only [F,dif_pos ht]
            change Measurable ((fun w:(I→Spatial n)×Spatial n=>w.1 ⟨s,hsI⟩)+Prod.snd)
            exact ((measurable_pi_apply (⟨s,hsI⟩:I)).comp measurable_fst).add measurable_snd
          · simpa [F,ht,Function.comp_def,Pi.add_apply] using ((measurable_pi_apply ⟨t.val,(Finset.mem_insert.mp t.property).resolve_left ht⟩).comp
              (measurable_fst : Measurable (Prod.fst : (I→Spatial n)×Spatial n→I→Spatial n)))
        have hcompose : physicalRestriction (insert a I)=
            fun p=>F (X p,Y p) := by
          funext p t
          by_cases ht:t.val=a
          · simp [F,ht,X,Y,physicalRestriction,physicalIncrement,hsu,smul_sub] <;> abel
          · simp [F,ht,X,physicalRestriction]
        have hcompose' : rotatedRestriction U (insert a I)=
            fun p=>F (X' p,Y' p) := by
          funext p t
          by_cases ht:t.val=a
          · simp [F,ht,X',Y',Y,rotatedRestriction,physicalRestriction,
              physicalIncrement,hsu,smul_sub,←map_add] <;> congr 1 <;> abel
          · simp [F,ht,X',rotatedRestriction,physicalRestriction]
        have hInd' : IndepFun X' Y' (wienerMeasure n) := by
          let A (q : I→Spatial n) : I→Spatial n := fun t=>U (q t)
          have hA : Measurable A := measurable_pi_iff.mpr
            (fun t=>U.continuous.measurable.comp (measurable_pi_apply t))
          exact hInd.comp hA U.continuous.measurable
        rw [hcompose,hcompose']
        change Measure.map (F ∘ fun p=> (X' p,Y' p)) (wienerMeasure n)=
          Measure.map (F ∘ fun p=> (X p,Y p)) (wienerMeasure n)
        rw [←Measure.map_map hF (hX.prodMk hY),
          ←Measure.map_map hF (hX'.prodMk hY'),
          hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
          hInd'.map_prod_eq_prod_map_map hX'.aemeasurable hY'.aemeasurable]
        rw [show Measure.map X' (wienerMeasure n)=Measure.map X (wienerMeasure n) from ih,
          show Measure.map Y' (wienerMeasure n)=Measure.map Y (wienerMeasure n) from
            orthogonal_physicalIncrement_map U s hu]
      · have he : I=∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        subst I
        let A (x : Spatial n) (t : (insert a ∅ : Finset ℝ≥0)) := x
        have hA : Measurable A := measurable_pi_iff.mpr (fun _=>measurable_id)
        have hcomp : physicalRestriction (insert a ∅)=
            A∘(fun p : SpatialPath n=>√(2:ℝ) • p a) := by
          funext p t
          have ht : t.val=a := by simpa using t.property
          simp [A,physicalRestriction,ht]
        have hcomp' : rotatedRestriction U (insert a ∅)=
            A∘(fun p : SpatialPath n=>U (√(2:ℝ) • p a)) := by
          funext p t
          have ht : t.val=a := by simpa using t.property
          simp [A,rotatedRestriction,physicalRestriction,ht]
        have hEv : Measurable (fun p:SpatialPath n=>√(2:ℝ) • p a) := by
          change Measurable (√(2:ℝ) • (fun p:SpatialPath n=>p a))
          exact (ContinuousMap.measurable_eval a).const_smul _
        have hEv' : Measurable (fun p:SpatialPath n=>U (√(2:ℝ) • p a)) :=
          U.continuous.measurable.comp hEv
        rw [hcomp,hcomp',←Measure.map_map hA hEv',←Measure.map_map hA hEv,
          orthogonal_physicalEval_map]


abbrev RawSpatialPath (n : ℕ) := ℝ≥0→Spatial n

theorem spatialPath_comap_raw_coe {n : ℕ} :
    (inferInstance : MeasurableSpace (RawSpatialPath n)).comap
      (fun p : SpatialPath n=>fun t=>p t)=
      (inferInstance : MeasurableSpace (SpatialPath n)) := by
  apply le_antisymm
  · exact (measurable_pi_iff.mpr (fun t=>ContinuousMap.measurable_eval t)).comap_le
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    have h := (measurable_pi_apply (X:=fun _ : ℝ≥0=>Spatial n) t).comap_le
    simpa only [MeasurableSpace.comap_comp,Function.comp_def] using
      (MeasurableSpace.comap_mono (g:=fun p : SpatialPath n=>fun t=>p t) h)

theorem spatialPath_measure_ext_raw {n : ℕ} {μ ν : Measure (SpatialPath n)}
    (h : Measure.map (fun p : SpatialPath n=>fun t=>p t) μ=
      Measure.map (fun p : SpatialPath n=>fun t=>p t) ν) : μ=ν := by
  ext S hS
  have hs : MeasurableSet[(inferInstance : MeasurableSpace (RawSpatialPath n)).comap
      (fun p : SpatialPath n=>fun t=>p t)] S := by rwa [spatialPath_comap_raw_coe]
  obtain ⟨T,hT,rfl⟩ := hs
  have hm : Measurable (fun p : SpatialPath n=>fun t=>p t) :=
    measurable_pi_iff.mpr ContinuousMap.measurable_eval
  have h' := congrArg (fun m : Measure (RawSpatialPath n)=>m T) h
  rwa [Measure.map_apply hm hT,Measure.map_apply hm hT] at h'

theorem orthogonal_raw_finite_restriction {n : ℕ}
    (U : Spatial n≃ₗᵢ[ℝ] Spatial n) (I : Finset ℝ≥0) :
    Measure.map (fun p : SpatialPath n=>I.restrict (fun t=>orthogonalPath U p t))
      (wienerMeasure n) =
      Measure.map (fun p : SpatialPath n=>I.restrict (fun t=>p t)) (wienerMeasure n) := by
  let F (q : I→Spatial n) (t : I) := (√(2:ℝ))⁻¹ • q t
  have hF : Measurable F := by
    apply measurable_pi_iff.mpr
    intro t
    exact (measurable_pi_apply t).const_smul ((√(2:ℝ))⁻¹)
  have hnz : √(2:ℝ)≠0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h1 : F∘physicalRestriction I=(fun p : SpatialPath n=>I.restrict (fun t=>p t)) := by
    funext p t
    simp [F,physicalRestriction,Finset.restrict,smul_smul,hnz]
  have h2 : F∘rotatedRestriction U I=
      (fun p : SpatialPath n=>I.restrict (fun t=>orthogonalPath U p t)) := by
    funext p t
    simp [F,rotatedRestriction,physicalRestriction,Finset.restrict,map_smul,smul_smul,hnz]
  rw [←h1,←h2,←Measure.map_map hF (physicalRestriction_measurable I),
    ←Measure.map_map hF (rotatedRestriction_measurable U I),orthogonal_finite_restriction]

/-- Canonical, whole continuous path measure invariance, derived from
the actual finite restrictions. This is the symmetry needed for the
centered disk's harmonic measure, not a hypothesis on its exit law. -/
theorem wienerMeasure_orthogonal {n : ℕ} (U : Spatial n≃ₗᵢ[ℝ] Spatial n) :
    Measure.map (orthogonalPath U) (wienerMeasure n)=wienerMeasure n := by
  let F (p : SpatialPath n) : RawSpatialPath n := fun t=>p t
  have hF : Measurable F := measurable_pi_iff.mpr ContinuousMap.measurable_eval
  let P : Measure (RawSpatialPath n) := Measure.map F (wienerMeasure n)
  let Q : Measure (RawSpatialPath n) := Measure.map F
    (Measure.map (orthogonalPath U) (wienerMeasure n))
  let family (I : Finset ℝ≥0) : Measure (I→Spatial n) :=
    Measure.map (fun p : SpatialPath n=>I.restrict (fun t=>p t)) (wienerMeasure n)
  letI (I : Finset ℝ≥0) : IsFiniteMeasure (family I) := by
    unfold family
    infer_instance
  have hProjP : IsProjectiveLimit P family := by
    intro I
    have hI : Measurable (I.restrict : RawSpatialPath n→(I→Spatial n)) :=
      measurable_pi_iff.mpr (fun i=>measurable_pi_apply (i:ℝ≥0))
    unfold P family
    rw [Measure.map_map hI hF]
    rfl
  have hProjQ : IsProjectiveLimit Q family := by
    intro I
    have hI : Measurable (I.restrict : RawSpatialPath n→(I→Spatial n)) :=
      measurable_pi_iff.mpr (fun i=>measurable_pi_apply (i:ℝ≥0))
    unfold Q family
    rw [Measure.map_map hI hF,Measure.map_map (hI.comp hF) (orthogonalPath_measurable U)]
    exact orthogonal_raw_finite_restriction U I
  apply spatialPath_measure_ext_raw
  exact hProjQ.unique hProjP

#print axioms isotropicHeat_map
#print axioms orthogonal_finite_restriction
#print axioms wienerMeasure_orthogonal

end Caloric.Actual
