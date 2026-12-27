import Caloric.ActualStaticPhaseRow

/-! Full genuine chronological output, restricted to a closed output
cell by a nonnegative Borel test. Since injection is genuinely opened,
every contribution in the closed cell started before the fixed restart
time. The exact elapsed-time substitution is measure preserving. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

def fullGroupHitTest (Ω:Set (SpaceTime 1))(U:Set (Spatial 1))(s:ℝ)(x:Spatial 1)
    (g:ℝ→ℝ≥0∞)(p:SpatialPath 1):ℝ≥0∞:= by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  exact if τ≠⊤∧(exitPoint .forward Ω (x,timeMake s) p).1∈U then g (s+τ.toReal) else 0

lemma fullGroupHitTest_joint_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)
    {U:Set (Spatial 1)}(hU:MeasurableSet U){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    Measurable (fun w:UnitInputState×SpatialPath 1=>fullGroupHitTest Ω U w.1.1 w.1.2 g w.2) := by
  classical
  let Z (w:UnitInputState×SpatialPath 1):SpaceTime 1×SpatialPath 1:=((w.1.2,timeMake w.1.1),w.2)
  let T (z:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=exitTime .forward Ω z.1 z.2
  have hZ:Measurable Z:=(measurable_fst.snd.prodMk (continuous_timeMake.measurable.comp measurable_fst.fst)).prodMk measurable_snd
  have hT : Measurable T := actual_exitTime_joint_measurable hΩ
  have hτ:Measurable (T∘Z):=hT.comp hZ
  let Q (w:UnitInputState×SpatialPath 1):=(Z w,(T (Z w)).toNNReal)
  have hQ:Measurable Q:=hZ.prodMk (ENNReal.measurable_toNNReal.comp hτ)
  let V (w:(SpaceTime 1×SpatialPath 1)×ℝ≥0):SpaceTime 1:=trajectory .forward w.1.1 w.1.2 w.2
  have hV:Measurable V:=(actual_trajectory_all_continuous .forward).measurable
  let X (w:UnitInputState×SpatialPath 1):Spatial 1:=(V (Q w)).1
  have hX:Measurable X:=(hV.comp hQ).fst
  change Measurable (fun w=>if (T∘Z) w≠⊤∧X w∈U then g (w.1.1+((T∘Z) w).toReal) else 0)
  exact Measurable.ite ((measurableSet_eq_fun hτ measurable_const).compl.inter (hX hU))
    (hg.comp (measurable_fst.fst.add (ENNReal.measurable_toReal.comp hτ))) measurable_const

def fullUnitInput (opened:Set ℝ)(κ:Kernel ℝ (Spatial 1)) :Measure UnitInputState :=
  (volume.restrict opened)⊗ₘκ

def fullGroupUnitAction {k:ℕ}(Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (opened:Set ℝ)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))(g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  ∑e,∫⁻z,∫⁻p,fullGroupHitTest Ω U z.1 z.2 g p∂wienerMeasure 1∂fullUnitInput opened (κ e)

/-- A closed cell cannot receive an injected particle that started
at or after its fixed restart; the genuine elapsed hit is then the
same single test relative to the restart. -/
lemma fullGroupHitTest_closed_cell_le (Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (opened:Set ℝ){a s:ℝ}{v:ℝ≥0}(x:Spatial 1)(p:SpatialPath 1)(g:ℝ→ℝ≥0∞)
    (hs:s∈opened)(hClosed:Disjoint (Icc a (a+(v:ℝ))) opened)
    (hSupp:∀t,t∉Ioc a (a+(v:ℝ))→ g t=0):
    fullGroupHitTest Ω U s x g p≤
      if s<a then phaseGroupHitTest Ω U s x (a-s).toNNReal v (fun r=>g (a+r)) p else 0 := by
  classical
  let τ:=exitTime .forward Ω (x,timeMake s) p
  unfold fullGroupHitTest
  change (if τ≠⊤∧(exitPoint .forward Ω (x,timeMake s) p).1∈U then g (s+τ.toReal) else 0)≤_
  by_cases hτ:τ≠⊤∧(exitPoint .forward Ω (x,timeMake s) p).1∈U
  · rw [if_pos hτ]
    by_cases ht:s+τ.toReal∈Ioc a (a+(v:ℝ))
    · have hsa:s<a := by
        by_contra! h
        have h0:0≤τ.toReal:=ENNReal.toReal_nonneg
        exact Set.disjoint_left.mp hClosed ⟨h,by linarith [ht.2]⟩ hs
      rw [if_pos hsa]
      let u:ℝ≥0:=(a-s).toNNReal
      have hu:(u:ℝ)=a-s:=Real.coe_toNNReal _ (sub_nonneg.2 hsa.le)
      have hLt:(u:ℝ≥0∞)<τ := by
        rw [←ENNReal.coe_toNNReal hτ.1]
        exact_mod_cast (show (u:ℝ)<(τ.toNNReal:ℝ) by rw [hu,ENNReal.coe_toNNReal_eq_toReal];linarith [ht.1])
      have hLe:τ≤((u+v:ℝ≥0):ℝ≥0∞) := by
        rw [←ENNReal.coe_toNNReal hτ.1]
        exact_mod_cast (show (τ.toNNReal:ℝ)≤((u+v:ℝ≥0):ℝ) by
          rw [NNReal.coe_add,hu,ENNReal.coe_toNNReal_eq_toReal];linarith [ht.2])
      unfold phaseGroupHitTest
      change _≤(if (u:ℝ≥0∞)<τ∧τ≤((u+v:ℝ≥0):ℝ≥0∞)∧(exitPoint .forward Ω (x,timeMake s) p).1∈U
        then g (a+(τ.toReal-(u:ℝ))) else 0)
      rw [if_pos ⟨hLt,hLe,hτ.2⟩,hu,show a+(τ.toReal-(a-s))=s+τ.toReal by ring]
    · rw [hSupp _ ht]
      exact zero_le
  · rw [if_neg hτ];exact zero_le

/-- The input restriction to the earlier half-line is a genuine
restriction of the input product measure. -/
lemma fullUnitInput_restrict_past (opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ](a:ℝ):
    (fullUnitInput opened κ).restrict (Prod.fst ⁻¹' Iio a)=unitInjectionInput a opened κ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hP:MeasurableSet (Prod.fst ⁻¹' Iio a:Set UnitInputState):=measurable_fst measurableSet_Iio
  rw [←lintegral_indicator hP]
  unfold fullUnitInput unitInjectionInput
  rw [Measure.lintegral_compProd (hf.indicator hP),
    Measure.lintegral_compProd hf]
  have hM:Measurable (fun s:ℝ=>∫⁻x,f (s,x)∂κ s):=hf.lintegral_kernel_prod_right'
  rw [←Measure.restrict_restrict measurableSet_Iio]
  rw [←lintegral_indicator measurableSet_Iio]
  apply lintegral_congr
  intro s
  by_cases hs:s∈Iio a
  · rw [indicator_of_mem hs]
    apply lintegral_congr
    intro x
    exact indicator_of_mem (show (s,x)∈(Prod.fst ⁻¹' Iio a:Set UnitInputState) from hs) f
  · rw [indicator_of_notMem hs]
    have h0:(fun x:Spatial 1=>(Prod.fst ⁻¹' Iio a).indicator f (s,x))=(fun _=>0) := by
      funext x
      exact indicator_of_notMem (show (s,x)∉(Prod.fst ⁻¹' Iio a:Set UnitInputState) from hs) f
    rw [h0,lintegral_zero]

lemma fullUnitInput_open_AE (opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ]:
    ∀ᵐz∂fullUnitInput opened κ,z.1∈opened := by
  unfold fullUnitInput
  apply Measure.ae_compProd_of_ae_ae (measurable_fst hOpen)
  filter_upwards [ae_restrict_mem (μ:=volume) hOpen] with s hs
  exact ae_of_all _ (fun _=>hs)

theorem actual_full_to_unit_phase_action {k:ℕ}(Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](a:ℝ)(v:ℝ≥0)
    (g:ℝ→ℝ≥0∞)(hSupp:∀t,t∉Ioc a (a+(v:ℝ))→ g t=0)
    (hClosed:Disjoint (Icc a (a+(v:ℝ))) opened):
    fullGroupUnitAction Ω U opened κ g≤unitPhaseRowAction Ω U a v opened κ (fun r=>g (a+r)) := by
  classical
  unfold fullGroupUnitAction unitPhaseRowAction
  apply sum_le_sum
  intro e he
  let B: Set UnitInputState:=Prod.fst ⁻¹' Iio a
  have hB:MeasurableSet B:=measurable_fst measurableSet_Iio
  let F (z:UnitInputState):=∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v (fun r=>g (a+r)) p∂wienerMeasure 1
  have hP:∀ᵐz∂fullUnitInput opened (κ e),
      (∫⁻p,fullGroupHitTest Ω U z.1 z.2 g p∂wienerMeasure 1)≤B.indicator F z := by
    filter_upwards [fullUnitInput_open_AE opened hOpen (κ e)] with z hz
    have hh(p:SpatialPath 1):fullGroupHitTest Ω U z.1 z.2 g p≤
        if z.1<a then phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v (fun r=>g (a+r)) p else 0 :=
      fullGroupHitTest_closed_cell_le Ω U opened z.2 p g hz hClosed hSupp
    by_cases hs:z∈B
    · rw [indicator_of_mem hs];unfold F
      apply lintegral_mono
      have hs':z.1<a:=hs
      intro p;simpa only [if_pos hs'] using hh p
    · rw [indicator_of_notMem hs]
      have hs':¬z.1<a:=hs
      apply (lintegral_mono (fun p=>by simpa only [if_neg hs'] using hh p)).trans
      rw [lintegral_zero]
  apply (lintegral_mono_ae hP).trans_eq
  rw [lintegral_indicator hB,fullUnitInput_restrict_past opened hOpen (κ e) a]

lemma translated_phase_test_integral (a L:ℝ)(g:ℝ→ℝ≥0∞)(hg:Measurable g):
    (∫⁻r,ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g (a+r))=
      ∫⁻t,ENNReal.ofReal (2^59*L^2*(t-a)^(-9/16:ℝ))*g t := by
  let F (t:ℝ):=ENNReal.ofReal (2^59*L^2*(t-a)^(-9/16:ℝ))*g t
  have hF:Measurable F:=(ENNReal.measurable_ofReal.comp (by fun_prop)).mul hg
  let T(r:ℝ):=a+r
  have hT:MeasurePreserving T volume volume:=measurePreserving_add_left volume a
  have he(r:ℝ):F (T r)=ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g (a+r):=by
    unfold F T;rw [show a+r-a=r by ring]
  simp_rw [←he]
  rw [←lintegral_map hF hT.measurable,hT.map_eq]

/-- Actual nonnegative full output test restricted to a fixed
physical closed phase. The majorant is on absolute output time,
with the exact radius exponent from the original paper. -/
theorem actual_full_unit_phase_row_bound {k:ℕ}(hk:0<k){ρ L:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hL:1≤L)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ){v:ℝ≥0}(hv:v≤1)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (e:Fin k→ Bool){g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hSupp:∀t,t∉Ioc a (a+(v:ℝ))→ g t=0)
    (hClosed:Disjoint (Icc a (a+(v:ℝ))) opened)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈actualRescaledCantor ρ k)
    (hSource:∀ᵐy∂volume,totalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ))):
    fullGroupUnitAction Ω (actualSpatialGroup ρ e) opened κ g≤
      ∫⁻t,ENNReal.ofReal (2^59*L^2*(t-a)^(-9/16:ℝ))*g t := by
  apply (actual_full_to_unit_phase_action Ω _ opened hOpen κ a v g hSupp hClosed).trans
  have hRel:∀r,r∉Ioc (0:ℝ) (v:ℝ)→ g (a+r)=0 := by
    intro r hr;apply hSupp;intro ht;apply hr
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply (actual_unit_phase_row_bound hk hρ hSmall hL hΩ hΩc a hv opened hOpen κ e
    (hg.comp (measurable_const.add measurable_id)) hRel hPhase hSource).trans_eq
  exact translated_phase_test_integral a L g hg

end Caloric.Actual
