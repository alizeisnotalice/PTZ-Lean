import R411.ThinPolarProbability
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def thinSphereBase (k : ℕ) (hk : 0<k) : ThinSphere k :=
  ⟨EuclideanSpace.single ⟨0,hk⟩ (1:ℝ),by simp [mem_sphere,dist_zero_right,EuclideanSpace.norm_single]⟩

def thinRowsGood {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) (w : Fin (r+1)→DVec m) : Prop :=
  LinearIndependent ℝ w ∧
    ∀ j : {W//W∈V},LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i))

lemma thinRowsGood_measurableSet {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) :
    MeasurableSet {w : Fin (r+1)→DVec m|thinRowsGood V w} := by
  have H : {w : Fin (r+1)→DVec m|thinRowsGood V w} =
      {w|LinearIndependent ℝ w} ∩ ⋂ j : {W//W∈V},
        {w|LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i))} := by
    ext w; simp [thinRowsGood]
  rw [H]
  exact isOpen_setOf_linearIndependent.measurableSet.inter (MeasurableSet.iInter (fun j=>thinProjectedRows_measurableSet _))

theorem thinRowsGood_ae {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) (hr : r+1≤k) (hm : k ≤ m) :
    ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,thinRowsGood V w := by
  have hI := (thinRandomRowsMeasure_ac (r+1) m).ae_le
    (thinProjectedRows_independent_ae (ContinuousLinearMap.id ℝ (DVec m)) Function.surjective_id (hr.trans hm))
  have hW (j : {W//W∈V}) :
      ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,
        LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i)) := by
    let L := actualPlaneFrame j.val
    let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
    exact (thinRandomRowsMeasure_ac (r+1) m).ae_le (thinProjectedRows_independent_ae J
      (fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩) hr)
  filter_upwards [hI,ae_all_iff.mpr hW] with w hw hR
  exact ⟨hw,hR⟩

lemma thinRowsGood_U_rank {k m r : ℕ} {V : Finset (ActualGrassmannian k m)} {w : Fin (r+1)→DVec m}
    (hw : thinRowsGood V w) :
    Module.finrank ℝ ↥((Submodule.span ℝ (range (Fin.tail w)))ᗮ)=m-r := by
  have hTail := (linearIndependent_fin_succ.mp hw.1).1
  have H := (Submodule.span ℝ (range (Fin.tail w))).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hTail,Fintype.card_fin,finrank_euclideanSpace_fin] at H
  omega

lemma thinRowsGood_physical_direction_mem {k m r : ℕ} {V : Finset (ActualGrassmannian k m)}
    {w : Fin (r+1)→DVec m} (hw : thinRowsGood V w) (j : {W//W∈V}) (base : ThinSphere k) :
    actualPlaneFrame j.val (thinRandomWDirection j.val base w).val∈
      (Submodule.span ℝ (range (Fin.tail w)))ᗮ := by
  let L := actualPlaneFrame j.val
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  let u := thinRandomWResidual j.val w
  have H := (linearIndependent_fin_succ.mp (hw.2 j)).2
  have hu : u≠0 := fun h=>H ((thinResidual_eq_zero_iff_span r _ _).mp h)
  have hP := (thinResidual_characterization r (fun i=>J ((Fin.tail w) i)) (J (w 0))).1
  change L (thinNormalize base u).val∈_
  rw [thinNormalize_val base u hu,map_smul]
  apply Submodule.smul_mem
  apply (thinOrthogonal_span_rows (Fin.tail w) _).mpr
  intro i
  have HH := (thinOrthogonal_span_rows (fun i=>J ((Fin.tail w) i)) u).mp hP i
  change inner ℝ (ContinuousLinearMap.adjoint L.toContinuousLinearMap ((Fin.tail w) i)) u=0 at HH
  rw [ContinuousLinearMap.adjoint_inner_left] at HH
  exact HH

/-- All genuine common-frame Haar measure fields are constructed from
a single row-ball probability. A measurable full-measure sanitization
replaces only rank-degenerate exceptional rows, enabling totalized
choices without changing any marginal distribution. -/
theorem actualThinGeometricLaw_proved {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    ActualThinGeometricLaw (m-k+1) k m := by
  classical
  intro V
  let r := k-1
  let a := m-k+1
  let Ω := Fin (r+1)→DVec m
  let μ := thinRandomRowsMeasure (r+1) m
  letI : IsProbabilityMeasure μ := thinRandomRowsMeasure_prob (r+1) m
  have hr : r+1=k := by omega
  have hGood := thinRowsGood_ae V hr.le hm
  obtain ⟨w0,hw0⟩ := hGood.exists
  let clean (w : Ω) := if thinRowsGood V w then w else w0
  have hClean (w : Ω) : thinRowsGood V (clean w) := by unfold clean; split_ifs <;> assumption
  have hMclean : Measurable clean := Measurable.ite (thinRowsGood_measurableSet V) measurable_id measurable_const
  have hAE : clean=ᵐ[μ]id := by filter_upwards [hGood] with w hw; simp [clean,hw]
  let U (w : Ω) : ActualGrassmannian a m :=
    ⟨(Submodule.span ℝ (range (Fin.tail (clean w))))ᗮ,by
      have H := thinRowsGood_U_rank (hClean w)
      rw [show m-r=a by omega] at H
      exact H⟩
  let L (w : Ω) := actualPlaneFrame (U w)
  let base := thinSphereBase k (by omega)
  let d (w : Ω) (j : {W//W∈V}) := actualPlaneFrame j.val (thinRandomWDirection j.val base (clean w)).val
  have hU (w : Ω) (j : {W//W∈V}) : d w j∈(U w).val := thinRowsGood_physical_direction_mem (hClean w) j base
  let v (w : Ω) (j : {W//W∈V}) : DVec a :=
    ContinuousLinearMap.adjoint (L w).toContinuousLinearMap (d w j)
  have hEval (w : Ω) (j : {W//W∈V}) : L w (v w j)=d w j := by
    have H := hU w j
    rw [← actualPlaneFrame_range (U w)] at H
    obtain ⟨x,hx⟩ := H
    have h : L w x=d w j := hx
    change L w (ContinuousLinearMap.adjoint (L w).toContinuousLinearMap (d w j))=d w j
    rw [← h,thinFrame_adjoint_left_inverse]
  have hNorm (w : Ω) (j : {W//W∈V}) : ‖v w j‖=1 := by
    rw [← (L w).norm_map (v w j),hEval]
    exact ((actualPlaneFrame j.val).norm_map _).trans (thinSphere_norm _)
  have hBel (w : Ω) (j : {W//W∈V}) : L w (v w j)∈j.val.val := by
    rw [hEval,← actualPlaneFrame_range j.val]
    exact ⟨_,rfl⟩
  have hMd (j : {W//W∈V}) : Measurable (fun w=>L w (v w j)) := by
    simp_rw [hEval]
    exact ((actualPlaneFrame j.val).continuous.measurable.comp measurable_subtype_coe).comp
      ((thinRandomWDirection_measurable j.val base).comp hMclean)
  refine ⟨{ Ω := Ω
            mΩ := inferInstance
            μ := μ
            prob := inferInstance
            frame := L
            direction := v
            unit := hNorm
            belongs := hBel
            measurableDirection := hMd
            domination := ?_ }⟩
  intro j s hs
  have H := thinDiskProbability_polar_signed j.val base hs
  let dir (w : Ω) := thinRandomWDirection j.val base (clean w)
  have hDirM : Measurable dir := (thinRandomWDirection_measurable j.val base).comp hMclean
  have hMarg : Measure.map dir μ=thinSphereReference base := by
    have he : dir=ᵐ[μ]thinRandomWDirection j.val base := by
      filter_upwards [hAE] with w hw
      exact congrArg (thinRandomWDirection j.val base) hw
    rw [Measure.map_congr he]
    exact thinRandomWDirection_marginal j.val base hr.le
  letI : IsFiniteMeasure (lineIntervalProbability s) := ⟨by
    rw [lineIntervalProbability,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let P (z : ℝ×ThinSphere k) := -z.1•actualPlaneFrame j.val z.2.val
  have hPM : Measurable P := by fun_prop
  change thinDiskProbability j.val s≤(k:ℝ≥0∞) • Measure.map P ((lineIntervalProbability s).prod (thinSphereReference base)) at H
  rw [← hMarg,← Measure.map_id (μ:=lineIntervalProbability s),
    Measure.map_prod_map _ _ measurable_id hDirM,Measure.map_map hPM (measurable_id.prodMap hDirM)] at H
  rw [← Measure.prod_swap (μ:=μ) (ν:=lineIntervalProbability s),Measure.map_map (hPM.comp (measurable_id.prodMap hDirM)) measurable_swap] at H
  refine H.trans_eq ?_
  congr 2
  funext z
  change -z.2•d z.1 j = -z.2•L z.1 (v z.1 j)
  rw [hEval]

end
end R411
