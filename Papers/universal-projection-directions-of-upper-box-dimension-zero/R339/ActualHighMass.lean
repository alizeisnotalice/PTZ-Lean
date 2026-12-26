import R339.ActualSpreadSubfamily
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def lowerMeasureDim {X:Type*}[EMetricSpace X][MeasurableSpace X](μ:Measure X):ℝ≥0∞:=
    ⨅ (F:Set X) (_:MeasurableSet F) (_:0<μ F),dimH F

lemma lowerMeasureDim_le {X:Type*}[EMetricSpace X][MeasurableSpace X](μ:Measure X)
    {F:Set X}(hm:MeasurableSet F)(hF:0<μ F):lowerMeasureDim μ≤dimH F:=
  iInf_le_of_le F (iInf_le_of_le hm (iInf_le _ hF))

def highMass {D:ℕ}(σ:Measure (Param D))(t:ℝ)(j:ℕ):Set (Param D):=
    {x|ENNReal.ofReal ((dyScale j)^t)<σ (ball x (dyScale j))}

lemma highMass_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(j:ℕ):
    MeasurableSet (highMass σ t j):=by
  let E:Set (Param D×Param D):={p| dist p.2 p.1<dyScale j}
  have hE:MeasurableSet E:=((continuous_snd.dist continuous_fst).isOpen_preimage _ isOpen_Iio).measurableSet
  have h:=measurable_measure_prodMk_left (ν:=σ) hE
  change Measurable (fun x:Param D=>σ (Prod.mk x ⁻¹' E)) at h
  have hEq:(fun x:Param D=>σ (Prod.mk x ⁻¹' E))=(fun x=>σ (ball x (dyScale j))):=rfl
  rw [hEq] at h
  exact measurableSet_lt measurable_const h

lemma highMass_cover {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(j:ℕ):
    ∃T:Finset (Param D),(highMass σ t j⊆⋃x∈T,ball x (2*dyScale j)) ∧
      (T.card:ℝ≥0∞)*ENNReal.ofReal ((dyScale j)^t)≤σ Set.univ:=by
  let r:=dyScale j
  have hr:0<r:=by unfold r dyScale;positivity
  let A:=highMass σ t j
  obtain ⟨W,hW,hDis,hHit⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x:Param D=>ball x r) A (fun _=>r) 2 (by norm_num)
    (fun _ _=>hr.le) r (fun _ _=>le_rfl) (fun x _=>⟨x,mem_ball_self hr⟩)
  have hDis':Pairwise (fun x y:W=>Disjoint (ball x.val r) (ball y.val r)):=fun x y hxy=>
    hDis x.property y.property (fun h=>hxy (Subtype.ext h))
  have hPos:0<ENNReal.ofReal (r^t):=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  have hFinite:=Measure.finite_const_le_meas_of_disjoint_iUnion σ hPos
    (fun x:W=>measurableSet_ball (x:=x.val) (ε:=r)) hDis' (measure_ne_top σ _)
  have hAll:{x:W|ENNReal.ofReal (r^t)≤σ (ball x.val r)}=univ:=by
    ext x
    simp only [mem_setOf_eq,mem_univ,iff_true]
    exact (hW x.property).le
  rw [hAll] at hFinite
  haveI:Finite W:=Set.finite_univ_iff.mp hFinite
  have hWF:W.Finite:=Set.toFinite W
  let T:=hWF.toFinset
  have hTW:(T:Set (Param D))=W:=Set.Finite.coe_toFinset _
  refine ⟨T,?_ ,?_⟩
  · intro x hx
    obtain ⟨y,hy,⟨z,hz1,hz2⟩,_⟩:=hHit x hx
    have hdist:dist x y<2*r:=by
      have h1:dist x z<r:=by rw [dist_comm];exact hz1
      linarith [dist_triangle x z y,show dist z y<r from hz2]
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨by rw [←hTW] at hy;exact hy,hdist⟩⟩
  calc
    (T.card:ℝ≥0∞)*ENNReal.ofReal (r^t)=∑x∈T,ENNReal.ofReal (r^t):=by simp [nsmul_eq_mul]
    _≤∑x∈T,σ (ball x r):=Finset.sum_le_sum fun x hx=>(hW (by rw [←hTW];exact hx)).le
    _=σ (⋃x∈T,ball x r):=(measure_biUnion_finset (fun x hx y hy hxy=>hDis (by rw [←hTW];exact hx) (by rw [←hTW];exact hy) hxy) (fun _ _=>measurableSet_ball)).symm
    _≤σ univ:=measure_mono (subset_univ _)

end
end R339.Actual
