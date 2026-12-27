import Caloric.ActualCoordinateGaugeLift

/-! The higher-dimensional periodic obstacle has genuine
gauge-null hit laws for every exterior pole and either clock.
Keep each source piece's product Frostman law under the actual
copy isometry, then use the same-path countable-union theorem.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1700000

theorem actualGauge_map_ball_bound {X Y:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace Y][MeasurableSpace Y][BorelSpace Y]
    {f:X→Y}(hf:Isometry f)(hSur:Surjective f)(μ:Measure X){s A C δ:ℝ}
    (hBall:∀x:X,∀r:ℝ,0 < r → r < δ → μ (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r)):
    ∀y:Y,∀r:ℝ,0 < r → r < δ → Measure.map f μ (ball y r)≤ENNReal.ofReal (C*sourceGaugeReal s A r):=by
  intro y r hr hδ
  obtain ⟨x,rfl⟩:=hSur y
  rw [Measure.map_apply hf.continuous.measurable measurableSet_ball]
  have he:f⁻¹' ball (f x) r=ball x r:=by ext z;simp [mem_ball,hf.dist_eq]
  rw [he]
  exact hBall x r hr hδ

theorem actualGauge_map_ac_of_ac {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {f:X→Y}(hf:Measurable f){ν μ:Measure X}(h:ν≪μ):
    Measure.map f ν≪Measure.map f μ:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  rw [Measure.map_apply hf hE] at h0 ⊢
  exact h h0

def actualPeriodicCopyMap (i:ActualPeriodicIndex)(z:SpaceTime 1):SpaceTime 1:=
  actualPeriodicTranslation i.1 i.2.1 (if i.2.2 then actualBlockReflect 15 z else z)

theorem actualPeriodicCopyMap_image (D:Set (SpaceTime 1))(i:ActualPeriodicIndex):
    actualPeriodicCopy D i=actualPeriodicCopyMap i '' D:=by
  rcases i with ⟨j,m,b⟩
  cases b <;> simp [actualPeriodicCopy,actualPeriodicCopyMap,actualPeriodicBase,image_image] <;> rfl

theorem actualPeriodicCopyMap_isometry (i:ActualPeriodicIndex):Isometry (actualPeriodicCopyMap i):=by
  rcases i with ⟨j,m,b⟩
  cases b
  · exact actualBlockTranslate_isometry _ _
  · exact (actualBlockTranslate_isometry _ _).comp (actualBlockReflect_isometry 15)

theorem actualPeriodicCopyMap_surjective (i:ActualPeriodicIndex):Surjective (actualPeriodicCopyMap i):=by
  rcases i with ⟨j,m,b⟩
  let a:=renewalScalarPoint (j:ℝ)
  let t:=16*(m:ℝ)-15/2
  have hSur:Surjective (actualBlockTranslate a t):=
    fun y=>⟨actualBlockTranslate (-a) (-t) y,actualBlockTranslate_inverse' a t y⟩
  cases b
  · exact hSur
  · exact hSur.comp (actualBlockReflect_involutive 15).surjective

/-- Exact scalar copy law, including the reflected clock. -/
theorem actualPeriodicCopy_reference_transport {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (i:ActualPeriodicIndex)(c:Clock)(z:SpaceTime 1)(hz:z∉actualPeriodicCopy D i):
    ∃y∉D,caloricMeasure (wienerMeasure 1) c (actualPeriodicCopy D i)ᶜ z=
      Measure.map (actualPeriodicCopyMap i)
        (caloricMeasure (wienerMeasure 1) (if i.2.2 then oppositeClock c else c) Dᶜ y):=by
  rcases i with ⟨j,m,b⟩
  let a:=renewalScalarPoint (j:ℝ)
  let t:=16*(m:ℝ)-15/2
  let R:=actualBlockTranslate (-a) (-t)
  let T:=actualBlockTranslate a t
  let v:=R z
  have hOut:v∉actualPeriodicBase D b:=fun h=>hz ⟨v,h,actualBlockTranslate_inverse' a t z⟩
  have hC:(actualPeriodicCopy D (j,m,b))=T '' actualPeriodicBase D b:=rfl
  rw [hC,actualBlockTranslate_obstacle_caloric a t c _ (actualPeriodicBase_compact hD b).isClosed z]
  cases b
  · refine ⟨v,by simpa [actualPeriodicBase] using hOut,?_⟩
    rfl
  · let y:=actualBlockReflect 15 v
    have hy:y∉D:=fun h=>hOut (by
      simp only [actualPeriodicBase,if_true]
      exact ⟨y,h,actualBlockReflect_involutive 15 v⟩)
    refine ⟨y,hy,?_⟩
    have hComp:actualBlockReflect 15 '' Dᶜ=(actualBlockReflect 15 '' D)ᶜ:=by
      rw [actualBlockReflect_image,actualBlockReflect_image,preimage_compl]
    have hLaw:=actualBlockReflect_caloricMeasure 15 (oppositeClock c) hD.isClosed.isOpen_compl y
    have hClock:oppositeClock (oppositeClock c)=c:=by cases c <;> rfl
    rw [hClock,hComp,show actualBlockReflect 15 y=v from actualBlockReflect_involutive 15 v] at hLaw
    change Measure.map T (caloricMeasure (wienerMeasure 1) c (actualBlockReflect 15 '' D)ᶜ v)=
      Measure.map (actualPeriodicCopyMap (j,m,true)) (caloricMeasure (wienerMeasure 1) (if true then oppositeClock c else c) Dᶜ y)
    rw [hLaw,Measure.map_map (actualBlockTranslate_continuous a t).measurable (actualBlockReflect_continuous 15).measurable]
    rfl

theorem actualPeriodicCoordinate_caloric_gauge {n:ℕ}(i:Fin (n+1))
    {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (ν:Clock→Measure (SpaceTime 1))(σ:Clock→ℕ→Measure (SpaceTime 1))
    (hν:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪ν c)
    (hExh:∀c:Clock,ν c≪Measure.sum (σ c)){s A:ℝ}(hs:0<s)(hA:0≤A)
    (hσ:∀c:Clock,∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ → 
      σ c N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r))
    (c:Clock){z:SpaceTime (n+1)}(hz:actualCoordinateProject i z∉actualPeriodicObstacle D):
    caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' (actualPeriodicObstacle D)ᶜ) z≪sourceGaugeHausdorff (s+n) A:=by
  let P:=actualCoordinateProject i
  let Q (j:ActualPeriodicIndex):Set (SpaceTime (n+1)):=P⁻¹' actualPeriodicCopy D j
  have hP:=actualCoordinateProject_continuous i
  have hUnion:(⋃ j,Q j)=P⁻¹' actualPeriodicObstacle D:=by simp only [Q,actualPeriodicObstacle,preimage_iUnion]
  have hQ:∀j,IsClosed (Q j):=fun j=>(actualPeriodicCopy_compact hD j).isClosed.preimage hP
  have hU:IsClosed (⋃j,Q j):=by rw [hUnion];exact (actualPeriodicObstacle_closed hD hX hT).preimage hP
  have hOut:z∉⋃j,Q j:=by rw [hUnion];exact hz
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  change caloricMeasure (wienerMeasure (n+1)) c (P⁻¹' (actualPeriodicObstacle D)ᶜ) z E=0
  rw [preimage_compl,←hUnion]
  apply actual_countable_obstacle_null_from_exterior _ _ Q hQ hU hOut hE
  intro j y hy
  have hz':P y∉actualPeriodicCopy D j:=hy
  obtain ⟨v,hv,hLaw⟩:=actualPeriodicCopy_reference_transport hD j c (P y) hz'
  let f:=actualPeriodicCopyMap j
  let c':=if j.2.2 then oppositeClock c else c
  let ν':=Measure.map f (ν c')
  let σ' (N:ℕ):=Measure.map f (σ c' N)
  have hf:=actualPeriodicCopyMap_isometry j
  have hSur:=actualPeriodicCopyMap_surjective j
  have hMap:caloricMeasure (wienerMeasure 1) c (actualPeriodicCopy D j)ᶜ (P y)≪ν':=by
    rw [hLaw]
    exact actualGauge_map_ac_of_ac hf.continuous.measurable (hν c' v hv)
  have hExh':ν'≪Measure.sum σ':=by
    have h:=actualGauge_map_ac_of_ac hf.continuous.measurable (hExh c')
    rwa [Measure.map_sum hf.continuous.measurable.aemeasurable] at h
  have hB:∀N,∃C δ:ℝ,0<C∧0<δ∧∀x:SpaceTime 1,∀r:ℝ,0 < r → r < δ → 
      σ' N (ball x r)≤ENNReal.ofReal (C*sourceGaugeReal s A r):=by
    intro N
    obtain ⟨C,δ,hC,hδ,hBall⟩:=hσ c' N
    exact ⟨C,δ,hC,hδ,actualGauge_map_ball_bound hf hSur _ hBall⟩
  have hAC:=actualCoordinateLift_caloric_exhausted_gauge i c
    (actualPeriodicCopy_compact hD j).isClosed.isOpen_compl hz' ν' σ' hMap hExh' hs hA hB
  change caloricMeasure (wienerMeasure (n+1)) c (P⁻¹' (actualPeriodicCopy D j)ᶜ) y E=0
  exact hAC h0

end Caloric.Actual
