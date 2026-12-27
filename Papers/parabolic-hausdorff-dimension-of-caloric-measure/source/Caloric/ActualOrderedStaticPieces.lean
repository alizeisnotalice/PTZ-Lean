import Caloric.ActualStaticGapBind

/-! Fully physical positive decomposition for a finite ordered array
of genuine compact contact groups. Endpoints of every hull are
actual contacts, the hull union covers the actual set, and the
group labels at both endpoints agree. The genuine compact carrier,
not a fictitious hull carrier, is used for every marked static return. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function

variable {E:Type*}[MeasurableSpace E]

structure ActualOrderedContactArray (n:ℕ) (E:Type*) [MeasurableSpace E] where
  C:Set (Spatial 1)
  closed:IsClosed C
  l:Fin (n+1) → ℝ
  r:Fin (n+1) → ℝ
  e:Fin (n+1) → E
  label:Spatial 1 → E
  labelMeasurable:Measurable label
  hLR:∀j,l j≤r j
  hAdj:∀i:Fin n,r i.castSucc < l i.succ
  l_mem:∀i,(lineSpaceTime (l i)).1∈C
  r_mem:∀i,(lineSpaceTime (r i)).1∈C
  l_label:∀i,label (lineSpaceTime (l i)).1=e i
  r_label:∀i,label (lineSpaceTime (r i)).1=e i
  cover:C⊆{x|x 0∈⋃i:Fin (n+1),Icc (l i) (r i)}

namespace ActualOrderedContactArray
variable {n:ℕ}

def hull (A:ActualOrderedContactArray n E):Set ℝ:=⋃i:Fin (n+1),Icc (A.l i) (A.r i)
def gap (A:ActualOrderedContactArray n E):GapIndex n → Set ℝ:=finiteHullGap A.l A.r

lemma gap_measurable (A:ActualOrderedContactArray n E)(g:GapIndex n):MeasurableSet (A.gap g):=
  finiteHullGap_measurable A.l A.r g

lemma gap_disjoint (A:ActualOrderedContactArray n E):Pairwise (Disjoint on A.gap):=
  actual_finiteHull_gap_disjoint A.hLR A.hAdj

lemma min_bound (A:ActualOrderedContactArray n E)(x:Spatial 1)(hx:x∈A.C):A.l 0≤x 0:=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp (A.cover hx)
  have hO:=finiteHull_strict_order A.hLR A.hAdj
  by_cases he:i=0
  · simpa [he] using hi.1
  · exact (A.hLR 0).trans (((hO 0 i (bot_lt_iff_ne_bot.mpr he)).le).trans hi.1)

lemma max_bound (A:ActualOrderedContactArray n E)(x:Spatial 1)(hx:x∈A.C):x 0≤A.r (Fin.last n):=by
  obtain ⟨i,hi⟩:=mem_iUnion.mp (A.cover hx)
  have hO:=finiteHull_strict_order A.hLR A.hAdj
  by_cases he:i=Fin.last n
  · simpa [he] using hi.2
  · exact hi.2.trans ((hO i (Fin.last n) (lt_of_le_of_ne (Fin.le_last i) he)).le.trans (A.hLR _))

lemma between_not_mem (A:ActualOrderedContactArray n E)(i:Fin n)(x:Spatial 1)
    (h1:A.r i.castSucc < x 0)(h2:x 0 < A.l i.succ):x∉A.C:=by
  intro hx
  have hC:=A.cover hx
  have hN:x 0∈A.hullᶜ:=by
    unfold hull
    rw [actual_finiteHull_gap_cover A.hLR A.hAdj]
    exact mem_iUnion.mpr ⟨GapIndex.interior i,⟨h1,h2⟩⟩
  exact hN hC

/-- Whole actual marked law from a single gap. Both labels attached
to the genuine compact endpoints and both real time sublaws remain. -/
def gapLaw (A:ActualOrderedContactArray n E)(μ:Measure ℝ):GapIndex n → Measure (ℝ×E)
  | .left=>leftMarkedGapLaw (A.l 0) (A.l 0+1) (A.e 0) (μ.restrict (A.gap .left))
  | .interior i=>leftMarkedGapLaw (A.r i.castSucc) (A.l i.succ) (A.e i.castSucc)
        (μ.restrict (A.gap (.interior i)))+
      rightMarkedGapLaw (A.r i.castSucc) (A.l i.succ) (A.e i.succ)
        (μ.restrict (A.gap (.interior i)))
  | .right=>rightMarkedGapLaw (A.r (Fin.last n)-1) (A.r (Fin.last n)) (A.e (Fin.last n))
      (μ.restrict (A.gap .right))

instance gapLaw_finite (A:ActualOrderedContactArray n E)(μ:Measure ℝ)[IsFiniteMeasure μ](g:GapIndex n):
    IsFiniteMeasure (A.gapLaw μ g):=by cases g <;> unfold gapLaw <;> infer_instance

def hullResidual (A:ActualOrderedContactArray n E)(μ:Measure ℝ):Measure (ℝ×E):=
  (μ.restrict A.hull).bind (actualMarkedStaticKernel A.C A.closed A.label A.labelMeasurable)

instance hullResidual_finite (A:ActualOrderedContactArray n E)(μ:Measure ℝ)[IsFiniteMeasure μ]:
    IsFiniteMeasure (A.hullResidual μ):=by unfold hullResidual;infer_instance

lemma hullResidual_mass (A:ActualOrderedContactArray n E)(μ:Measure ℝ):
    A.hullResidual μ univ≤μ A.hull:=by
  unfold hullResidual
  have h:∀u,(actualMarkedStaticKernel A.C A.closed A.label A.labelMeasurable) u univ≤1:=
    fun u=>actualMarkedStaticMeasure_mass_le A.C A.closed A.label A.labelMeasurable (lineSpaceTime u)
  exact (actual_input_bind_mass_le _ _ h).trans_eq (Measure.restrict_apply_univ _)

theorem actual_array_gap_bind (A:ActualOrderedContactArray n E)(μ:Measure ℝ)(g:GapIndex n):
    (μ.restrict (A.gap g)).bind (actualMarkedStaticKernel A.C A.closed A.label A.labelMeasurable)=A.gapLaw μ g:=by
  have hh:∀ᵐu∂μ.restrict (A.gap g),u∈A.gap g:=ae_restrict_mem (A.gap_measurable g)
  cases g with
  | left=>
    have hs:∀ᵐu∂μ.restrict (A.gap .left),u < (lineSpaceTime (A.l 0)).1 0:=by
      simpa only [gap,finiteHullGap,lineSpaceTime_coord,Set.mem_Iio] using hh
    rw [gapLaw,actual_markedStatic_left_ray_bind A.closed A.labelMeasurable (A.l_mem 0)
      (by simpa only [lineSpaceTime_coord] using A.min_bound) _ hs,lineSpaceTime_coord,A.l_label]
  | right=>
    have hs:∀ᵐu∂μ.restrict (A.gap .right),(lineSpaceTime (A.r (Fin.last n))).1 0 < u:=by
      simpa only [gap,finiteHullGap,lineSpaceTime_coord,Set.mem_Ioi] using hh
    rw [gapLaw,actual_markedStatic_right_ray_bind A.closed A.labelMeasurable (A.r_mem (Fin.last n))
      (by simpa only [lineSpaceTime_coord] using A.max_bound) _ hs,lineSpaceTime_coord,A.r_label]
  | interior i=>
    let a:=(lineSpaceTime (A.r i.castSucc)).1
    let b:=(lineSpaceTime (A.l i.succ)).1
    have hs:∀ᵐu∂μ.restrict (A.gap (.interior i)),u∈Ioo (a 0) (b 0):=hh
    rw [gapLaw,actual_markedStatic_gap_bind A.closed A.labelMeasurable (A.r_mem i.castSucc)
      (A.l_mem i.succ) (by simpa only [lineSpaceTime_coord] using A.between_not_mem i) _ hs]
    rw [lineSpaceTime_coord,lineSpaceTime_coord,A.r_label,A.l_label]

/-- Literal actual full marked output decomposition. -/
theorem actual_array_marked_output (A:ActualOrderedContactArray n E)(μ:Measure ℝ):
    μ.bind (actualMarkedStaticKernel A.C A.closed A.label A.labelMeasurable)=
       A.hullResidual μ+∑g:GapIndex n,A.gapLaw μ g := by
  rw [actual_bind_gap_partition A.hLR A.hAdj μ (actualMarkedStaticKernel A.C A.closed A.label A.labelMeasurable)]
  unfold hullResidual hull
  congr 1
  apply sum_congr rfl
  intro g hg
  exact actual_array_gap_bind A μ g

end ActualOrderedContactArray

/-- The actual original compact Cantor carrier has exactly this
ordered endpoint array, including the real left and right groups. -/
def actualOrderedCompactArray {k n:ℕ}{ρ:ℝ}(O:ActualOrderedCantor k ρ n)
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hk:0 < k):ActualOrderedContactArray n (Fin k → Bool) where
  C:=actualRescaledCantor ρ k
  closed:=(actualRescaledCantor_compact hρ (by linarith)).isClosed
  l:=O.l
  r:=O.p
  e:=O.labels
  label:=actualSpatialLabel ρ
  labelMeasurable:=actualSpatialLabel_measurable hρ hρ3
  hLR:=O.left_le_right hρ (by linarith)
  hAdj:=fun i=>by linarith [O.adjacent_gap hρ hρ3 i]
  l_mem:=fun i=>mem_iUnion.mpr ⟨O.labels i,(O.endpoints hρ (by linarith) hk i).1⟩
  r_mem:=fun i=>mem_iUnion.mpr ⟨O.labels i,(O.endpoints hρ (by linarith) hk i).2⟩
  l_label:=fun i=>actualSpatialLabel_eq hρ hρ3 (O.endpoints hρ (by linarith) hk i).1
  r_label:=fun i=>actualSpatialLabel_eq hρ hρ3 (O.endpoints hρ (by linarith) hk i).2
  cover:=O.actual_box_cover hρ (by linarith) hk

def actualOrderedPointArray {k n:ℕ}{ρ:ℝ}(O:ActualOrderedCantor k ρ n)
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hk:0 < k):ActualOrderedContactArray n (Fin k → Bool) where
  C:=O.pointCarrier
  closed:=O.pointCarrier_closed
  l:=O.p
  r:=O.p
  e:=O.labels
  label:=actualSpatialLabel ρ
  labelMeasurable:=actualSpatialLabel_measurable hρ hρ3
  hLR:=fun _=>le_rfl
  hAdj:=fun i=>by
    have h:=O.separated i
    change ((1/2:ℝ)^18)≤O.p i.succ-O.p i.castSucc at h
    linarith
  l_mem:=fun i=>⟨i,rfl⟩
  r_mem:=fun i=>⟨i,rfl⟩
  l_label:=fun i=>actualSpatialLabel_eq hρ hρ3 (O.endpoints hρ (by linarith) hk i).2
  r_label:=fun i=>actualSpatialLabel_eq hρ hρ3 (O.endpoints hρ (by linarith) hk i).2
  cover:=O.point_box_cover

end Caloric.Actual
