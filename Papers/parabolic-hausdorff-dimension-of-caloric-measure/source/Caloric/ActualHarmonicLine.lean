import Caloric.ActualHarmonicExit

/-! One spatial dimension: the genuine continuous-path exit from
any open subset of the line can only reach the two ends of the component
containing the pole. No connectedness or boundedness restriction is
needed for the upper dimension. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set MeasureTheory ProbabilityTheory Filter Metric

private theorem harmonicLine_coord_injective :
    Function.Injective (fun y : Spatial 1=>y (0:Fin 1)) := by
  intro a b h
  ext i
  have hi : i=0 := Subsingleton.elim _ _
  simpa [hi] using h

def firstOutsideRight (D : Set (Spatial 1)) (x : Spatial 1) : Set (Spatial 1) :=
  {y | y∉D ∧ x 0≤y 0 ∧ ∀ w, w∉D → x 0≤w 0 → y 0≤w 0}

def firstOutsideLeft (D : Set (Spatial 1)) (x : Spatial 1) : Set (Spatial 1) :=
  {y | y∉D ∧ y 0≤x 0 ∧ ∀ w, w∉D → w 0≤x 0 → w 0≤y 0}

theorem firstOutsideRight_subsingleton (D : Set (Spatial 1)) (x : Spatial 1) :
    (firstOutsideRight D x).Subsingleton := by
  intro a ha b hb
  apply harmonicLine_coord_injective
  exact le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

theorem firstOutsideLeft_subsingleton (D : Set (Spatial 1)) (x : Spatial 1) :
    (firstOutsideLeft D x).Subsingleton := by
  intro a ha b hb
  apply harmonicLine_coord_injective
  exact le_antisymm (hb.2.2 a ha.1 ha.2.1) (ha.2.2 b hb.1 hb.2.1)

def harmonicLineEndpoints (D : Set (Spatial 1)) (x : Spatial 1) : Set (Spatial 1) :=
  firstOutsideLeft D x ∪ firstOutsideRight D x

theorem harmonicLineEndpoints_finite (D : Set (Spatial 1)) (x : Spatial 1) :
    (harmonicLineEndpoints D x).Finite :=
  (firstOutsideLeft_subsingleton D x).finite.union (firstOutsideRight_subsingleton D x).finite

theorem harmonicLine_exit_mem_endpoints {D : Set (Spatial 1)} (hD : IsOpen D)
    {x : Spatial 1} {p : SpatialPath 1} (hp : p 0=0)
    (hτ : harmonicExitTime D x p ≠ ∞) :
    harmonicExitPoint D x p ∈ harmonicLineEndpoints D x := by
  let t := (harmonicExitTime D x p).toNNReal
  let f : ℝ≥0 → ℝ := fun u=>(x + √(2:ℝ) • p u) (0:Fin 1)
  let y := harmonicExitPoint D x p
  have hf : Continuous f := by
    unfold f
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).comp
      (continuous_const.add (p.continuous.const_smul (√(2:ℝ))))
  have h0 : f 0=x 0 := by simp [f,hp]
  have ht : f t=y 0 := rfl
  have hy : y∉D := harmonic_exit_outside hD hτ
  have hBefore (u : ℝ≥0) (hu : u<t) : x + √(2:ℝ) • p u∈D := by
    apply harmonic_before_exit hD
    rw [←ENNReal.coe_toNNReal hτ]
    exact_mod_cast hu
  rcases le_total (x 0) (y 0) with hR | hL
  · right
    refine ⟨hy,hR,?_⟩
    intro w hw hxw
    by_contra! hwy
    have hmem : w 0∈Icc (f 0) (f t) := by rw [h0,ht]; exact ⟨hxw,hwy.le⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc (show 0≤t from zero_le) hf.continuousOn hmem
    have hut : u<t := by
      apply lt_of_le_of_ne hu.2
      intro heq
      rw [heq,ht] at he
      exact hwy.ne he.symm
    have hxw' : x+√(2:ℝ) • p u=w := harmonicLine_coord_injective he
    exact hw (hxw' ▸ hBefore u hut)
  · left
    refine ⟨hy,hL,?_⟩
    intro w hw hwx
    by_contra! hyw
    have hmem : w 0∈Icc (f t) (f 0) := by rw [h0,ht]; exact ⟨hyw.le,hwx⟩
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc' (show 0≤t from zero_le) hf.continuousOn hmem
    have hut : u<t := by
      apply lt_of_le_of_ne hu.2
      intro heq
      rw [heq,ht] at he
      exact hyw.ne he
    have hxw' : x+√(2:ℝ) • p u=w := harmonicLine_coord_injective he
    exact hw (hxw' ▸ hBefore u hut)

theorem harmonicMeasure_line_full {D : Set (Spatial 1)} (hD : IsOpen D)
    (x : Spatial 1) :
    harmonicMeasure D x (harmonicLineEndpoints D x)ᶜ=0 := by
  rw [harmonicMeasure_apply hD x (harmonicLineEndpoints_finite D x).measurableSet.compl]
  apply measure_mono_null (t:= {p : SpatialPath 1 | p 0≠0})
  · intro p hp
    by_contra! hp0
    have hp0' : p 0=0 := by simpa using hp0
    exact hp.1 (harmonicLine_exit_mem_endpoints hD hp0' hp.2)
  · exact ae_iff.mp (wiener_zero_ae (wienerLaw_actual 1))

theorem harmonicMeasure_line_dim_zero {D : Set (Spatial 1)} (hD : IsOpen D)
    (x : Spatial 1) : upperMeasureDim (harmonicMeasure D x)=0 := by
  apply le_antisymm ?_ zero_le
  calc
    _≤dimH (harmonicLineEndpoints D x) :=
      upperMeasureDim_le_carrier _ (harmonicLineEndpoints_finite D x).measurableSet
        (harmonicMeasure_line_full hD x)
    _=0 := dimH_finite (harmonicLineEndpoints_finite D x)

theorem harmonicDimension_one : harmonicDimension 1=0 := by
  apply le_antisymm ?_ zero_le
  apply sSup_le
  rintro d ⟨D,x,hx,hD,hμ,rfl⟩
  rw [harmonicMeasure_line_dim_zero hD x]

theorem harmonicGap_one : harmonicGap 1=1 := by
  simp [harmonicGap,harmonicDimension_one]

#print axioms harmonicMeasure_line_dim_zero
#print axioms harmonicGap_one

end Caloric.Actual
