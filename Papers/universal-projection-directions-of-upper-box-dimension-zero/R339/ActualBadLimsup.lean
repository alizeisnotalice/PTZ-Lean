import R339.ActualScaleGridCover
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def captureThreshold (N:ℕ):ℝ:=((N:ℝ)^2)⁻¹
lemma captureThreshold_nonneg (N:ℕ):0≤captureThreshold N:=by unfold captureThreshold;positivity
lemma captureThreshold_summable:Summable captureThreshold:=Real.summable_nat_pow_inv.mpr (by norm_num)
lemma captureThreshold_ennreal_tail:
    Tendsto (fun J:ℕ=>∑'j:ℕ,ENNReal.ofReal (captureThreshold (J+j))) atTop (nhds 0):=by
  have hSum:(∑'n,ENNReal.ofReal (captureThreshold n))≠⊤:=by
    rw [←ENNReal.ofReal_tsum_of_nonneg captureThreshold_nonneg captureThreshold_summable]
    exact ENNReal.ofReal_ne_top
  convert ENNReal.tendsto_sum_nat_add (fun n=>ENNReal.ofReal (captureThreshold n)) hSum using 1
  funext J
  simp_rw [Nat.add_comm J]

def scaleBad {k m:ℕ}(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal)(N:ℕ):Set (Param (k*m)):=
    badProjectionEvent σ (baseScale B N) u (captureThreshold N)
def badLimsup {k m:ℕ}(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal):Set (Param (k*m)):=
    ⋂J:ℕ,⋃j:ℕ,scaleBad σ B u (J+j)
lemma badLimsup_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ](B:ℕ)(u:NNReal):
    MeasurableSet (badLimsup σ B u):=
    MeasurableSet.iInter fun J=>MeasurableSet.iUnion fun j=>badProjectionEvent_measurable _ _ _ _

lemma badLimsup_null {k m:ℕ}(μ:Measure (Param (k*m)))(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal)
    (h:∀ᶠ N:ℕ in atTop,μ (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N)):
    μ (badLimsup σ B u)=0:=by
  obtain ⟨J₀,hJ₀⟩:=eventually_atTop.mp h
  have hBound:∀J≥J₀, μ (badLimsup σ B u)≤∑'j:ℕ,ENNReal.ofReal (captureThreshold (J+j)):=by
    intro J hJ
    have hSub:badLimsup σ B u⊆⋃j:ℕ,scaleBad σ B u (J+j):=fun x hx=>mem_iInter.mp hx J
    exact (measure_mono hSub).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j=>hJ₀ _ (hJ.trans (Nat.le_add_right _ _))))
  exact le_antisymm (ge_of_tendsto captureThreshold_ennreal_tail (eventually_atTop.mpr ⟨J₀,hBound⟩)) (zero_le _)

/-- Any true low Hausdorff dimension positive projected mass set
forces the actual bad-grid event at infinitely many base-b scales. -/
theorem actual_low_dimension_bad_limsup {k m B:ℕ}(hB:0<B)(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (u:NNReal)(θ:Param (k*m))
    (h:lowerMeasureDim (σ.map (coordinateProjection θ))<(u:ℝ≥0∞)):
    θ∈badLimsup σ B u:=by
  unfold lowerMeasureDim at h
  simp only [iInf_lt_iff,exists_prop] at h
  obtain ⟨E,hE,hMu,hDim⟩:=h
  let τ:=σ.map (coordinateProjection θ)
  have hProj:Measurable (coordinateProjection θ):=(coordinateProjection_lipschitz θ).choose_spec.continuous.measurable
  have hμ:0<τ E:=hMu
  obtain ⟨J₀,hJ₀⟩:=eventually_atTop.mp (captureThreshold_ennreal_tail.eventually (Iio_mem_nhds hμ))
  apply mem_iInter.mpr
  intro J
  let J₁:=max J J₀
  obtain ⟨F,hCover,hCard⟩:=actual_dimension_grid_cover hB E u hDim J₁
  have hExist:∃j:ℕ,θ∈scaleBad σ B u (J₁+j):=by
    by_contra! hNo
    have hMassBound:∀j:ℕ, τ (gridUnion (baseScale B (J₁+j)) (F j))≤
       ENNReal.ofReal (captureThreshold (J₁+j)):=by
      intro j
      rw [Measure.map_apply hProj (gridUnion_measurable _ _)]
      apply le_of_not_gt
      intro hBad
      exact hNo j ⟨F j,hCard j,hBad.le⟩
    have hTotal:τ E≤∑'j:ℕ,ENNReal.ofReal (captureThreshold (J₁+j)):=
      (measure_mono hCover).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hMassBound))
    exact (hJ₀ J₁ (le_max_right _ _)).not_le hTotal
  obtain ⟨j,hj⟩:=hExist
  refine mem_iUnion.mpr ⟨J₁-J+j,?_⟩
  rwa [←Nat.add_assoc,Nat.add_sub_of_le (le_max_left J J₀)]

theorem actual_badLimsup_receiver {k m B:ℕ}(hB:0<B)(μ:Measure (Param (k*m)))
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](u:NNReal)
    (h:∀ᶠ N:ℕ in atTop,μ (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N)):
    ∀ᵐ θ∂μ,(u:ℝ≥0∞)≤lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  have hNull:=badLimsup_null μ σ B u h
  have hA:∀ᵐ θ∂μ,θ∉badLimsup σ B u:=ae_iff.mpr (by simpa using hNull)
  filter_upwards [hA] with θ H
  apply le_of_not_gt
  exact fun h=>H (actual_low_dimension_bad_limsup hB σ u θ h)
end
end R339.Actual
