import R367.ActualWeightedCut
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {X : Type u} [MeasurableSpace X]
variable (σ : Measure X) [SFinite σ] (T : X→ℝ) (hT : Measurable T)
variable {w : ℝ→ℝ} (hw : Measurable w) (hw0 : ∀ t,0≤w t)
variable (hMarginal : Measure.map T σ = timeWeight w)
variable [IsFiniteMeasure (timeEnergy w)]
variable (D : ℝ) (hD : 0≤D)
variable (K : X×X→ℂ) (hK : Measurable K)
variable (hdom : ∀ z : X×X, T z.1 ≠ T z.2 → ‖K z‖^2 ≤ D^2 * |T z.2 - T z.1|⁻¹)

def spaceCell (n i : ℕ) : Set X := T ⁻¹' cutCell (timeEnergy w) n i

include hT in
lemma spaceCell_measurable (n i : ℕ) : MeasurableSet (spaceCell T (w:=w) n i) :=
  (cell_measurable _ _ _).preimage hT

def pairLeft (n i : ℕ) : Set (X×X) :=
  spaceCell T (w:=w) (n+1) (2*i) ×ˢ spaceCell T (w:=w) (n+1) (2*i+1)

def pairRight (n i : ℕ) : Set (X×X) :=
  spaceCell T (w:=w) (n+1) (2*i+1) ×ˢ spaceCell T (w:=w) (n+1) (2*i)

include hT hMarginal in
lemma timeCell_preserving (n i : ℕ) :
    MeasurePreserving T (σ.restrict (spaceCell T (w:=w) n i))
      ((timeWeight w).restrict (cutCell (timeEnergy w) n i)) := by
  exact (show MeasurePreserving T σ (timeWeight w) from ⟨hT,hMarginal⟩).restrict_preimage
    (cell_measurable _ _ _)

def blockBound (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (D^2) * ENNReal.ofReal (Real.pi/2) *
    ((timeEnergy w) univ / (2:ℝ≥0∞)^n)

include hT hw hw0 hMarginal hdom in
/-- Genuine Hilbert--Schmidt square sum of one actual cross rectangle. -/
theorem actual_left_block_hs (n i : ℕ) (hi : i<2^n) :
    (∫⁻ z in pairLeft T (w:=w) n i, ‖K z‖ₑ^2 ∂σ.prod σ) ≤ blockBound (w:=w) D n := by
  let L := spaceCell T (w:=w) (n+1) (2*i)
  let R := spaceCell T (w:=w) (n+1) (2*i+1)
  have hL : MeasurableSet L := spaceCell_measurable T hT _ _
  have hR : MeasurableSet R := spaceCell_measurable T hT _ _
  change (∫⁻ z, ‖K z‖ₑ^2 ∂(σ.prod σ).restrict (L×ˢR)) ≤ _
  rw [← Measure.prod_restrict]
  have hdif : ∀ᵐ z : X×X ∂(σ.restrict L).prod (σ.restrict R), T z.1 ≠ T z.2 := by
    have hmem : ∀ᵐ z : X×X ∂(σ.restrict L).prod (σ.restrict R), z.1∈L ∧ z.2∈R := by
      apply (Measure.ae_prod_iff_ae_ae (hL.prod hR)).2
      filter_upwards [ae_restrict_mem hL] with u hu
      filter_upwards [ae_restrict_mem hR] with v hv
      exact ⟨hu,hv⟩
    filter_upwards [hmem] with z hz
    have h1 : T z.1 ∈ cutCell (timeEnergy w) (n+1) (2*i) := hz.1
    have h2 : T z.2 ∈ cutCell (timeEnergy w) (n+1) (2*i+1) := hz.2
    rw [cell_left] at h1
    rw [cell_right] at h2
    exact ne_of_lt (lt_of_le_of_lt h1.2 h2.2)
  have h1 : (∫⁻ z, ‖K z‖ₑ^2 ∂(σ.restrict L).prod (σ.restrict R)) ≤
      ∫⁻ z : X×X, ENNReal.ofReal (D^2)*ENNReal.ofReal (|T z.2-T z.1|⁻¹)
        ∂(σ.restrict L).prod (σ.restrict R) := by
    apply lintegral_mono_ae
    filter_upwards [hdif] with z hz
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _) 2,← ENNReal.ofReal_mul (sq_nonneg D)]
    exact ENNReal.ofReal_le_ofReal (hdom z hz)
  apply h1.trans
  have hk : Measurable (fun z : X×X => ENNReal.ofReal (|T z.2-T z.1|⁻¹)) := by fun_prop
  rw [lintegral_const_mul _ hk]
  have hpres := (timeCell_preserving σ T hT hMarginal (n+1) (2*i)).prod
    (timeCell_preserving σ T hT hMarginal (n+1) (2*i+1))
  have hh := hpres.lintegral_comp (f:=fun z:ℝ×ℝ=>ENNReal.ofReal (|z.2-z.1|⁻¹)) (by fun_prop)
  change (∫⁻ z : X×X, ENNReal.ofReal (|T z.2-T z.1|⁻¹) ∂(σ.restrict L).prod (σ.restrict R)) = _ at hh
  rw [hh,blockBound,mul_assoc]
  exact mul_le_mul_left' (dyadic_weighted_cut hw hw0 n i hi) _

include hT hw hw0 hMarginal hK hdom in
/-- Reverse cross rectangle, same bound (no symmetry imposed on kernel). -/
theorem actual_right_block_hs (n i : ℕ) (hi : i<2^n) :
    (∫⁻ z in pairRight T (w:=w) n i, ‖K z‖ₑ^2 ∂σ.prod σ) ≤ blockBound (w:=w) D n := by
  have hK' : Measurable (fun z:X×X=>K z.swap) := hK.comp measurable_swap
  have hdom' : ∀ z:X×X,T z.1≠T z.2→‖K z.swap‖^2≤D^2*|T z.2-T z.1|⁻¹ := by
    intro z hz
    have h := hdom z.swap (by simpa using hz.symm)
    simpa [abs_sub_comm] using h
  have h := actual_left_block_hs σ T hT hw hw0 hMarginal D (fun z=>K z.swap) hdom' n i hi
  let L := spaceCell T (w:=w) (n+1) (2*i)
  let R := spaceCell T (w:=w) (n+1) (2*i+1)
  change (∫⁻ z, ‖K z‖ₑ^2 ∂(σ.prod σ).restrict (R×ˢL)) ≤ _
  change (∫⁻ z, ‖K z.swap‖ₑ^2 ∂(σ.prod σ).restrict (L×ˢR)) ≤ _ at h
  rw [← Measure.prod_restrict] at h
  rw [← Measure.prod_restrict]
  rw [← (Measure.measurePreserving_swap (μ:=σ.restrict L) (ν:=σ.restrict R)).lintegral_comp
    (show Measurable (fun z:X×X=>‖K z‖ₑ^2) by fun_prop)]
  exact h

end
end R367
