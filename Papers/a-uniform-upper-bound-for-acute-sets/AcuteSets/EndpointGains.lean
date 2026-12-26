import AcuteSets.ExclusionTonelli

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000
attribute [local irreducible] outBand inBand apertureBeta
variable {n m : ℕ}

def outGain (μ : Measure ℝ) (t h b : ℝ) : ℝ≥0∞ := ∫⁻ r,outBand t h b r ∂μ
def inGain (μ : Measure ℝ) (t h b : ℝ) : ℝ≥0∞ := ∫⁻ r,inBand t h b r ∂μ

def totalOutGain (μ : Measure ℝ) (ρ t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ f in Icc (1/2:ℝ) ρ,outGain μ t h (apertureBeta f)

def totalInGain (μ : Measure ℝ) (ρ t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ f in Icc (1/2:ℝ) ρ,inGain μ t h (apertureBeta f)

theorem outGain_measurable (μ : Measure ℝ) [SFinite μ] (t h : ℝ) :
    Measurable (outGain μ t h) := (outBand_measurable t h).lintegral_prod_right' (ν:=μ)

theorem inGain_measurable (μ : Measure ℝ) [SFinite μ] (t h : ℝ) :
    Measurable (inGain μ t h) := (inBand_measurable t h).lintegral_prod_right' (ν:=μ)

theorem totalOutGain_swap (μ : Measure ℝ) [SFinite μ] (ρ t h : ℝ) :
    totalOutGain μ ρ t h=∫⁻ r,(∫⁻ f in Icc (1/2:ℝ) ρ,outBand t h (apertureBeta f) r) ∂μ := by
  have hg : Measurable (fun p : ℝ×ℝ=>(apertureBeta p.1,p.2)) := (apertureBeta_measurable.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable (fun p : ℝ×ℝ=>outBand t h (apertureBeta p.1) p.2) := by
    change Measurable ((fun q : ℝ×ℝ=>outBand t h q.1 q.2) ∘ (fun p : ℝ×ℝ=>(apertureBeta p.1,p.2)))
    exact (outBand_measurable t h).comp hg
  change (∫⁻ f in Icc (1/2:ℝ) ρ,∫⁻ r,outBand t h (apertureBeta f) r ∂μ)=_
  rw [←lintegral_prod (fun p : ℝ×ℝ=>outBand t h (apertureBeta p.1) p.2) hf.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]

theorem totalInGain_swap (μ : Measure ℝ) [SFinite μ] (ρ t h : ℝ) :
    totalInGain μ ρ t h=∫⁻ r,(∫⁻ f in Icc (1/2:ℝ) ρ,inBand t h (apertureBeta f) r) ∂μ := by
  have hg : Measurable (fun p : ℝ×ℝ=>(apertureBeta p.1,p.2)) := (apertureBeta_measurable.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable (fun p : ℝ×ℝ=>inBand t h (apertureBeta p.1) p.2) := by
    change Measurable ((fun q : ℝ×ℝ=>inBand t h q.1 q.2) ∘ (fun p : ℝ×ℝ=>(apertureBeta p.1,p.2)))
    exact (inBand_measurable t h).comp hg
  change (∫⁻ f in Icc (1/2:ℝ) ρ,∫⁻ r,inBand t h (apertureBeta f) r ∂μ)=_
  rw [←lintegral_prod (fun p : ℝ×ℝ=>inBand t h (apertureBeta p.1) p.2) hf.aemeasurable,lintegral_prod_symm _ hf.aemeasurable]

/-- Genuine projected base point and actual tangent radius in the
i-th normal chart, defined measurably on all of ambient space. -/
def normalBasePoint (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1)) (x : Point (n+1)) :=
  x+slack N b i x • N i

def normalRadius (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (x : Point (n+1)) :=
  tangentRadius N b i hne (normalBasePoint N b i x)

theorem normalRadius_continuous (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) : Continuous (normalRadius N b i hne) := by
  exact (tangentRadius_continuous N b i hne).comp
    (continuous_id.add ((continuous_const.sub (continuous_const.inner continuous_id)).smul continuous_const))

def outerCharge (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1)) : ℝ≥0∞ :=
  if h< -slack N b i x then Qe t (-slack N b i x)*
    ENNReal.ofReal (excludedMass ρ (-slack N b i x-h) (normalRadius N b i hne x)) else 0

def innerCharge (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1)) : ℝ≥0∞ :=
  if slack N b i x<h then Qe t (slack N b i x)*
    ENNReal.ofReal (excludedMass ρ (h-slack N b i x) (max (normalRadius N b i hne x-h) 0)) else 0

theorem outerCharge_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (ρ t h : ℝ) : Measurable (outerCharge N b i hne ρ t h) := by
  have hs : Measurable (slack N b i) := (continuous_const.sub (continuous_const.inner continuous_id)).measurable
  have hr := (normalRadius_continuous N b i hne).measurable
  exact ((Qe_measurable t).comp hs.neg |>.mul
    (((excludedMass_measurable ρ).comp ((hs.neg.sub_const h).prodMk hr)).ennreal_ofReal)).piecewise
    (measurableSet_lt measurable_const hs.neg) measurable_const

theorem innerCharge_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (i : Fin (m+1))
    (hne : (positiveCoeffs N i).Nonempty) (ρ t h : ℝ) : Measurable (innerCharge N b i hne ρ t h) := by
  have hs : Measurable (slack N b i) := (continuous_const.sub (continuous_const.inner continuous_id)).measurable
  have hr := (normalRadius_continuous N b i hne).measurable
  exact ((Qe_measurable t).comp hs |>.mul
    (((excludedMass_measurable ρ).comp ((measurable_const.sub hs).prodMk ((hr.sub_const h).max measurable_const))).ennreal_ofReal)).piecewise
    (measurableSet_lt hs measurable_const) measurable_const

theorem normalChart_slack_base (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (i : Fin (m+1)) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i)
    (u : ℝ) (z : R193.Actual.RealCoords n) :
    slack N b i (facetPoint B (b i) z-u • N i)=u ∧
    normalBasePoint N b i (facetPoint B (b i) z-u • N i)=facetPoint B (b i) z := by
  have he : facetPoint B (b i) z-u • N i=facetNormalMap B (b i) (u,z) := by rw [facetNormalMap_eq,hB]
  have hs : slack N b i (facetNormalMap B (b i) (u,z))=u := by
    unfold slack; rw [←hB];exact facetNormalMap_slack B (b i) u z
  rw [he,hs]
  refine ⟨rfl,?_⟩
  rw [normalBasePoint,hs,facetNormalMap_eq,hB]
  module

theorem outerCharge_chart (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty)
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) (ρ t h : ℝ) (hh : 0<h) :
    (∫⁻ x in outwardRegion N b i,outerCharge N b i hne ρ t h x)=
      ∫⁻ z in facetBase N b i B,∫⁻ f in Icc (1/2:ℝ) ρ,outBand t h (apertureBeta f) (facetRadius N b i hne B z) := by
  rw [outward_chart_lintegral N b i B hB _ (outerCharge_measurable N b i hne ρ t h)]
  apply lintegral_congr
  intro z
  rw [←outer_exclusion_tonelli ρ t h (facetRadius N b i hne B z) hh]
  apply lintegral_congr
  intro s
  have hs := normalChart_slack_base N b i B hB (-s) z
  rw [neg_smul,sub_neg_eq_add] at hs
  unfold outerCharge normalRadius
  rw [hs.1,hs.2,neg_neg]
  rfl

theorem innerCharge_chart (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (i : Fin (m+1)) (hne : (positiveCoeffs N i).Nonempty)
    (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : B 0=N i) (ρ t h : ℝ) (hh : 0<h) :
    (∫⁻ x in nearestRegion N b i,innerCharge N b i hne ρ t h x)=
      ∫⁻ z in facetBase N b i B,∫⁻ f in Icc (1/2:ℝ) ρ,inBand t h (apertureBeta f) (facetRadius N b i hne B z) := by
  rw [inward_chart_lintegral N b hN hC i hne B hB _ (innerCharge_measurable N b i hne ρ t h)]
  apply lintegral_congr
  intro z
  rw [←inner_exclusion_tonelli ρ t h (facetRadius N b i hne B z) hh,
    Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ:=(volume:Measure ℝ))).symm]
  apply lintegral_congr
  intro u
  have hs := normalChart_slack_base N b i B hB u z
  unfold innerCharge normalRadius
  rw [hs.1,hs.2]
  rfl

/-- The true exterior subtraction term is exactly the surface-law gain
in the original interval of endpoint mass thresholds. -/
theorem totalOutGain_actual (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    [SFinite (radiusLaw N b hne B)] (ρ t h : ℝ) (hh : 0<h) :
    totalOutGain (radiusLaw N b hne B) ρ t h=(volume (halfspaceBody N b))⁻¹*
      ∑ i,∫⁻ x in outwardRegion N b i,outerCharge N b i (hne i) ρ t h x := by
  rw [totalOutGain_swap]
  have hg : Measurable (fun p : ℝ×ℝ=>(apertureBeta p.2,p.1)) := (apertureBeta_measurable.comp measurable_snd).prodMk measurable_fst
  have hf : Measurable (fun p : ℝ×ℝ=>outBand t h (apertureBeta p.2) p.1) := by
    change Measurable ((fun q : ℝ×ℝ=>outBand t h q.1 q.2) ∘ (fun p : ℝ×ℝ=>(apertureBeta p.2,p.1)))
    exact (outBand_measurable t h).comp hg
  have hm := hf.lintegral_prod_right' (ν:=(volume : Measure ℝ).restrict (Icc (1/2) ρ))
  change Measurable (fun r : ℝ=>∫⁻ f in Icc (1/2:ℝ) ρ,outBand t h (apertureBeta f) r) at hm
  rw [radiusLaw_lintegral N b hne B _ hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (outerCharge_chart N b i (hne i) (B i) (hB i) ρ t h hh).symm

theorem totalInGain_actual (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    [SFinite (radiusLaw N b hne B)] (ρ t h : ℝ) (hh : 0<h) :
    totalInGain (radiusLaw N b hne B) ρ t h=(volume (halfspaceBody N b))⁻¹*
      ∑ i,∫⁻ x in nearestRegion N b i,innerCharge N b i (hne i) ρ t h x := by
  rw [totalInGain_swap]
  have hg : Measurable (fun p : ℝ×ℝ=>(apertureBeta p.2,p.1)) := (apertureBeta_measurable.comp measurable_snd).prodMk measurable_fst
  have hf : Measurable (fun p : ℝ×ℝ=>inBand t h (apertureBeta p.2) p.1) := by
    change Measurable ((fun q : ℝ×ℝ=>inBand t h q.1 q.2) ∘ (fun p : ℝ×ℝ=>(apertureBeta p.2,p.1)))
    exact (inBand_measurable t h).comp hg
  have hm := hf.lintegral_prod_right' (ν:=(volume : Measure ℝ).restrict (Icc (1/2) ρ))
  change Measurable (fun r : ℝ=>∫⁻ f in Icc (1/2:ℝ) ρ,inBand t h (apertureBeta f) r) at hm
  rw [radiusLaw_lintegral N b hne B _ hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (innerCharge_chart N b hN hC i (hne i) (B i) (hB i) ρ t h hh).symm

end AcuteSets
