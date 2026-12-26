import AcuteSets.ExteriorLaw
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace Pointwise ENNReal Topology BigOperators
variable {n m : ℕ}

def expExteriorDensity : ℝ→ℝ≥0∞ :=
  (Ioi (0:ℝ)).indicator (fun s=>ENNReal.ofReal (Real.exp s))

theorem expExteriorDensity_measurable : Measurable expExteriorDensity :=
  Real.continuous_exp.measurable.ennreal_ofReal.indicator measurableSet_Ioi

theorem expExteriorDensity_interval {a b : ℝ} (hab : a<b) :
    (volume.withDensity expExteriorDensity) (Ioc a b)=ENNReal.ofReal (Real.exp (max b 0)-Real.exp (max a 0)) := by
  rw [withDensity_apply _ measurableSet_Ioc,expExteriorDensity,lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi]
  by_cases hb : 0≤b
  · rw [max_eq_left hb]
    have hle : max a 0≤b := max_le hab.le hb
    have hi : IntegrableOn Real.exp (Ioc (max a 0) b) volume := (intervalIntegral.intervalIntegrable_exp (a:=max a 0) (b:=b) (μ:=volume)).1
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>(Real.exp_pos _).le),
      ←intervalIntegral.integral_of_le hle,integral_exp]
  · have hb' := le_of_not_ge hb
    rw [max_eq_right hb',max_eq_right (hab.le.trans hb'),sub_self,ENNReal.ofReal_zero]
    have he : Ioc (0:ℝ) b=∅ := Ioc_eq_empty (not_lt_of_ge hb')
    rw [he,Measure.restrict_empty,lintegral_zero_measure]

def expClampedStieltjes : StieltjesFunction where
  toFun s := Real.exp (max s 0)
  mono' := fun a b hab=>Real.exp_le_exp.mpr (max_le_max_right _ hab)
  right_continuous' x := (Real.continuous_exp.comp (continuous_id.max continuous_const)).continuousAt.continuousWithinAt

theorem expClampedStieltjes_measure :
    expClampedStieltjes.measure=volume.withDensity expExteriorDensity := by
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [expClampedStieltjes.measure_Ioc,expExteriorDensity_interval hab]
  rfl

/-- General continuous clamp from a nonnegative-parameter monotone
family whose increments are bounded by exp's increments. -/
theorem clampedVolume_continuous (V : ℝ→ℝ)
    (hm : ∀ {a b},0≤a→a≤b→V a≤V b)
    (hi : ∀ {a b},0≤a→a≤b→V b-V a≤Real.exp b-Real.exp a) :
    Continuous (fun s=>V (max s 0)) := by
  have hc : Continuous (fun s : ℝ=>Real.exp (max s 0)) := Real.continuous_exp.comp (continuous_id.max continuous_const)
  have hdist (x y : ℝ) : dist (V (max x 0)) (V (max y 0))≤dist (Real.exp (max x 0)) (Real.exp (max y 0)) := by
    rcases le_total x y with h|h
    · have hxy := max_le_max_right (0:ℝ) h
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hm (le_max_right _ _) hxy)),
        abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy))]
      linarith [hi (le_max_right (a:=x) (b:=0)) hxy]
    · have hxy := max_le_max_right (0:ℝ) h
      rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm (le_max_right _ _) hxy)),
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
      exact hi (le_max_right _ _) hxy
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro e he
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp hc.continuousAt e he
  exact ⟨d,hd,fun y hy=>(hdist y x).trans_lt (hh hy)⟩

/-- Difference of exponential upper CDF and actual parallel-volume
function is a monotone continuous Stieltjes function. It provides an
explicit positive residual measure on the entire real axis. -/
def exteriorResidual (V : ℝ→ℝ)
    (hm : ∀ {a b},0≤a→a≤b→V a≤V b)
    (hi : ∀ {a b},0≤a→a≤b→V b-V a≤Real.exp b-Real.exp a) : StieltjesFunction where
  toFun s := Real.exp (max s 0)-V (max s 0)
  mono' := by
    intro a b hab
    have hh := hi (le_max_right (a:=a) (b:=0)) (max_le_max_right (0:ℝ) hab)
    change Real.exp (max a 0)-V (max a 0)≤Real.exp (max b 0)-V (max b 0)
    linarith
  right_continuous' x :=
    ((Real.continuous_exp.comp (continuous_id.max continuous_const)).sub (clampedVolume_continuous V hm hi)).continuousAt.continuousWithinAt

/-- The exterior law is truly dominated as a measure (not merely on
intervals). The positive residual Stieltjes measure closes the
measure-uniqueness step. -/
theorem actual_exterior_measure_le (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hpos : 0<volume.real (halfspaceBody N b)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    exteriorDistanceLaw (halfspaceBody N b)≤volume.withDensity expExteriorDensity := by
  let C := halfspaceBody N b
  let V := exteriorFraction C
  let G := exteriorResidual V (exteriorFraction_mono hC hpos)
    (exteriorFraction_increment N b hN hC hb hpos hp B hB hA)
  have heq : expClampedStieltjes.measure=exteriorDistanceLaw C+G.measure := by
    apply Measure.ext_of_Ioc
    intro a b hab
    rw [Measure.add_apply,exteriorDistanceLaw_interval hC hpos hab,G.measure_Ioc,expClampedStieltjes.measure_Ioc]
    have hmono : 0≤V (max b 0)-V (max a 0) := sub_nonneg.mpr (exteriorFraction_mono hC hpos (le_max_right _ _) (max_le_max_right _ hab.le))
    rw [←ENNReal.ofReal_add hmono (sub_nonneg.mpr (G.mono' hab.le))]
    congr 1
    change Real.exp (max b 0)-Real.exp (max a 0)=
      V (max b 0)-V (max a 0)+(Real.exp (max b 0)-V (max b 0)-(Real.exp (max a 0)-V (max a 0)))
    ring
  change exteriorDistanceLaw C≤volume.withDensity expExteriorDensity
  rw [←expClampedStieltjes_measure,heq]
  exact Measure.le_add_right le_rfl

/-- Literal exterior density: the actual pushforward has a measurable
Radon–Nikodym density, bounded almost everywhere by exp(s) on s>0
(and zero on the negative half-line). -/
theorem actual_exterior_distance_density (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hpos : 0<volume.real (halfspaceBody N b)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) :
    ∃ g : ℝ→ℝ≥0∞,Measurable g ∧ exteriorDistanceLaw (halfspaceBody N b)=volume.withDensity g ∧
      g≤ᵐ[(volume : Measure ℝ)] expExteriorDensity := by
  let μ := exteriorDistanceLaw (halfspaceBody N b)
  let ν := (volume : Measure ℝ).withDensity expExteriorDensity
  letI : IsLocallyFiniteMeasure ν := by
    change IsLocallyFiniteMeasure (volume.withDensity expExteriorDensity)
    rw [←expClampedStieltjes_measure]
    infer_instance
  have hle : μ≤ν := actual_exterior_measure_le N b hN hC hb hpos hp B hB hA
  letI : SigmaFinite μ := Measure.sigmaFinite_of_le ν hle
  have hac : μ≪(volume : Measure ℝ) := (Measure.absolutelyContinuous_of_le hle).trans (withDensity_absolutelyContinuous _ _)
  let g := μ.rnDeriv volume
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hg : volume.withDensity g=μ := Measure.withDensity_rnDeriv_eq _ _ hac
  refine ⟨g,hgm,hg.symm,?_⟩
  -- The min-density measure is sandwiched between μ and itself.
  let f := fun s=>min (g s) (expExteriorDensity s)
  have hfm : Measurable f := hgm.min expExteriorDensity_measurable
  have hwith : volume.withDensity f=volume.withDensity g := by
    apply le_antisymm
    · exact withDensity_mono (ae_of_all _ fun x=>min_le_left _ _)
    · -- Use the measurable partition where g≤exp and its complement.
      apply Measure.le_iff.mpr
      intro s hs
      let E := {x | g x≤expExteriorDensity x}
      have hE : MeasurableSet E := measurableSet_le hgm expExteriorDensity_measurable
      have hs1 : MeasurableSet (s∩E) := hs.inter hE
      have hs2 : MeasurableSet (s\E) := hs.diff hE
      have hdis : Disjoint (s∩E) (s\E) := disjoint_sdiff_right.mono_left inter_subset_right
      have hu : (s∩E)∪(s\E)=s := inter_union_diff _ _
      have h1 : (volume.withDensity g) (s∩E)=(volume.withDensity f) (s∩E) := by
        rw [withDensity_apply _ hs1,withDensity_apply _ hs1]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hs1] with x hx
        exact (min_eq_left hx.2).symm
      have h2 : ν (s\E)=(volume.withDensity f) (s\E) := by
        change (volume.withDensity expExteriorDensity) (s\E)=_
        rw [withDensity_apply _ hs2,withDensity_apply _ hs2]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hs2] with x hx
        exact (min_eq_right (le_of_not_ge hx.2)).symm
      rw [←hu,measure_union hdis hs2,measure_union hdis hs2,h1,←h2]
      exact add_le_add_left (by rw [hg];exact Measure.le_iff'.mp hle (s\E)) _
  have hae := (withDensity_eq_iff_of_sigmaFinite hfm.aemeasurable hgm.aemeasurable).mp hwith
  filter_upwards [hae] with x hx
  exact hx.symm.trans_le (min_le_right _ _)

end AcuteSets
