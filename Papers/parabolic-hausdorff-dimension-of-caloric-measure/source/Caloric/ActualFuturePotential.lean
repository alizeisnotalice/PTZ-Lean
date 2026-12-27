import Caloric.ActualHeatSemigroup

/-! True future potential of a finite source measure. Deterministic
transition loses precisely the source times that have been passed.
This supports optional stopping by discrete telescoping and genuine
Gaussian tail errors rather than assuming a martingale or heat PDE.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory

def futurePotentialWeight {n : ℕ} (μ : Measure (SpaceTime n)) (x : Spatial n) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ w,heatWeight (w.1-x) (timeValue w.2-t) ∂μ

theorem futurePotential_joint_measurable {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ] :
    Measurable (fun z : Spatial n×ℝ=>futurePotentialWeight μ z.1 z.2) := by
  let F (p : (Spatial n×ℝ)×SpaceTime n) :=
    heatWeight (p.2.1-p.1.1) (timeValue p.2.2-p.1.2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    ((measurable_snd.fst.sub measurable_fst.fst).prodMk
      ((continuous_timeValue.measurable.comp measurable_snd.snd).sub measurable_fst.snd)))
  change Measurable (fun z=>∫⁻ w,F (z,w) ∂μ)
  exact hF.lintegral_prod_right'

theorem futurePotential_slice_measurable {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ] (t : ℝ) :
    Measurable (fun x=>futurePotentialWeight μ x t) := by
  let F (z : Spatial n×ℝ) := futurePotentialWeight μ z.1 z.2
  let g (x : Spatial n) : Spatial n×ℝ := (x,t)
  have hF : Measurable F := futurePotential_joint_measurable
  have hg : Measurable g := measurable_id.prodMk measurable_const
  change Measurable (F∘g)
  exact hF.comp hg

def passedSource {n : ℕ} (t : ℝ) (h : ℝ≥0) : Set (SpaceTime n) :=
  {w | timeValue w.2≤t+(h:ℝ)}

theorem passedSource_measurable {n : ℕ} (t : ℝ) (h : ℝ≥0) :
    MeasurableSet (passedSource (n:=n) t h) :=
  measurableSet_le (continuous_timeValue.measurable.comp measurable_snd) measurable_const

/-- Exact deterministic conditional loss law for the physical
future potential. All source times equal to the next deterministic
clock are included in the loss because the lag-zero kernel vanishes.
This theorem is ENNReal-valued and does not assume finiteness of the
potential or absent temporal atoms. -/
theorem futurePotential_transition {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ]
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) :
    (∫⁻ p : SpatialPath n,futurePotentialWeight μ (physicalPos x h p) (t+(h:ℝ)) ∂wienerMeasure n)=
      ∫⁻ w in (passedSource t h)ᶜ,heatWeight (w.1-x) (timeValue w.2-t) ∂μ := by
  let F (y : Spatial n) := futurePotentialWeight μ y (t+(h:ℝ))
  have hF : Measurable F := futurePotential_slice_measurable _
  change (∫⁻ p : SpatialPath n,F (physicalPos x h p) ∂wienerMeasure n)=_
  rw [heatExpectation_lintegral x hh hF]
  let K (p : Spatial n×SpaceTime n) :=
    heatWeight (p.1-x) (h:ℝ)*heatWeight (p.2.1-p.1) (timeValue p.2.2-(t+(h:ℝ)))
  have hK : Measurable K := by
    let G (p : Spatial n×SpaceTime n) := heatWeight (p.1-x) (h:ℝ)
    let H (p : Spatial n×SpaceTime n) := heatWeight (p.2.1-p.1) (timeValue p.2.2-(t+(h:ℝ)))
    have hg : Measurable G := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
        ((measurable_fst.sub measurable_const).prodMk measurable_const))
    have hh' : Measurable H := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
        ((measurable_snd.fst.sub measurable_fst).prodMk
          ((continuous_timeValue.measurable.comp measurable_snd.snd).sub_const _)))
    change Measurable (G*H)
    exact hg.mul hh'
  have hOuter (y : Spatial n) : ENNReal.ofReal (heatKernel (y-x) (h:ℝ))*F y=
      ∫⁻ w,K (y,w) ∂μ := by
    let G (w : SpaceTime n) := heatWeight (w.1-y) (timeValue w.2-(t+(h:ℝ)))
    have hg : Measurable G := ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_fst.sub measurable_const).prodMk
        ((continuous_timeValue.measurable.comp measurable_snd).sub_const _)))
    change ENNReal.ofReal (heatKernel (y-x) (h:ℝ))*(∫⁻ w,G w ∂μ)=
      ∫⁻ w,ENNReal.ofReal (heatKernel (y-x) (h:ℝ))*G w ∂μ
    exact (lintegral_const_mul _ hg).symm
  simp_rw [hOuter]
  rw [lintegral_lintegral_swap hK.aemeasurable]
  rw [←lintegral_indicator (passedSource_measurable (n:=n) t h).compl]
  apply lintegral_congr
  intro w
  by_cases hw : timeValue w.2>t+(h:ℝ)
  · have hlag : 0<timeValue w.2-(t+(h:ℝ)) := sub_pos.mpr hw
    have hpositive : 0<(h:ℝ) := by exact_mod_cast hh
    have hR := heatKernel_shifted_semigroup x w.1 hpositive hlag
    have hEq : (h:ℝ)+(timeValue w.2-(t+(h:ℝ)))=timeValue w.2-t := by ring
    rw [hEq] at hR
    rw [indicator_of_mem (show w∈(passedSource t h)ᶜ from not_le.mpr hw)]
    exact hR
  · have hlag : ¬0<timeValue w.2-(t+(h:ℝ)) := by linarith
    rw [indicator_of_notMem (show w∉(passedSource t h)ᶜ from not_not_intro (le_of_not_gt hw))]
    simp [K,heatWeight,heatKernel,hw]

/-- True additive decomposition of the potential into expected next
position value and exact intervening nonnegative source mass. This
is the semigroup identity in a form suitable for finite-grid
stopping and passage to the limit. -/
theorem futurePotential_loss {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ]
    (x : Spatial n) (t : ℝ) {h : ℝ≥0} (hh : 0<h) :
    futurePotentialWeight μ x t=
      (∫⁻ p : SpatialPath n,futurePotentialWeight μ (physicalPos x h p) (t+(h:ℝ)) ∂wienerMeasure n)+
        ∫⁻ w in passedSource t h,heatWeight (w.1-x) (timeValue w.2-t) ∂μ := by
  rw [futurePotential_transition x t hh]
  unfold futurePotentialWeight
  rw [←lintegral_add_measure,add_comm (μ.restrict (passedSource t h)ᶜ),
    Measure.restrict_add_restrict_compl (passedSource_measurable t h)]

end Caloric.Actual
