import Caloric.ActualWienerReverse
import Caloric.ActualJointExit
import Mathlib.MeasureTheory.Group.LIntegral

/-! Actual reversible Lebesgue-Wiener path transport. It gives the
adjoint identity for arbitrary open spacetime domains, including the
genuine moving renewal target. Only subsequent endpoint-zero-mass
steps specialize it to the source's spatial null Cantor target. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def reverseClock : Clock→Clock
  | .forward=>.backward
  | .backward=>.forward

theorem reverseClock_time {T u : ℝ≥0} (hu : u≤T) (c : Clock) (s : ℝ) :
    clockTime (reverseClock c) (clockTime c s T) u=clockTime c s (T-u) := by
  cases c <;> simp only [reverseClock,clockTime,NNReal.coe_sub hu] <;> ring

def reverseInitial {n : ℕ} (T : ℝ≥0) (w : Spatial n×SpatialPath n) :
    Spatial n×SpatialPath n :=
  (w.1+√(2:ℝ) • w.2 T,spatialPathReverseAt T w.2)

theorem reverseInitial_measurable {n : ℕ} (T : ℝ≥0) :
    Measurable (@reverseInitial n T) :=
  (measurable_fst.add (((ContinuousMap.measurable_eval T).comp measurable_snd).const_smul
      (√(2:ℝ)))).prodMk ((spatialPathReverseAt_measurable T).comp measurable_snd)

/-- Exact joint transport preserving the infinite stationary reference
measure on starts and continuous paths. Haar translation is used
before reversing the Wiener path; independence of endpoint and path
is neither valid nor assumed. -/
theorem reverseInitial_preserves {n : ℕ} (T : ℝ≥0) :
    Measure.map (reverseInitial T) ((volume : Measure (Spatial n)).prod (wienerMeasure n))=
      (volume : Measure (Spatial n)).prod (wienerMeasure n) := by
  let W := wienerMeasure n
  let V : Measure (Spatial n) := volume
  let R := @reverseInitial n T
  change Measure.map R (V.prod W)=V.prod W
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (reverseInitial_measurable T)]
  change (∫⁻ w,(f∘R) w ∂V.prod W)=_
  rw [lintegral_prod _ (hf.comp (reverseInitial_measurable T)).aemeasurable,
    lintegral_prod _ hf.aemeasurable]
  have hM1 : AEMeasurable (Function.uncurry (fun (x:Spatial n) (p:SpatialPath n)=>(f∘R) (x,p))) (V.prod W) :=
    (hf.comp (reverseInitial_measurable T)).aemeasurable
  have hM2 : AEMeasurable (Function.uncurry (fun (x:Spatial n) (p:SpatialPath n)=>f (x,p))) (V.prod W) :=
    hf.aemeasurable
  rw [lintegral_lintegral_swap hM1,lintegral_lintegral_swap hM2]
  let H (p : SpatialPath n) := ∫⁻ x,f (x,p) ∂V
  have hH : Measurable H := hf.lintegral_prod_left'
  have hEq (p : SpatialPath n) : (∫⁻ x,f (R (x,p)) ∂V)=H (spatialPathReverseAt T p) := by
    change (∫⁻ x,f (x+√(2:ℝ) • p T,spatialPathReverseAt T p) ∂V)=_
    exact lintegral_add_right_eq_self (fun x=>f (x,spatialPathReverseAt T p)) _
  change (∫⁻ p,∫⁻ x,f (R (x,p)) ∂V ∂W)=∫⁻ p,H p ∂W
  simp_rw [hEq]
  change (∫⁻ p,H (spatialPathReverseAt T p) ∂W)=_
  rw [←lintegral_map hH (spatialPathReverseAt_measurable T),
    actual_wiener_reverseAt (wienerLaw_actual n)]

theorem reversed_trajectory {n : ℕ} (T : ℝ≥0) (c : Clock) (s : ℝ)
    (x : Spatial n) (p : SpatialPath n) {u : ℝ≥0} (hu : u≤T) :
    trajectory (reverseClock c) (trajectory c (x,timeMake s) p T)
        (spatialPathReverseAt T p) u=trajectory c (x,timeMake s) p (T-u) := by
  apply Prod.ext
  · simp only [trajectory,spatialPathReverseAt_apply_le hu,smul_sub]
    abel
  · simp only [trajectory,timeValue_make,reverseClock_time hu]

theorem strictSurvives_iff {n : ℕ} {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω)
    (c : Clock) (s : ℝ) (T : ℝ≥0) (x : Spatial n) (p : SpatialPath n) :
    (T:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p ↔
      ∀ u≤T,trajectory c (x,timeMake s) p u∈Ω := by
  rw [←not_le,exitTime_le_iff_hit hΩ]
  simp [hitTimes]

theorem strictSurvives_reverse_iff {n : ℕ} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) (s : ℝ) (T : ℝ≥0)
    (x : Spatial n) (p : SpatialPath n) :
    (T:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p ↔
      (T:ℝ≥0∞)<exitTime (reverseClock c) Ω
        ((reverseInitial T (x,p)).1,timeMake (clockTime c s T))
        (reverseInitial T (x,p)).2 := by
  rw [strictSurvives_iff hΩ,strictSurvives_iff hΩ]
  change (∀ u≤T,trajectory c (x,timeMake s) p u∈Ω) ↔
    (∀ u≤T,trajectory (reverseClock c) (trajectory c (x,timeMake s) p T)
      (spatialPathReverseAt T p) u∈Ω)
  constructor
  · intro h u hu
    rw [reversed_trajectory T c s x p hu]
    exact h _ tsub_le_self
  · intro h u hu
    have hh := h (T-u) tsub_le_self
    rw [reversed_trajectory T c s x p (tsub_le_self : T-u≤T),
      tsub_tsub_cancel_of_le hu] at hh
    exact hh

def strictSurvivalWeight {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n))
    (s : ℝ) (T : ℝ≥0) (w : Spatial n×SpatialPath n) : ℝ≥0∞ :=
  if (T:ℝ≥0∞)<exitTime c Ω (w.1,timeMake s) w.2 then 1 else 0

theorem strictSurvivalWeight_measurable {n : ℕ} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) (s : ℝ) (T : ℝ≥0) :
    Measurable (strictSurvivalWeight c Ω s T) := by
  let F (w : Spatial n×SpatialPath n) := ((w.1,timeMake s),w.2)
  have hF : Measurable F := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  let τ (z:SpaceTime n×SpatialPath n) := exitTime c Ω z.1 z.2
  have hτ : Measurable τ := actual_exitTime_joint_measurable (c:=c) hΩ
  have hτF : Measurable (τ∘F) := hτ.comp hF
  change Measurable (fun w=>if (T:ℝ≥0∞)<(τ∘F) w then (1:ℝ≥0∞) else 0)
  exact Measurable.ite (measurableSet_lt measurable_const hτF) measurable_const measurable_const

def survivalPairTest {n : ℕ} (c : Clock) (Ω : Set (SpaceTime n)) (s : ℝ)
    (T : ℝ≥0) (f g : Spatial n→ℝ≥0∞) (w : Spatial n×SpatialPath n) : ℝ≥0∞ :=
  f w.1 * strictSurvivalWeight c Ω s T w * g (reverseInitial T w).1

theorem survivalPairTest_measurable {n : ℕ} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) (s : ℝ) (T : ℝ≥0)
    {f g : Spatial n→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (survivalPairTest c Ω s T f g) := by
  exact ((hf.comp measurable_fst).mul (strictSurvivalWeight_measurable hΩ c s T)).mul
    (hg.comp (reverseInitial_measurable T).fst)

/-- Literal killed Brownian forward/backward adjoint identity on
actual paths, with both endpoints retained. No assumed transition
kernel symmetry. -/
theorem actual_survival_reversal {n : ℕ} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) (s : ℝ) (T : ℝ≥0)
    {f g : Spatial n→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w,survivalPairTest c Ω s T f g w ∂(volume.prod (wienerMeasure n)))=
      ∫⁻ w,survivalPairTest (reverseClock c) Ω (clockTime c s T) T g f w
        ∂(volume.prod (wienerMeasure n)) := by
  let μ := (volume : Measure (Spatial n)).prod (wienerMeasure n)
  let R := @reverseInitial n T
  let H := survivalPairTest (reverseClock c) Ω (clockTime c s T) T g f
  have hH : Measurable H := survivalPairTest_measurable hΩ _ _ _ hg hf
  change _=∫⁻ w,H w ∂μ
  have hm : Measure.map R μ=μ := reverseInitial_preserves T
  have hIntegral : (∫⁻ w,H w ∂μ) = ∫⁻ w,H (R w) ∂μ := by
    calc
      _=∫⁻ w,H w ∂Measure.map R μ := by rw [hm]
      _=_ := lintegral_map hH (reverseInitial_measurable T)
  rw [hIntegral]
  apply lintegral_congr_ae
  have hZero : ∀ᵐ w : Spatial n×SpatialPath n ∂μ,w.2 0=0 := by
    apply (Measure.ae_prod_iff_ae_ae (p:=fun w : Spatial n×SpatialPath n=>w.2 0=0)
      (measurableSet_eq_fun ((ContinuousMap.measurable_eval (0:ℝ≥0)).comp measurable_snd)
        measurable_const)).2
    exact ae_of_all _ fun _=>wiener_zero_ae (wienerLaw_actual n)
  filter_upwards [hZero] with w hw
  rcases w with ⟨x,p⟩
  have he : (R (R (x,p))).1=x := by
    change x+√(2:ℝ) • p T+√(2:ℝ) • (spatialPathReverseAt T p) T=x
    rw [spatialPathReverseAt_apply_le le_rfl,tsub_self,hw,zero_sub,smul_neg]
    abel
  have hs := strictSurvives_reverse_iff hΩ c s T x p
  change f x*(if (T:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p then 1 else 0)*
      g (R (x,p)).1 =
    g (R (x,p)).1*(if (T:ℝ≥0∞)<exitTime (reverseClock c) Ω
      ((R (x,p)).1,timeMake (clockTime c s T)) (R (x,p)).2 then 1 else 0)*
      f (R (R (x,p))).1
  rw [he]
  by_cases h : (T:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p
  · rw [if_pos h,if_pos (hs.mp h)]
    ring
  · rw [if_neg h,if_neg (fun hc=>h (hs.mpr hc))]
    simp

end Caloric.Actual
