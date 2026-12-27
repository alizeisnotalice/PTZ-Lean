import Caloric.ActualJWExcursionComparison
import Caloric.ActualJWTwoCircleGeometry

/-! Actual global disk-replacement comparison reduces to genuinely
local killed-circle exit kernel inequalities. The exterior response
is identical before returning to the middle circle, and the two
literal local Brownian hitting kernels determine a strict contraction
for the deficit. No domain-wide or original Jones--Wolff estimate is
assumed. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Metric MeasureTheory

/-- The actual restricted first-exit law on the far circle. It
vanishes away from the middle-circle input interface. -/
def jwInnerReturn (K:Set (Spatial 2))(r R:ℝ)(x:Spatial 2):Measure (Spatial 2):=
  if x∈sphere 0 r then
    (harmonicMeasure (jwInsideDomain K R) x).restrict (sphere 0 R) else 0

/-- The common exterior first-exit law restricted to the middle
circle. It vanishes away from the far-circle input interface. -/
def jwOuterReturn (G:Set (Spatial 2))(r R:ℝ)(y:Spatial 2):Measure (Spatial 2):=
  if y∈sphere 0 R then
    (harmonicMeasure (jwOutsideDomain G r) y).restrict (sphere 0 r) else 0

theorem jwInnerReturn_finite {K:Set (Spatial 2)}(hK:IsClosed K)(r R:ℝ)(x:Spatial 2):
    IsFiniteMeasure (jwInnerReturn K r R x):=by
  unfold jwInnerReturn
  split
  · letI:=harmonicMeasure_finite (jwInsideDomain_open hK R) x
    infer_instance
  · infer_instance

theorem jwOuterReturn_finite {G:Set (Spatial 2)}(hG:IsClosed G)(r R:ℝ)(x:Spatial 2):
    IsFiniteMeasure (jwOuterReturn G r R x):=by
  unfold jwOuterReturn
  split
  · letI:=harmonicMeasure_finite (jwOutsideDomain_open hG r) x
    infer_instance
  · infer_instance

theorem jwOuterReturn_mass {G:Set (Spatial 2)}(hG:IsClosed G)(r R:ℝ)(x:Spatial 2):
    ((jwOuterReturn G r R x) univ).toReal≤1:=by
  unfold jwOuterReturn
  split
  · rw [Measure.restrict_apply_univ]
    exact jwHitProb_le_one (jwOutsideDomain_open hG r) _ _
  · simp

def jwWeightedInterface (D E S:Set (Spatial 2))(a:ℝ):Spatial 2→ℝ:=
  S.indicator (fun x=>a*jwHitProb D E x)

theorem jwWeightedInterface_nonneg (D E S:Set (Spatial 2)){a:ℝ}(ha:0≤a)
    (x:Spatial 2):0≤jwWeightedInterface D E S a x:=by
  unfold jwWeightedInterface
  by_cases hx:x∈S
  · rw [indicator_of_mem hx]
    exact mul_nonneg ha (jwHitProb_nonneg D E x)
  · simp [hx]

theorem jwWeightedInterface_le {D:Set (Spatial 2)}(hD:IsOpen D)
    (E S:Set (Spatial 2)){a:ℝ}(ha:0≤a)(x:Spatial 2):
    jwWeightedInterface D E S a x≤a:=by
  unfold jwWeightedInterface
  by_cases hx:x∈S
  · rw [indicator_of_mem hx]
    exact (mul_le_mul_of_nonneg_left (jwHitProb_le_one hD E x) ha).trans_eq
      (mul_one _)
  · simp [hx,ha]

theorem jwWeightedInterface_integrable {D E S:Set (Spatial 2)}
    (hD:IsOpen D)(hE:MeasurableSet E)(hS:MeasurableSet S){a:ℝ}(ha:0≤a)
    (μ:Measure (Spatial 2))[IsFiniteMeasure μ]:
    Integrable (jwWeightedInterface D E S a) μ:=by
  unfold jwWeightedInterface
  exact ((jwHitProb_integrable hD hE μ).const_mul a).indicator hS

theorem jwWeightedInterface_integral_restrict {D E S:Set (Spatial 2)}
    (hS:MeasurableSet S)(a:ℝ)(μ:Measure (Spatial 2)):
    (∫x,jwWeightedInterface D E S a x∂μ.restrict S)=
      a*∫ x in S,jwHitProb D E x∂μ:=by
  calc
    _=∫x in S,a*jwHitProb D E x∂μ:=
      setIntegral_congr_fun hS (fun x hx=>indicator_of_mem hx _)
    _=_:=integral_const_mul a _

/-- Actual local-to-global comparison, including all finite
external poles. K₁ and K₂ are the two true small compact
obstacles, G is the identical exterior obstacle. Inputs are
only the actual *local* killed-circle law domination and local
absorption probabilities (the analytic Green/capacity lemma);
output is the global hitting-probability inequality. -/
theorem jw_actual_two_circle_comparison
    {K₁ K₂ G E₁ E₂:Set (Spatial 2)}
    (hK₁:IsClosed K₁)(hK₂:IsClosed K₂)(hG:IsClosed G)
    (hE₁:MeasurableSet E₁)(hE₂:MeasurableSet E₂)
    {r R:ℝ}(hr:0<r)(hrR:r<R)
    (hSmall₁:K₁⊆ball 0 r)(hSmall₂:K₂⊆ball 0 r)
    (hFar:G⊆(closedBall 0 R)ᶜ)
    {a b η:ℝ}(ha:0≤a)(hb:0≤b)(hη:0<η)(hη1:η≤1)
    (hReturn:∀x∈sphere (0:Spatial 2) r,
      (harmonicMeasure (jwInsideDomain K₁ R) x).restrict (sphere 0 R)≤
      (harmonicMeasure (jwInsideDomain K₂ R) x).restrict (sphere 0 R))
    (hAbsorb:∀x∈sphere (0:Spatial 2) r,
      η≤jwHitProb (jwInsideDomain K₁ R) K₁ x)
    (hInner:∀x∈sphere (0:Spatial 2) r,
      a*jwHitProb (jwInsideDomain K₁ R) (E₁∩K₁) x≤
      b*jwHitProb (jwInsideDomain K₂ R) (E₂∩K₂) x)
    (hOuter:∀y∈jwOutsideDomain G r,
      a*jwHitProb (jwOutsideDomain G r) (E₁∩G) y≤
      b*jwHitProb (jwOutsideDomain G r) (E₂∩G) y):
    ∀ y∈jwOutsideDomain G r,
      a*jwHitProb (jwGlobalDomain K₁ G) E₁ y≤
      b*jwHitProb (jwGlobalDomain K₂ G) E₂ y:=by
  let mid:=sphere (0:Spatial 2) r
  let far:=sphere (0:Spatial 2) R
  let D₁:=jwGlobalDomain K₁ G
  let D₂:=jwGlobalDomain K₂ G
  let U₁:=jwInsideDomain K₁ R
  let U₂:=jwInsideDomain K₂ R
  let V:=jwOutsideDomain G r
  let u₁:=jwWeightedInterface D₁ E₁ mid a
  let u₂:=jwWeightedInterface D₂ E₂ mid b
  let v₁:=jwWeightedInterface D₁ E₁ far a
  let v₂:=jwWeightedInterface D₂ E₂ far b
  let p₁:=jwWeightedInterface U₁ (E₁∩K₁) mid a
  let p₂:=jwWeightedInterface U₂ (E₂∩K₂) mid b
  let q₁:=jwWeightedInterface V (E₁∩G) far a
  let q₂:=jwWeightedInterface V (E₂∩G) far b
  let T₁:=jwInnerReturn K₁ r R
  let T₂:=jwInnerReturn K₂ r R
  let S:=jwOuterReturn G r R
  have hD₁:=jwGlobalDomain_open hK₁ hG
  have hD₂:=jwGlobalDomain_open hK₂ hG
  have hT₁:∀x,IsFiniteMeasure (T₁ x):=jwInnerReturn_finite hK₁ r R
  have hT₂:∀x,IsFiniteMeasure (T₂ x):=jwInnerReturn_finite hK₂ r R
  have hS:∀y,IsFiniteMeasure (S y):=jwOuterReturn_finite hG r R
  have hEqInner (K E:Set (Spatial 2))(hK:IsClosed K)(hE:MeasurableSet E)
      (hSmall:K⊆ball 0 r)(c:ℝ)(x:Spatial 2):
      jwWeightedInterface (jwGlobalDomain K G) E mid c x=
      jwWeightedInterface (jwInsideDomain K R) (E∩K) mid c x+
      ∫ y,jwWeightedInterface (jwGlobalDomain K G) E far c y∂jwInnerReturn K r R x:=by
    by_cases hx:x∈mid
    · simp only [jwWeightedInterface,indicator_of_mem hx]
      change c*jwHitProb (jwGlobalDomain K G) E x=
        c*jwHitProb (jwInsideDomain K R) (E∩K) x+
        ∫y,jwWeightedInterface (jwGlobalDomain K G) E far c y∂jwInnerReturn K r R x
      rw [show jwInnerReturn K r R x=(harmonicMeasure (jwInsideDomain K R) x).restrict far
        from if_pos hx,jwWeightedInterface_integral_restrict isClosed_sphere.measurableSet]
      rw [jwInner_exit_split hK hG hE hSmall hFar hrR hx]
      ring
    · simp [jwWeightedInterface,jwInnerReturn,mid] at hx ⊢
      simp [hx]
  have hEqOuter (K E:Set (Spatial 2))(hK:IsClosed K)(hE:MeasurableSet E)
      (hSmall:K⊆ball 0 r)(c:ℝ)(y:Spatial 2):
      jwWeightedInterface (jwGlobalDomain K G) E far c y=
      jwWeightedInterface V (E∩G) far c y+
      ∫ x,jwWeightedInterface (jwGlobalDomain K G) E mid c x∂jwOuterReturn G r R y:=by
    by_cases hy:y∈far
    · simp only [jwWeightedInterface,indicator_of_mem hy]
      change c*jwHitProb (jwGlobalDomain K G) E y=
        c*jwHitProb V (E∩G) y+
        ∫x,jwWeightedInterface (jwGlobalDomain K G) E mid c x∂jwOuterReturn G r R y
      rw [show jwOuterReturn G r R y=(harmonicMeasure V y).restrict mid from if_pos hy,
        jwWeightedInterface_integral_restrict isClosed_sphere.measurableSet]
      rw [jwOuter_exit_split hK hG hE hr hSmall hFar hrR
        (jwOuterCircle_mem_outside hFar hrR hy)]
      ring
    · simp [jwWeightedInterface,jwOuterReturn,far] at hy ⊢
      simp [hy]
  have hMono:∀x,T₁ x≤T₂ x:=by
    intro x
    by_cases hx:x∈mid
    · unfold T₁ T₂ jwInnerReturn
      rw [if_pos hx,if_pos hx]
      exact hReturn x hx
    · unfold T₁ T₂ jwInnerReturn
      rw [if_neg hx,if_neg hx]
  have hTmass:∀x,((T₁ x) univ).toReal≤1-η:=by
    intro x
    by_cases hx:x∈mid
    · have hDj:Disjoint K₁ far:=by
        apply Set.disjoint_left.mpr
        intro z hz hzR
        have ht:=Metric.mem_ball.mp (hSmall₁ hz)
        rw [Metric.mem_sphere.mp hzR] at ht
        linarith
      have h:=jwHitProb_return_mass_le (jwInsideDomain_open hK₁ R) x
        hK₁.measurableSet isClosed_sphere.measurableSet hDj
      have hAbs:=hAbsorb x hx
      unfold T₁ jwInnerReturn
      rw [if_pos hx]
      exact h.trans (by linarith)
    · unfold T₁ jwInnerReturn
      rw [if_neg hx]
      simpa using sub_nonneg.mpr hη1
  have hP:∀x,p₁ x≤p₂ x:=by
    intro x
    by_cases hx:x∈mid
    · simpa [p₁,p₂,jwWeightedInterface,hx] using hInner x hx
    · simp [p₁,p₂,jwWeightedInterface,hx]
  have hQ:∀y,q₁ y≤q₂ y:=by
    intro y
    by_cases hy:y∈far
    · simpa [q₁,q₂,jwWeightedInterface,hy] using
        hOuter y (jwOuterCircle_mem_outside hFar hrR hy)
    · simp [q₁,q₂,jwWeightedInterface,hy]
  have hUB:∀x,u₁ x-u₂ x≤a:=fun x=>by
    have h1:=jwWeightedInterface_le hD₁ E₁ mid ha x
    have h2:=jwWeightedInterface_nonneg D₂ E₂ mid hb x
    linarith
  have hIu₁:∀y,Integrable u₁ (S y):=fun y=>by
    letI:=hS y
    exact jwWeightedInterface_integrable hD₁ hE₁ isClosed_sphere.measurableSet ha _
  have hIu₂:∀y,Integrable u₂ (S y):=fun y=>by
    letI:=hS y
    exact jwWeightedInterface_integrable hD₂ hE₂ isClosed_sphere.measurableSet hb _
  have hIv₁:∀x,Integrable v₁ (T₁ x):=fun x=>by
    letI:=hT₁ x
    exact jwWeightedInterface_integrable hD₁ hE₁ isClosed_sphere.measurableSet ha _
  have hIv₂:∀x,Integrable v₂ (T₂ x):=fun x=>by
    letI:=hT₂ x
    exact jwWeightedInterface_integrable hD₂ hE₂ isClosed_sphere.measurableSet hb _
  have hComp:=jw_two_interface_comparison T₁ T₂ S u₁ u₂ v₁ v₂ p₁ p₂ q₁ q₂
    hη hη1 ha hT₁ hS hMono hTmass (jwOuterReturn_mass hG r R)
    hP hQ (hEqInner K₁ E₁ hK₁ hE₁ hSmall₁ a)
    (hEqInner K₂ E₂ hK₂ hE₂ hSmall₂ b)
    (hEqOuter K₁ E₁ hK₁ hE₁ hSmall₁ a)
    (hEqOuter K₂ E₂ hK₂ hE₂ hSmall₂ b)
    (jwWeightedInterface_nonneg D₂ E₂ far hb) hUB hIu₁ hIu₂ hIv₁ hIv₂
  intro y hy
  have h1:=jwOuter_exit_split hK₁ hG hE₁ hr hSmall₁ hFar hrR hy
  have h2:=jwOuter_exit_split hK₂ hG hE₂ hr hSmall₂ hFar hrR hy
  let μ:Measure (Spatial 2):=harmonicMeasure V y
  letI:IsFiniteMeasure μ:=harmonicMeasure_finite (jwOutsideDomain_open hG r) y
  have hInt1:Integrable u₁ (μ.restrict mid):=jwWeightedInterface_integrable hD₁ hE₁
    isClosed_sphere.measurableSet ha (μ.restrict mid)
  have hInt2:Integrable u₂ (μ.restrict mid):=jwWeightedInterface_integrable hD₂ hE₂
    isClosed_sphere.measurableSet hb (μ.restrict mid)
  have hI: (∫x,u₁ x∂μ.restrict mid)≤(∫x,u₂ x∂μ.restrict mid):=
    integral_mono hInt1 hInt2 hComp.1
  change (∫x,jwWeightedInterface D₁ E₁ mid a x∂μ.restrict mid)≤
    (∫x,jwWeightedInterface D₂ E₂ mid b x∂μ.restrict mid) at hI
  rw [
    jwWeightedInterface_integral_restrict isClosed_sphere.measurableSet,
    jwWeightedInterface_integral_restrict isClosed_sphere.measurableSet] at hI
  rw [h1,h2]
  change a*(∫x in sphere 0 r,jwHitProb (jwGlobalDomain K₁ G) E₁ x
      ∂harmonicMeasure (jwOutsideDomain G r) y)≤
    b*(∫x in sphere 0 r,jwHitProb (jwGlobalDomain K₂ G) E₂ x
      ∂harmonicMeasure (jwOutsideDomain G r) y) at hI
  nlinarith [hOuter y hy]

#print axioms jwOuterReturn_mass
#print axioms jwWeightedInterface_integral_restrict
#print axioms jw_actual_two_circle_comparison
end Caloric.Actual
