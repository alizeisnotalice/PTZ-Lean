import Caloric.ActualKilledComposition

/-! Genuine three-segment survival bound, using true path reversal
and actual deterministic Markov composition. No independent Brownian
bridge density or symmetric killed-kernel premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory

theorem killedAction_integral_reverse {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (s:ℝ) (t:ℝ≥0) {f:Spatial n→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻x,killedAction c Ω s t f x)=
      ∫⁻ y,f y*killedAction (reverseClock c) Ω (clockTime c s t) t (fun _=>1) y := by
  have hL : Measurable (survivalPairTest c Ω s t (fun _=>1) f) :=
    survivalPairTest_measurable hΩ c s t measurable_const hf
  have hR : Measurable (survivalPairTest (reverseClock c) Ω (clockTime c s t) t f (fun _=>1)) :=
    survivalPairTest_measurable hΩ _ _ _ hf measurable_const
  have h := actual_survival_reversal hΩ c s t (f:=fun _=>1) (g:=f) measurable_const hf
  rw [lintegral_prod _ hL.aemeasurable,lintegral_prod _ hR.aemeasurable] at h
  have h1 (x:Spatial n) : (∫⁻ p,survivalPairTest c Ω s t (fun _=>1) f (x,p) ∂wienerMeasure n)=
      killedAction c Ω s t f x := by
    unfold survivalPairTest killedAction reverseInitial physicalPos
    simp
  have h2 (y:Spatial n) : (∫⁻ p,survivalPairTest (reverseClock c) Ω (clockTime c s t) t f
      (fun _=>1) (y,p) ∂wienerMeasure n)=
      f y*killedAction (reverseClock c) Ω (clockTime c s t) t (fun _=>1) y := by
    unfold survivalPairTest killedAction
    simp only [mul_one]
    exact lintegral_const_mul _ ((strictSurvivalWeight_measurable hΩ (reverseClock c)
      (clockTime c s t) t).comp (measurable_const.prodMk measurable_id))
  simpa only [h1,h2] using h

def heatUniformPrefactor (n:ℕ) (u:ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((4*π*(u:ℝ))^(-(n:ℝ)/2))

theorem killedAction_uniform_free {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (s:ℝ) {u:ℝ≥0} (hu:0<u)
    {f:Spatial n→ℝ≥0∞} (hf:Measurable f) (x:Spatial n) :
    killedAction c Ω s u f x≤heatUniformPrefactor n u*(∫⁻y,f y) := by
  apply (killedAction_free_bound c hΩ s hu hf x).trans
  calc
    _≤∫⁻ y,heatUniformPrefactor n u*f y := by
      apply lintegral_mono
      intro y
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (heatKernel_le_prefactor (y-x) (by exact_mod_cast hu))) le_rfl
    _=_ := lintegral_const_mul _ hf

def survivalMass {n:ℕ} (c:Clock) (Ω:Set (SpaceTime n)) (s:ℝ)
    (u:ℝ≥0) (x:Spatial n) : ℝ≥0∞ :=
  killedAction c Ω s u (fun _=>1) x

lemma survivalMass_measurable {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (s:ℝ) (u:ℝ≥0) : Measurable (survivalMass c Ω s u) := by
  unfold survivalMass
  exact killedAction_measurable c hΩ s u (show Measurable (fun _:Spatial n=>(1:ℝ≥0∞)) from measurable_const)

lemma survivalMass_exact {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)} (hΩ:IsOpen Ω)
    (s:ℝ) (u:ℝ≥0) (x:Spatial n) :
    survivalMass c Ω s u x=wienerMeasure n {p|(u:ℝ≥0∞)<exitTime c Ω (x,timeMake s) p} := by
  unfold survivalMass
  rw [killedAction_law c hΩ s u measurable_const x,lintegral_const,one_mul,killedPosition_total]

/-- The true product estimate for all nonnegative measurable end
tests. First-third survival mass times the middle free kernel
constant times the reversed last-third survival density. -/
theorem actual_killed_thirds_test {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (hC:Ωᶜ.Nonempty) (s:ℝ) {u:ℝ≥0} (hu:0<u)
    {f:Spatial n→ℝ≥0∞} (hf:Measurable f) (x:Spatial n) :
    killedAction c Ω s (u+u+u) f x≤
      heatUniformPrefactor n u*survivalMass c Ω s u x *
        (∫⁻ y,f y*survivalMass (reverseClock c) Ω (clockTime c s (u+u+u)) u y) := by
  let s1:=clockTime c s u
  let s2:=clockTime c s (u+u)
  let s3:=clockTime c s (u+u+u)
  let H:=killedAction c Ω s2 u f
  have hH:Measurable H := killedAction_measurable c hΩ _ _ hf
  let J:=killedAction c Ω s1 u H
  have hJ:Measurable J := killedAction_measurable c hΩ _ _ hH
  let K := heatUniformPrefactor n u*(∫⁻y,H y)
  have hB (z:Spatial n):J z≤K := killedAction_uniform_free c hΩ s1 hu hH z
  have h1 : killedAction c Ω s (u+u+u) f x=killedAction c Ω s u J x := by
    unfold J H s1 s2
    rw [show u+u+u=u+(u+u) by ac_rfl,
      actual_killedAction_compose c hΩ hC s u (u+u) hf]
    congr 1
    funext z
    rw [actual_killedAction_compose c hΩ hC (clockTime c s u) u u hf,
      ←clockTime_add]
  rw [h1]
  apply (killedAction_mono c Ω s u hB x).trans
  rw [killedAction_const c hΩ s u K x]
  have h2 : (∫⁻y,H y)=∫⁻ y,f y*survivalMass (reverseClock c) Ω s3 u y := by
    unfold H survivalMass s3 s2
    rw [clockTime_add c s (u+u) u]
    exact killedAction_integral_reverse c hΩ _ _ hf
  unfold K survivalMass
  rw [h2]
  unfold survivalMass s3
  exact le_of_eq (by simp only [mul_comm,mul_left_comm,mul_assoc,add_assoc])

lemma actual_killedJointDensity_ae_le {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (s:ℝ) {t:ℝ≥0} (ht:0<t) (x:Spatial n)
    {g:Spatial n→ℝ≥0∞} (hg:Measurable g)
    (hTest:∀ f:Spatial n→ℝ≥0∞,Measurable f→
      killedAction c Ω s t f x≤∫⁻ y,g y*f y) :
    ∀ᵐ y ∂volume,killedJointDensity c hΩ ((x,timeMake s),t) y≤g y := by
  let F (w:KilledStart n×Spatial n) := killedJointDensity c hΩ w.1 w.2
  let J (y:Spatial n):KilledStart n×Spatial n:=(((x,timeMake s),t),y)
  let D := F∘J
  have hF0:Measurable F := killedJointDensity_measurable c hΩ
  have hJ:Measurable J:=measurable_const.prodMk measurable_id
  have hD:Measurable D := hF0.comp hJ
  change D≤ᵐ[(volume:Measure (Spatial n))] g
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hD
  intro B hB hFin
  have hF : Measurable (B.indicator (fun _:Spatial n=>(1:ℝ≥0∞))) := measurable_const.indicator hB
  have h := hTest _ hF
  have hExact:volume.withDensity D=killedPositionLaw c Ω ((x,timeMake s),t) :=
    killedJointDensity_exact c hΩ _ ht
  rw [killedAction_law c hΩ s t hF x,←hExact,lintegral_withDensity_eq_lintegral_mul _ hD hF] at h
  have he (k:Spatial n→ℝ≥0∞) (y:Spatial n) :
      k y*B.indicator (fun _=>(1:ℝ≥0∞)) y=B.indicator k y := by
    by_cases hy:y∈B <;> simp [hy]
  change (∫⁻y,D y*B.indicator (fun _=>(1:ℝ≥0∞)) y)≤∫⁻y,g y*B.indicator (fun _=>(1:ℝ≥0∞)) y at h
  simp_rw [he,lintegral_indicator hB] at h
  exact h

theorem actual_killed_thirds_density {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (hC:Ωᶜ.Nonempty) (s:ℝ) {u:ℝ≥0} (hu:0<u) (x:Spatial n) :
    ∀ᵐ y ∂volume,killedJointDensity c hΩ ((x,timeMake s),u+u+u) y≤
      heatUniformPrefactor n u*survivalMass c Ω s u x*
        survivalMass (reverseClock c) Ω (clockTime c s (u+u+u)) u y := by
  let C := heatUniformPrefactor n u*survivalMass c Ω s u x
  let G := survivalMass (reverseClock c) Ω (clockTime c s (u+u+u)) u
  have hG : Measurable G := survivalMass_measurable _ hΩ _ _
  apply actual_killedJointDensity_ae_le c hΩ s (by positivity :0<u+u+u) x
    (measurable_const.mul hG)
  intro f hf
  have h := actual_killed_thirds_test c hΩ hC s hu hf x
  change _≤∫⁻y,C*G y*f y
  calc
    _≤C*(∫⁻y,f y*G y) := h
    _=∫⁻y,C*(f y*G y) := (lintegral_const_mul _ (hf.mul hG)).symm
    _=_ := by
      apply lintegral_congr
      intro y
      ring

theorem actual_killed_free_density {n:ℕ} (c:Clock) {Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω) (s:ℝ) {t:ℝ≥0} (ht:0<t) (x:Spatial n) :
    ∀ᵐ y ∂volume,killedJointDensity c hΩ ((x,timeMake s),t) y≤heatWeight (y-x) (t:ℝ) := by
  apply actual_killedJointDensity_ae_le c hΩ s ht x
    (ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const)))
  exact fun f hf=>killedAction_free_bound c hΩ s ht hf x

end Caloric.Actual
