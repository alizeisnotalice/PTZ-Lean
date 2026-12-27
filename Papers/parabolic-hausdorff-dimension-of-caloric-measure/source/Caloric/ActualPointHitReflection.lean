import Caloric.ActualGaussianHalf
import Caloric.ActualExitSupport
import Mathlib.MeasureTheory.Measure.Prod

/-! Draft reflection principle at the actual continuous half-line
exit, via the already proved strict stopped-Markov theorem. No
reflection principle or hitting-time distribution is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory ProbabilityTheory

def rayDomain {n : ℕ} (i : Fin n) (b : ℝ) : Set (SpaceTime n) := {z | z.1 i<b}

def rayPole (n : ℕ) : SpaceTime n := (0,timeMake 0)

theorem rayDomain_open {n : ℕ} (i : Fin n) (b : ℝ) :
    IsOpen (rayDomain i b) :=
  isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).comp continuous_fst)
    continuous_const

theorem rayDomain_compl_nonempty {n : ℕ} (i : Fin n) (b : ℝ) :
    (rayDomain i b)ᶜ.Nonempty := by
  refine ⟨(WithLp.toLp 2 (fun _=>b),timeMake 0),?_⟩
  simp [rayDomain]

theorem rayPole_mem {n : ℕ} (i : Fin n) {b : ℝ} (hb : 0<b) :
    rayPole n∈rayDomain i b := by
  simpa [rayPole,rayDomain] using hb

theorem ray_frontier_coordinate {n : ℕ} (i : Fin n) (b : ℝ)
    {z : SpaceTime n} (hz : z∈frontier (rayDomain i b)) : z.1 i=b := by
  rw [frontier,(rayDomain_open i b).interior_eq] at hz
  have hclose : closure (rayDomain i b)⊆{z : SpaceTime n | z.1 i≤b} :=
    closure_minimal (fun w hw=>(show w.1 i<b from hw).le) (isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).comp continuous_fst) continuous_const)
  exact le_antisymm (hclose hz.1) (le_of_not_gt hz.2)

theorem ray_exit_coordinate {n : ℕ} (i : Fin n) {b : ℝ} (hb : 0<b)
    {p : SpatialPath n} (hp : p 0=0)
    (hf : exitTime .forward (rayDomain i b) (rayPole n) p≠⊤) :
    (physicalPos (0:Spatial n)
      (exitTime .forward (rayDomain i b) (rayPole n) p).toNNReal p) i=b := by
  have h := ray_frontier_coordinate i b (exitPoint_mem_frontier
    (c:=.forward) (rayDomain_open i b) (rayPole_mem i hb) hp hf)
  simpa [exitPoint,trajectory,rayPole,physicalPos] using h

theorem ray_above_before_exit {n : ℕ} (i : Fin n) {b : ℝ} (hb : 0<b)
    {p : SpatialPath n} (hp : p 0=0) {t : ℝ≥0}
    (hAbove : b<(physicalPos (0:Spatial n) t p) i) :
    p∈exitBefore .forward (rayDomain i b) (rayPole n) t := by
  have hOut : trajectory .forward (rayPole n) p t∉rayDomain i b := by
    simpa [trajectory,rayDomain,rayPole,physicalPos] using hAbove.not_gt
  have h := exitTime_le_of_outside_at (c:=.forward) (rayDomain_open i b) (rayPole n) p t hOut
  apply lt_of_le_of_ne h
  intro hEq
  have hfinite : exitTime .forward (rayDomain i b) (rayPole n) p≠⊤ := by simp [hEq]
  have hHit := ray_exit_coordinate i hb hp hfinite
  rw [hEq,ENNReal.toNNReal_coe] at hHit
  exact hAbove.ne hHit.symm

/-- Exact strict first-hitting CDF equality as arbitrary measures,
proved through the actual mixture of stopped and independent
continuation paths. -/
theorem actual_ray_reflection {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) (i : Fin n)
    {b : ℝ} (hb : 0<b) {t : ℝ≥0} (ht : 0<t) :
    P {p | b<(physicalPos (0:Spatial n) t p) i}=
      (1/2)*P (exitBefore .forward (rayDomain i b) (rayPole n) t) := by
  letI := hP.probability
  let Ω := rayDomain i b
  let z := rayPole n
  let A := exitBefore .forward Ω z t
  let R := P.restrict A
  let H : Set (Spatial n) := {y | b<y i}
  let F := physicalPos (0:Spatial n) t
  let G := mixedAfterExit .forward Ω z t
  let W := wienerMeasure n
  have hΩ := rayDomain_open i b
  have hA := exitBefore_measurable (c:=.forward) hΩ z t
  have hH : MeasurableSet H := (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i)).measurableSet
  have hF : Measurable F := physicalPos_variable_measurable _ measurable_const
  have hG : Measurable G := mixedAfterExit_measurable (c:=.forward) hΩ z t
  have hFA : F ⁻¹' H∩A=ᵐ[P] F ⁻¹' H := by
    filter_upwards [wiener_zero_ae hP] with p hp
    change (p∈F ⁻¹' H ∧ p∈A)↔(p∈F ⁻¹' H)
    exact ⟨And.left,fun h=>⟨h,ray_above_before_exit i hb hp h⟩⟩
  have hm := congrArg (fun μ : Measure (Spatial n)=>μ H)
    (exitedPositionLaw_eq_mix (c:=.forward) hP hΩ (rayDomain_compl_nonempty i b)
      (rayPole_mem i hb) ht)
  change Measure.map F R H=Measure.map G (R.prod W) H at hm
  rw [Measure.map_apply hF hH,Measure.map_apply hG hH,
    Measure.prod_apply (hG hH)] at hm
  change P.restrict A (F ⁻¹' H)=_ at hm
  rw [Measure.restrict_apply (hF hH),measure_congr hFA] at hm
  have hInner : (fun p=>W (Prod.mk p ⁻¹' (G ⁻¹' H)))=ᵐ[R]
      (fun _=>1/2) := by
    filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae (wiener_zero_ae hP)] with p hp hp0
    change exitTime .forward Ω z p<(t:ℝ≥0∞) at hp
    let τ := (exitTime .forward Ω z p).toNNReal
    have hτ : τ<t := by
      rw [←ENNReal.coe_toNNReal (ne_top_of_lt hp)] at hp
      exact_mod_cast hp
    have hcoord : (physicalPos 0 τ p) i=b := ray_exit_coordinate i hb hp0 (ne_top_of_lt hp)
    have hset : Prod.mk p ⁻¹' (G ⁻¹' H)={q | 0<√(2:ℝ)*q (t-τ) i} := by
      ext q
      change (b<((physicalPos (0:Spatial n) τ p)+√(2:ℝ) • q (t-τ)) i) ↔ _
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hcoord,mem_setOf_eq]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact actual_wiener_coordinate_positive_half i (tsub_pos_of_lt hτ)
  rw [lintegral_congr_ae hInner,lintegral_const,Measure.restrict_apply_univ] at hm
  exact hm

/-- Actual point-hit CDF in one dimension: the Gaussian upper tail
has exactly one-half the mass of the true first-hitting event. -/
theorem actual_ray_CDF {n : ℕ} {P : Measure (SpatialPath n)}
    (hP : WienerLaw P) (i : Fin n) {b : ℝ} (hb : 0<b) {t : ℝ≥0} (ht : 0<t) :
    P (exitBefore .forward (rayDomain i b) (rayPole n) t)=
      2*gaussianReal 0 (2*t) (Ioi b) := by
  have h := actual_ray_reflection hP i hb ht
  have hLaw := congrArg (fun μ : Measure ℝ=>μ (Ioi b)) (actual_wiener_coordinate_law hP i 0 t)
  have he : Measurable (fun p : SpatialPath n=>p t i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp (ContinuousMap.measurable_eval t)
  have hm : Measurable (fun p : SpatialPath n=>0+√(2:ℝ)*p t i) :=
    measurable_const.add (measurable_const.mul he)
  rw [Measure.map_apply hm measurableSet_Ioi] at hLaw
  change P {p | b<(physicalPos (0:Spatial n) t p) i}= _ at hLaw
  rw [hLaw] at h
  rw [h,←mul_assoc]
  norm_num [ENNReal.mul_inv_cancel]

end Caloric.Actual
