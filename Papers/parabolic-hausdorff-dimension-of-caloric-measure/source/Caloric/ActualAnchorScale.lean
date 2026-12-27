import Caloric.ActualAnchorHit
import Caloric.ActualFullFutureIndependence

/-! Draft scaling and time-reversal of the normalized anchor
success event, with law equality of genuine continuous Wiener
paths. No replacement of the actual first-hit event by a model. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

def realPathScale (a : ℝ≥0) (p : RealPath) : RealPath where
  toFun := fun t=>(√(a:ℝ))⁻¹ * p (a*t)
  continuous_toFun := continuous_const.mul (p.continuous.comp (continuous_const.mul continuous_id))

def spatialPathScale {n : ℕ} (a : ℝ≥0) (p : SpatialPath n) : SpatialPath n where
  toFun := fun t=>(√(a:ℝ))⁻¹ • p (a*t)
  continuous_toFun := by
    have h : Continuous (fun t : ℝ≥0=>p (a*t)) := p.continuous.comp (continuous_const.mul continuous_id)
    exact h.const_smul ((√(a:ℝ))⁻¹)

theorem realPathScale_measurable (a : ℝ≥0) : Measurable (realPathScale a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.mul (ContinuousMap.measurable_eval (a*t))

theorem spatialPathScale_measurable {n : ℕ} (a : ℝ≥0) :
    Measurable (@spatialPathScale n a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : SpatialPath n=>(√(a:ℝ))⁻¹ • p (a*t))
  exact (show Measurable (fun p : SpatialPath n=>p (a*t)) from ContinuousMap.measurable_eval (a*t)).const_smul ((√(a:ℝ))⁻¹)

theorem scalarPath_scale {n : ℕ} (a : ℝ≥0) (i : Fin n) (p : SpatialPath n) :
    scalarPath i (spatialPathScale a p)=realPathScale a (scalarPath i p) := by
  ext t
  simp [scalarPath_apply,spatialPathScale,realPathScale,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]

theorem wienerLaw_scale {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {a : ℝ≥0} (ha : a≠0) : WienerLaw (Measure.map (spatialPathScale a) P) := by
  letI := hP.probability
  have hm := spatialPathScale_measurable (n:=n) a
  letI : IsProbabilityMeasure (Measure.map (spatialPathScale a) P) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ⟨inferInstance,?_,?_⟩
  · intro i
    have hScale := (hP.scalarBrownian i).smul ha
    constructor
    · constructor
      intro I
      let f (p : SpatialPath n) := I.restrict (fun t=>p t i)
      have hf : Measurable f := measurable_pi_iff.mpr (fun t=>by
        exact (PiLp.continuous_apply 2 (fun _ : Fin n=>ℝ) i).measurable.comp
          (ContinuousMap.measurable_eval (t:ℝ≥0)))
      refine ⟨hf.aemeasurable,?_⟩
      change Measure.map f (Measure.map (spatialPathScale a) P)=_
      rw [Measure.map_map hf hm]
      have hcomp : f∘spatialPathScale a=(fun p : SpatialPath n=>I.restrict
          (fun t=>(√(a:ℝ))⁻¹*p (a*t) i)) := by
        funext p t
        change ((spatialPathScale a p) (t:ℝ≥0)) i=_
        exact congrArg (fun q : RealPath=>q (t:ℝ≥0)) (scalarPath_scale a i p)
      rw [hcomp]
      exact (hScale.hasLaw I).map_eq
    · exact ae_of_all _ fun p=>(scalarPath i p).continuous
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>(scalarPath_measurable i).aemeasurable)).mpr
    have hcomp : (fun p : SpatialPath n=>fun i : Fin n=>scalarPath i p)∘spatialPathScale a=
        (fun p i=>realPathScale a (scalarPath i p)) := by
      funext p i
      exact scalarPath_scale a i p
    rw [Measure.map_map (measurable_pi_iff.mpr scalarPath_measurable) hm,hcomp]
    have hI := hP.independent.comp (fun _=>realPathScale a) (fun _=>realPathScale_measurable a)
    change Measure.map (fun p i=>(realPathScale a∘scalarPath i) p) P=_
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin n=>
      ((realPathScale_measurable a).comp (scalarPath_measurable i)).aemeasurable)).mp hI]
    congr 1
    funext i
    rw [Measure.map_map (scalarPath_measurable i) hm]
    congr 1

theorem actual_wiener_scale {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {a : ℝ≥0} (ha : a≠0) :
    Measure.map (spatialPathScale a) P=wienerMeasure n :=
  actual_wiener_unique (wienerLaw_scale hP ha)

/-- Forward or backward absolute time maps to elapsed time divided by
the exact Brownian scaling factor. In the backward case indices are
reversed and the open window's right endpoint becomes its left. -/
def normalizedAnchorOnset (c : Clock) (T a : ℝ) (B : ℕ)
    (u : ℕ→ℤ→ℝ) : ℕ→ℤ→ℝ :=
  fun k j=>match c with
  | .forward => (u k j-T)/a
  | .backward => (T-u k (-j))/a-anchorRad B k

theorem normalizedAnchorOnset_sep (c : Clock) (T : ℝ) {a : ℝ} (ha : 0<a)
    (B : ℕ) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*a*anchorRad B k≤u k j-u k i) :
    ∀ k i j,i<j→26*anchorRad B k≤normalizedAnchorOnset c T a B u k j-
      normalizedAnchorOnset c T a B u k i := by
  intro k i j hij
  cases c
  · have hh := hSep k (-j) (-i) (neg_lt_neg hij)
    simp only [normalizedAnchorOnset]
    rw [show (T-u k (-j))/a-anchorRad B k-((T-u k (-i))/a-anchorRad B k)=
        (u k (-i)-u k (-j))/a by ring]
    apply (le_div_iff₀ ha).2
    linarith only [hh]
  · simp only [normalizedAnchorOnset]
    rw [show (u k j-T)/a-(u k i-T)/a=(u k j-u k i)/a by ring]
    apply (le_div_iff₀ ha).2
    linarith only [hSep k i j hij]

theorem anchorWindow_normalization (c : Clock) (T : ℝ) {a : ℝ≥0} (ha : 0<a)
    (B : ℕ) (u : ℕ→ℤ→ℝ) (k : ℕ) (t : ℝ≥0) :
    clockTime c T (a*t)∈clockOpenWindows ((a:ℝ)*anchorRad B k) (u k) ↔
      (t:ℝ)∈clockOpenWindows (anchorRad B k) (normalizedAnchorOnset c T a B u k) := by
  have haR : 0<(a:ℝ) := ha
  unfold clockOpenWindows
  cases c
  · simp only [clockTime,NNReal.coe_mul,normalizedAnchorOnset,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,hj,hjr⟩
      refine ⟨-j,?_,?_⟩ <;> simp only [neg_neg]
      · have h := (div_lt_iff₀ haR).2 (show T-u k j<((t:ℝ)+anchorRad B k)*a by nlinarith)
        linarith
      · have h := (lt_div_iff₀ haR).2 (show (t:ℝ)*a<T-u k j by nlinarith)
        linarith
    · rintro ⟨j,hj,hjr⟩
      refine ⟨-j,?_,?_⟩
      · have h : (t:ℝ)<(T-u k (-j))/a := by linarith
        nlinarith [(lt_div_iff₀ haR).1 h]
      · have h : (T-u k (-j))/a<(t:ℝ)+anchorRad B k := by linarith
        nlinarith [(div_lt_iff₀ haR).1 h]
  · simp only [clockTime,NNReal.coe_mul,normalizedAnchorOnset,mem_iUnion,mem_Ioo]
    constructor
    · rintro ⟨j,hj,hjr⟩
      refine ⟨j,(div_lt_iff₀ haR).2 (by nlinarith),?_⟩
      have h : (t:ℝ)-anchorRad B k<(u k j-T)/a :=
        (lt_div_iff₀ haR).2 (by nlinarith)
      linarith
    · rintro ⟨j,hj,hjr⟩
      refine ⟨j,?_,?_⟩
      · nlinarith [(div_lt_iff₀ haR).1 hj]
      · have h : (t:ℝ)-anchorRad B k<(u k j-T)/a := by linarith
        nlinarith [(lt_div_iff₀ haR).1 h]

def physicalAnchorTarget (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (x : Spatial 1) :
    Set (SpaceTime 1) :=
  {z | z.1=x ∧ ∀ k,timeValue z.2∉clockOpenWindows (a*anchorRad B k) (u k)}

theorem physicalAnchorTarget_closed (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (x : Spatial 1) :
    IsClosed (physicalAnchorTarget B a u x) := by
  have hEq : physicalAnchorTarget B a u x =
      Prod.fst ⁻¹' ({x}:Set (Spatial 1)) ∩ ⋂ k : ℕ,
        (fun z : SpaceTime 1=>timeValue z.2) ⁻¹'
          (clockOpenWindows (a*anchorRad B k) (u k))ᶜ := by
    ext z
    simp [physicalAnchorTarget]
  rw [hEq]
  exact (isClosed_singleton.preimage continuous_fst).inter
    (isClosed_iInter (fun k=>(clockOpenWindows_open _ _).isClosed_compl.preimage
      (continuous_timeValue.comp continuous_snd)))

/-- Both physical time directions and every translated spatial anchor,
with any positive scale. The event is hitting the genuine common closed
complement of the scaled physical windows, not just a proxy time. -/
theorem actual_scaled_anchor_hit {K : ℕ} (hK : 16≤K)
    (c : Clock) (T : ℝ) {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (x : Spatial 1)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i) :
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p | exitTime c (physicalAnchorTarget (2*K) a u x)ᶜ
        (x,timeMake T) p≤(5:ℝ≥0∞)*(a:ℝ≥0∞)} := by
  let B := 2*K
  let o := normalizedAnchorOnset c T a B u
  let Q := anchorTarget B o
  let R := physicalAnchorTarget B a u x
  have hQ : IsOpen Qᶜ := (anchorTarget_compact B o).isClosed.isOpen_compl
  have hR : IsOpen Rᶜ := (physicalAnchorTarget_closed B a u x).isOpen_compl
  let S : Set (SpatialPath 1) := {p|exitTime .forward Qᶜ (originST 1) p≤5}
  have hS : MeasurableSet S := measurableSet_le (exitTime_measurable hQ _) measurable_const
  have hNormalized : (1/4096:ℝ≥0∞)≤wienerMeasure 1 S :=
    actual_anchor_hit_by_five hK o (normalizedAnchorOnset_sep c T (show 0<(a:ℝ) from ha) B u hSep)
  have hLaw := actual_wiener_scale (wienerLaw_actual 1) (ne_of_gt ha)
  rw [←hLaw,Measure.map_apply (spatialPathScale_measurable a) hS] at hNormalized
  apply hNormalized.trans
  apply measure_mono
  intro p hp
  have hp' : exitTime .forward Qᶜ (originST 1) (spatialPathScale a p)≤(5:ℝ≥0∞) := hp
  obtain ⟨t,ht,hHit⟩ := (exitTime_le_iff_hit hQ (originST 1) (spatialPathScale a p) 5).1 hp'
  have hN : trajectory .forward (originST 1) (spatialPathScale a p) t∈Q := by
    simpa only [hitTimes,mem_setOf_eq,mem_compl_iff,not_not] using hHit
  obtain ⟨v,hv,he⟩ := hN
  have htValue : v=(t:ℝ) := by
    rw [trajectory_origin_forward] at he
    simpa [anchorFiber,paraMake] using
      congrArg (fun z : SpaceTime 1=>timeValue z.2) he
  have hxNorm : (trajectory .forward (originST 1) (spatialPathScale a p) t).1=0 :=
    (congrArg Prod.fst he).symm
  have hxZero : p (a*t)=0 := by
    have haS : (√(a:ℝ))⁻¹≠0 := inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 ha))
    have h2 : (√(2:ℝ))≠0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    rw [trajectory_origin_forward] at hxNorm
    change (0:Spatial 1)+√(2:ℝ) • ((√(a:ℝ))⁻¹ • p (a*t))=0 at hxNorm
    rw [zero_add] at hxNorm
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hxNorm).resolve_left h2)).resolve_left haS
  have hPhysical : trajectory c (x,timeMake T) p (a*t)∈R := by
    change _=x ∧ ∀ k,clockTime c T (a*t)∉clockOpenWindows
      ((a:ℝ)*anchorRad B k) (u k)
    constructor
    · simp [trajectory,hxZero]
    · intro k hk
      have hWindows : ∀ k,v∉clockOpenWindows (anchorRad B k) (o k) :=
        fun k=>mem_iInter.mp hv.2 k
      apply hWindows k
      rw [htValue]
      exact (anchorWindow_normalization c T ha B u k t).1 hk
  have h:= (exitTime_le_iff_hit hR (x,timeMake T) p (a*5)).2
    ⟨a*t,mul_le_mul_right ht _,by
      simpa only [hitTimes,mem_setOf_eq,mem_compl_iff,not_not] using hPhysical⟩
  change exitTime c Rᶜ (x,timeMake T) p≤5*(a:ℝ≥0∞)
  simpa [mul_comm] using h

end Caloric.Actual
