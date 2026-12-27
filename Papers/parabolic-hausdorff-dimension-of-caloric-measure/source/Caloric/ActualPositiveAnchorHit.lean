import Caloric.ActualAnchorScale
import Caloric.ActualPositivePastHit

/-! True positive-lag anchor trial; excludes the trivial contact at zero
for initial points already on the obstacle. The normalization hits the
original interval [1,5]. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
theorem actual_scaled_anchor_positive_hit {K : ℕ} (hK : 16≤K)
    (c : Clock) (T : ℝ) {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (x : Spatial 1)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i) :
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p | ∃ t∈Icc a (5*a), trajectory c (x,timeMake T) p t∈physicalAnchorTarget (2*K) a u x} := by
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
  have ht0:1≤t:=by
    have hL:1≤v:=hv.1.1
    rw [htValue] at hL
    exact_mod_cast hL
  refine ⟨a*t,⟨?_,?_⟩,hPhysical⟩
  · simpa using mul_le_mul_right ht0 a
  · simpa [mul_comm] using mul_le_mul_right ht a

end Caloric.Actual
