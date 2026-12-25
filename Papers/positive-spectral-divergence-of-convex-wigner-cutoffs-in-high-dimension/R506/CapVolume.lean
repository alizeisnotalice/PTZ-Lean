import R506.Geometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PTZ.R506

private def low (k : ℕ) (R h s : ℝ) : Fin (k+1) → ℝ := Fin.cases (R-3*h/4) (fun _ => -s)
private def high (k : ℕ) (R h s : ℝ) : Fin (k+1) → ℝ := Fin.cases (R-h/2) (fun _ => s)
private abbrev Ambient (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))
private def box (k : ℕ) (R h s : ℝ) : Set (Ambient k) :=
  (EuclideanSpace.measurableEquiv (Fin (k+1))) ⁻¹' Icc (low k R h s) (high k R h s)

private theorem box_volume (k : ℕ) (R h s : ℝ) :
    volume (box k R h s) = ENNReal.ofReal (h/4) * ENNReal.ofReal (2*s)^k := by
  unfold box
  rw [(EuclideanSpace.volume_preserving_measurableEquiv _).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi,Fin.prod_univ_succ]
  simp [low,high,show R-h/2-(R-3*h/4)=h/4 by ring,two_mul]

private theorem box_in_cap (k : ℕ) {R h s : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    (hs : 0 ≤ s) (hk : (k:ℝ)*s^2 ≤ R*h/4) :
    box k R h s ⊆ cap R h (EuclideanSpace.single (0 : Fin (k+1)) (1:ℝ)) := by
  intro z hz
  change (low k R h s ≤ fun i => z i) ∧ ((fun i => z i) ≤ high k R h s) at hz
  obtain ⟨hl,hu⟩ := hz
  have zlo : R-3*h/4 ≤ z 0 := hl 0
  have zhi : z 0 ≤ R-h/2 := hu 0
  have zs (i : Fin k) : (z i.succ)^2 ≤ s^2 := by
    have h1 : -s ≤ z i.succ := hl i.succ
    have h2 : z i.succ ≤ s := hu i.succ
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ s + z i.succ by linarith)]
  have hz0 : (z 0)^2 ≤ (R-h/2)^2 :=
    by simpa [pow_two] using mul_self_le_mul_self (by linarith : 0 ≤ z 0) zhi
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => zs i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  constructor
  · rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨hR.le,?_⟩
    simp only [Real.norm_eq_abs,sq_abs,Fin.sum_univ_succ]
    nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hhR)]
  · change R-h < ⟪EuclideanSpace.single (0:Fin (k+1)) (1:ℝ),z⟫_ℝ
    rw [EuclideanSpace.inner_single_left]; simp; linarith

theorem cap_measurable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (R h : ℝ) (u : V) : MeasurableSet (cap R h u) := by
  exact measurableSet_closedBall.inter (isOpen_lt continuous_const
    (continuous_const.inner continuous_id)).measurableSet

/-- A coordinate-invariant, full-dimensional lower bound. The recovered
tangential exponent is k in ambient dimension k+1, not the planar 1. -/
theorem cap_volume_lower (k : ℕ) {R h s : ℝ} (hR : 0 < R) (hh : 0 < h) (hhR : h ≤ R)
    (hs : 0 ≤ s) (hk : (k:ℝ)*s^2 ≤ R*h/4) (u : EuclideanSpace ℝ (Fin (k+1))) (hu : ‖u‖=1) :
    ENNReal.ofReal (h/4) * ENNReal.ofReal (2*s)^k ≤ volume (cap R h u) := by
  let v : Ambient k := EuclideanSpace.single 0 (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v,EuclideanSpace.norm_single]
  let e : Ambient k ≃ₗᵢ[ℝ] Ambient k := (ℝ ∙ (v-u))ᗮ.reflection
  have heu : e v = u := Submodule.reflection_sub (hv.trans hu.symm)
  have he : e ⁻¹' (cap R h u) = cap R h v := by
    ext x; simp only [cap,mem_preimage,mem_inter_iff,Metric.mem_closedBall,dist_zero_right,
      LinearIsometryEquiv.norm_map,mem_setOf_eq,← heu]
    rw [e.inner_map_map]
  rw [← e.measurePreserving.measure_preimage (cap_measurable R h u).nullMeasurableSet,he,
    ← box_volume k R h s]
  exact measure_mono (box_in_cap k hR hh hhR hs hk)
end PTZ.R506
