import R506.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set MeasureTheory Filter
noncomputable section
namespace PTZ.R506
variable {d:ℕ}
local notation "V" => Phase d

def unitVol (d:ℕ) : ℝ := volume.real (Metric.closedBall (0:Phase d) 1)
theorem unitVol_pos (d:ℕ) : 0<unitVol d :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ (by norm_num : (0:ℝ)<1)).ne'
    measure_closedBall_lt_top.ne

theorem ballVol {R:ℝ} (hR:0≤R) : volume.real (Metric.closedBall (0:V) R) =
      R^(2*d)*unitVol d := by
  rw [Measure.addHaar_real_closedBall' volume (0:V) hR]
  simp [unitVol,Phase,finrank_euclideanSpace,two_mul]

theorem volume_scale {R:ℝ} (hR:0<R) {E:Set V}
    (hi:Metric.closedBall 0 (R/2)⊆E) (ho:E⊆Metric.closedBall 0 R) :
    unitVol d / 2^(2*d) ≤ volume.real E / R^(2*d) ∧ volume.real E / R^(2*d) ≤ unitVol d := by
  have hv (r:ℝ) (hr:0≤r) := ballVol (d:=d) hr
  have hV : volume E ≠ ⊤ := ne_of_lt ((measure_mono ho).trans_lt measure_closedBall_lt_top)
  have h1 := measureReal_mono (μ:=volume) hi hV
  have h2 := measureReal_mono (μ:=volume) ho measure_closedBall_lt_top.ne
  rw [hv _ (by positivity),div_pow] at h1
  rw [hv _ hR.le] at h2
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    convert h1 using 1; ring
  · exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h2)

/-- Failure of *every* proposed smaller volume-power bound, including the
uniform bound (δ=0) and negative δ, even for the strictly positive-curvature
analytic bodies and normalized Schwartz functions. -/
theorem no_volume_loss (d:ℕ) (hd:4≤d) (δ M:ℝ) (hδ:δ < (2*(d:ℝ)-7)/(4*d)) (hM:0<M) :
    ∃ (E:Set (Phase d)) (f:SchwartzMap (Spatial d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ regularAnalyticPositive E ∧ mass f=1 ∧
      M*(volume.real E)^δ < signedCutoff E f := by
  obtain ⟨c,R₀,hc,hR₀,hlarge⟩ := theorem_1_1_analytic d hd
  let k := 2*d
  let p := (d:ℝ)-7/2
  let q := (k:ℝ)*δ
  have hd' : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hpq : 0<p-q := by
    have h' := (lt_div_iff₀ (by positivity : 0<4*(d:ℝ))).mp hδ
    dsimp [p,q,k]; push_cast; linarith
  let U := unitVol d
  let L := U/(2:ℝ)^k
  let B := max (U^δ) (L^δ)
  have hU : 0<U := unitVol_pos d
  have hL : 0<L := by dsimp [L]; positivity
  have hB : 0<B := lt_of_lt_of_le (Real.rpow_pos_of_pos hU _) (le_max_left _ _)
  obtain ⟨R,hR₁,hRpq⟩ := ((eventually_ge_atTop R₀).and
    ((tendsto_rpow_atTop hpq).eventually (eventually_gt_atTop (M*B/c)))).exists
  have hR : 1≤R := hR₀.trans hR₁
  have hRp : 0<R := by linarith
  obtain ⟨E,f,hcomp,hconv,hreg,hi,ho,hf,hs⟩ := hlarge R hR₁
  have hinc : Metric.closedBall (0:Phase d) (R/2) ⊆ E :=
    (Metric.closedBall_subset_closedBall (by linarith [(h_parameters hR).2])).trans hi
  have hsv := volume_scale hRp hinc ho
  let x := volume.real E / R^k
  have hx : L≤x := hsv.1
  have hx' : x≤U := hsv.2
  have hxp : 0<x := hL.trans_le hx
  have hpow : x^δ ≤ B := by
    by_cases h : 0≤δ
    · exact (Real.rpow_le_rpow hxp.le hx' h).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hL hx (le_of_not_ge h)).trans (le_max_right _ _)
  have hxr : volume.real E = x * R^k := by dsimp [x]; field_simp
  have heq : (volume.real E)^δ = x^δ * R^q := by
    rw [hxr,Real.mul_rpow hxp.le (by positivity)]
    congr 1; dsimp [q]; rw [Real.rpow_mul hRp.le,Real.rpow_natCast]
  refine ⟨E,f,hcomp,hconv,hreg,hf,?_⟩
  apply lt_of_lt_of_le _ hs
  rw [heq]
  have hxB := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hRp q).le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxB hM.le)
  have hh := (div_lt_iff₀ hc).mp hRpq
  have hrpow := Real.rpow_pos_of_pos hRp q
  calc
    _ = (M*B)*R^q := by ring
    _ < (R^(p-q)*c)*R^q := mul_lt_mul_of_pos_right hh hrpow
    _ = c*R^((d:ℝ)-7/2) := by rw [Real.rpow_sub hRp]; dsimp [p]; field_simp; ring
/-- Exact critical volume exponent attained by the real-analytic family at
every real radius above a dimension-dependent threshold. -/
theorem critical_volume_family (d:ℕ) (hd:4≤d) :
    ∃ c R₀:ℝ, 0<c ∧ 1≤R₀ ∧ ∀ R:ℝ, R₀≤R →
    ∃ (E:Set (Phase d)) (f:SchwartzMap (Spatial d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ regularAnalyticPositive E ∧
      Metric.closedBall 0 (R-2*hscale R)⊆E ∧ E⊆Metric.closedBall 0 R ∧ mass f=1 ∧
      c*(volume.real E)^((2*(d:ℝ)-7)/(4*d)) ≤ signedCutoff E f := by
  obtain ⟨c,R₀,hc,hR₀,ht⟩ := theorem_1_1_analytic d hd
  let β := (2*(d:ℝ)-7)/(4*d)
  have hd' : (4:ℝ)≤d := by exact_mod_cast hd
  have hdpos : 0<(d:ℝ) := by linarith
  have hβ : 0≤β := div_nonneg (by linarith) (by positivity)
  have hU := unitVol_pos d
  have hUb := Real.rpow_pos_of_pos hU β
  refine ⟨c/(unitVol d)^β,R₀,by positivity,hR₀,?_⟩
  intro R hR
  have hRp : 0<R := by linarith
  obtain ⟨E,f,hcpt,hcv,hreg,hi,ho,hf,hw⟩ := ht R hR
  refine ⟨E,f,hcpt,hcv,hreg,hi,ho,hf,le_trans ?_ hw⟩
  have hv := measureReal_mono (μ:=volume) ho measure_closedBall_lt_top.ne
  rw [ballVol hRp.le] at hv
  have hvp := Real.rpow_le_rpow measureReal_nonneg hv hβ
  rw [Real.mul_rpow (by positivity) hU.le] at hvp
  have he : ((2*d:ℕ):ℝ)*β=(d:ℝ)-7/2 := by
    dsimp [β]; push_cast; field_simp; ring
  have hpow : (R^(2*d))^β=R^((d:ℝ)-7/2) := by
    rw [←Real.rpow_natCast, ←Real.rpow_mul hRp.le,he]
  rw [hpow] at hvp
  change c/(unitVol d)^β*(volume.real E)^β ≤ _
  calc
    _ ≤ c/(unitVol d)^β*(R^((d:ℝ)-7/2)*(unitVol d)^β) :=
      mul_le_mul_of_nonneg_left hvp (by positivity)
    _ = _ := by field_simp; ring

end PTZ.R506
