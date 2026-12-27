import Caloric.PackingSeparation
import Caloric.PackingCriticalPotential

/-! Uniform sparse-level mass estimates at **every** physical center.
Use disjoint true parabolic volume balls, rather than a scalar grid
proxy. The critical tail can then be split into [R_{k+1},v_k] and
[v_k,R_k] shells, avoiding an all-center nearest-point argument. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Finset Function

def packMeetingWords {n:ℕ} (k:ℕ) (z:SpaceTime n) (r:ℝ) : Finset (PackWord n (k+1)) :=
  by classical exact Finset.univ.filter (fun e=>(packBox (packExtend e) (k+1) ∩ ball z r).Nonempty)

theorem packMeetingWords_cover {n:ℕ} (k:ℕ) (z:SpaceTime n) (r:ℝ) :
    packSet n ∩ ball z r ⊆ ⋃ e∈packMeetingWords k z r,packBox (packExtend e) (k+1) := by
  classical
  intro w hw
  obtain ⟨e,he⟩ := mem_iUnion.mp (mem_iInter.mp hw.1 (k+1))
  exact mem_iUnion₂.mpr ⟨e,(show e∈packMeetingWords k z r from by unfold packMeetingWords;exact mem_filter.mpr ⟨Finset.mem_univ _,⟨w,he,hw.2⟩⟩),he⟩

theorem packMeetingWords_card {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n) {r:ℝ} (hr:0<r) :
    (packMeetingWords k z r).card ≤ ((4*r/packV n k+1)^(n+2):ℝ) := by
  classical
  let S:=packMeetingWords k z r
  let v:=packV n k
  have hv : 0<v := packV_pos n k
  have hne (e:S) : (packBox (packExtend e.val) (k+1) ∩ ball z r).Nonempty := by
    have h := e.property
    change e.val ∈ packMeetingWords k z r at h
    unfold packMeetingWords at h
    exact (mem_filter.mp h).2
  let c (e:S) : SpaceTime n:=Classical.choose (hne e)
  have hc (e:S) : c e∈packBox (packExtend e.val) (k+1) ∩ ball z r :=
    Classical.choose_spec (hne e)
  have hD : Pairwise (Disjoint on (fun e:S=>ball (c e) (v/4))) := by
    intro e f hef
    apply ball_disjoint_ball
    have hs := packBoxes_separated (fun h=>hef (Subtype.ext h)) (hc e).1 (hc f).1
    change 7*v/8≤dist (c e) (c f) at hs
    linarith
  have hsub : (⋃ e:S,ball (c e) (v/4))⊆ball z (r+v/4) := by
    intro w hw
    obtain ⟨e,he⟩:=mem_iUnion.mp hw
    have h1 : dist w (c e)<v/4 := he
    have h2 : dist (c e) z<r := (hc e).2
    change dist w z<r+v/4
    exact (dist_triangle w (c e) z).trans_lt (by linarith)
  have hvol := measure_mono (μ:=paraVolume n) hsub
  rw [measure_iUnion hD (fun _=>measurableSet_ball)] at hvol
  simp_rw [paraVolume_ball_simple hn _ (show 0<v/4 by positivity)] at hvol
  rw [paraVolume_ball_simple hn _ (show 0<r+v/4 by positivity)] at hvol
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hvol
  have hf : 0<paraVolumeFactor n := paraVolumeFactor_pos n
  have hfinite : ENNReal.ofReal (paraVolumeFactor n)*ENNReal.ofReal ((r+v/4)^(n+2))≠∞ := by finiteness
  have hreal := ENNReal.toReal_mono hfinite hvol
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_mul,ENNReal.toReal_ofReal hf.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal hf.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hcancel : (S.card:ℝ)*(v/4)^(n+2)≤(r+v/4)^(n+2) := by
    apply (mul_le_mul_iff_left₀ hf).mp
    convert hreal using 1 <;> ring
  have hs := (le_div_iff₀ (pow_pos (show 0<v/4 by positivity) _)).2 hcancel
  rw [←div_pow,show (r+v/4)/(v/4)=4*r/v+1 by field_simp [hv.ne'] <;> ring] at hs
  exact hs

theorem packMeasure_ball_count {n:ℕ} (k:ℕ) (z:SpaceTime n) (r:ℝ) :
    packMeasure n (ball z r)≤(packMeetingWords k z r).card*(packP n (k+1):ℝ≥0∞)⁻¹ := by
  have hfull : ∀ᵐ w ∂packMeasure n,w∈packSet n := ae_iff.mpr (packMeasure_supported n)
  have he : packMeasure n (ball z r)=packMeasure n (packSet n ∩ ball z r) := by
    apply measure_congr
    filter_upwards [hfull] with w hw
    simp [hw]
  rw [he]
  apply (measure_mono (packMeetingWords_cover k z r)).trans
  refine (measure_biUnion_finset_le _ _).trans_eq ?_
  simp_rw [packMeasure_box_mass]
  simp [nsmul_eq_mul]

theorem packMeasure_ball_uniform {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n)
    {r:ℝ} (hr:0<r) :
    packMeasure n (ball z r)≤
      ENNReal.ofReal ((4*r/packV n k+1)^(n+2))*(packP n (k+1):ℝ≥0∞)⁻¹ := by
  apply (packMeasure_ball_count k z r).trans
  apply mul_le_mul_left
  have h := ENNReal.ofReal_le_ofReal (packMeetingWords_card hn k z hr)
  simpa using h

theorem packMeasure_ball_small {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n) :
    packMeasure n (ball z (packV n k))≤(5:ℝ≥0∞)^(n+2)*(packP n (k+1):ℝ≥0∞)⁻¹ := by
  have h := packMeasure_ball_uniform hn k z (packV_pos n k)
  rw [show 4*packV n k/packV n k+1=5 by field_simp [(packV_pos n k).ne'] <;> ring,
    ENNReal.ofReal_pow (by norm_num)] at h
  norm_num at h ⊢
  exact h

theorem packMeasure_ball_large {n:ℕ} (hn:0<n) (k:ℕ) (z:SpaceTime n)
    {r:ℝ} (hr:packV n k≤r) :
    packMeasure n (ball z r)≤
      (ENNReal.ofReal ((5/packV n k)^(n+2))*(packP n (k+1):ℝ≥0∞)⁻¹)*
        ENNReal.ofReal (r^((n+2:ℕ):ℝ)) := by
  have hv:=packV_pos n k
  have hr0:=hv.trans_le hr
  apply (packMeasure_ball_uniform hn k z hr0).trans
  have h : 4*r/packV n k+1≤5/packV n k*r := by
    have h1 := (le_div_iff₀ hv).2 (by simpa using hr : 1*packV n k≤r)
    rw [show 4*r/packV n k=4*(r/packV n k) by ring,show 5/packV n k*r=5*(r/packV n k) by ring]
    linarith
  have hp := pow_le_pow_left₀ (by positivity : 0≤4*r/packV n k+1) h (n+2)
  calc
    _≤ENNReal.ofReal ((5/packV n k*r)^(n+2))*(packP n (k+1):ℝ≥0∞)⁻¹ :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hp) _
    _=_ := by rw [mul_pow,ENNReal.ofReal_mul (by positivity),Real.rpow_natCast];ac_rfl

end Caloric.Actual
