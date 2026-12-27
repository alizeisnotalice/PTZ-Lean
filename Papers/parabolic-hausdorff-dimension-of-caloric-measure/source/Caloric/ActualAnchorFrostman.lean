import Caloric.ActualAnchorTree
import Caloric.ActualAnchorScalarMass

/-! Draft deterministic physical interval law and uniform
Frostman estimate for arbitrary retained choices. Each cylinder
mass is from the actual infinite-product probability. -/
noncomputable section
open scoped ENNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Finset Metric

theorem anchorTimeMeasure_interval_level {K B : ℕ} [NeZero K] (hB : 1<B)
    (pick : ℕ→ℝ→Fin K↪Fin B) (a l v : ℝ) (hv : 0≤v) (j : ℕ) :
    (anchorTimeMeasure pick a (Icc l (l+v))).toReal≤
      (v/anchorRad B j+2)*((K:ℝ)⁻¹)^j := by
  classical
  let r := anchorRad B j
  have hB0 : 0<B := zero_lt_one.trans hB
  have hr : 0<r := anchorRad_pos hB0 j
  let F (e : Fin j→Fin K) := anchorLeft pick a (anchorExtend e) j
  let S := univ.filter (fun e : Fin j→Fin K=>l-r≤F e ∧ F e≤l+v)
  have hFinj : Function.Injective F := by
    intro e f he
    have h := anchorLeft_prefix_injective hB0 pick a j he
    funext i
    simpa [F,anchorExtend_prefix] using (h i i.isLt)
  have hCard : (S.card:ℝ)≤v/r+2 := by
    have hBounds (x : ℝ) (hx : x∈S.image F) : l-r≤x ∧ x≤l+v := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp he).2
    have hGap (x : ℝ) (hx : x∈S.image F) (y : ℝ) (hy : y∈S.image F) (hxy : x<y) :
        r≤y-x := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
      let u := anchorGridIndex pick a (anchorExtend e) j
      let w := anchorGridIndex pick a (anchorExtend f) j
      have hE : F e=a+(u:ℝ)*r := anchorLeft_grid hB0 pick a _ _
      have hF : F f=a+(w:ℝ)*r := anchorLeft_grid hB0 pick a _ _
      have huw : u<w := by
        by_contra! h
        have hh := mul_le_mul_of_nonneg_right (show (w:ℝ)≤u by exact_mod_cast h) hr.le
        linarith
      have hh : (u:ℝ)+1≤w := by exact_mod_cast Nat.succ_le_of_lt huw
      nlinarith [mul_le_mul_of_nonneg_right hh hr.le]
    have hc := real_separated_card_bound hr (by linarith : l-r≤l+v) hBounds hGap
    rw [card_image_of_injective _ hFinj] at hc
    have he : ((l+v)-(l-r))/r+1=v/r+2 := by field_simp [hr.ne'] <;> ring
    rwa [he] at hc
  have hCover : anchorLimit pick a ⁻¹' Icc l (l+v)⊆⋃ e∈S,anchorPrefixCylinder j e := by
    intro ω hω
    let e (i : Fin j) := ω i
    have heq : F e=anchorLeft pick a ω j := anchorLeft_prefix_congr pick a j
      (fun k hk=>by simpa [e] using anchorExtend_prefix e ⟨k,hk⟩)
    have hb := anchorLimit_bounds hB0 pick a ω j
    change l≤anchorLimit pick a ω ∧ anchorLimit pick a ω≤l+v at hω
    have hf : l-r≤F e ∧ F e≤l+v := by
      rw [heq]
      constructor
      · have h := hb.2
        unfold anchorRight at h
        linarith [hω.1]
      · exact hb.1.trans hω.2
    exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf⟩,fun _=>rfl⟩⟩
  have hμ : anchorTimeMeasure pick a (Icc l (l+v))≤
      (S.card:ℝ≥0∞)*((K:ℝ≥0∞)⁻¹)^j := by
    unfold anchorTimeMeasure
    rw [Measure.map_apply (anchorLimit_measurable hB pick a) measurableSet_Icc]
    apply (measure_mono hCover).trans
    have hm := measure_biUnion_finset_le (μ:=anchorDigitMeasure K) S (anchorPrefixCylinder j)
    simp_rw [anchorPrefixCylinder_mass] at hm
    simpa [nsmul_eq_mul] using hm
  have hfin : (S.card:ℝ≥0∞)*((K:ℝ≥0∞)⁻¹)^j≠⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne K)))
  have hμR := ENNReal.toReal_mono hfin hμ
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast] at hμR
  exact hμR.trans (mul_le_mul_of_nonneg_right hCard (by positivity))

theorem anchorRad_find {B : ℕ} (hB : 1<B) {v : ℝ} (hv : 0<v) (hv1 : v≤1) :
    ∃ k,anchorRad B (k+1)≤v ∧ v≤anchorRad B k := by
  have hT := anchorRad_tendsto hB
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hT.eventually (Iio_mem_nhds hv))
  have hex : ∃ k,anchorRad B (k+1)≤v :=
    ⟨N,(hN _ (Nat.le_succ N)).le⟩
  let k := Nat.find hex
  refine ⟨k,Nat.find_spec hex,?_⟩
  cases hk:k with
  | zero => simpa [anchorRad,hk] using hv1
  | succ m =>
    by_contra! h
    have h' := Nat.find_min' hex h.le
    omega

/-- Original numerical anchor estimate on every interval of positive
length at most one. The factor six follows without logarithmic
rounding from B≥16, K=B/2. -/
theorem anchorTimeMeasure_frostman {K : ℕ} (hK : 16≤K) [NeZero K]
    (pick : ℕ→ℝ→Fin K↪Fin (2*K)) (a l v : ℝ) (hv : 0<v) (hv1 : v≤1) :
    (anchorTimeMeasure pick a (Icc l (l+v))).toReal≤6*v^(3/4:ℝ) := by
  have hB : 1<2*K := by omega
  obtain ⟨k,hlo,hhi⟩ := anchorRad_find hB hv hv1
  refine (anchorTimeMeasure_interval_level hB pick a l v hv.le (k+1)).trans ?_
  have hK0 : (K:ℝ)≠0 := by positivity
  have hEq : (K:ℝ)⁻¹=2/((2:ℝ)*(K:ℝ)) := by field_simp [hK0]
  simp only [anchorRad,Nat.cast_mul,Nat.cast_ofNat] at hlo hhi ⊢
  rw [hEq]
  exact anchor_scale_mass_six (by exact_mod_cast (show 16≤2*K by omega)) hv hv1 k hlo hhi

end Caloric.Actual
