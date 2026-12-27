import Caloric.ActualHeatPolarAC
import Mathlib.Analysis.SpecificLimits.Basic

/-! Exact Hausdorff-null cover extraction with all actual centers
in the target (when nonempty) and strictly positive radii. Zero
diameter sets receive a summable positive-radius reserve. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1800000

theorem actual_hausdorff_null_set_cover {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {d:ℕ}(hd:0<d){E:Set X}(hE:μH[(d:ℝ)] E=0)
    {ε:ℝ}(hε:0<ε):
    ∃U:ℕ→Set X,(E⊆⋃j,U j)∧(∀j,ediam (U j)≤1)∧
      (∑'j,(ediam (U j))^d)<ENNReal.ofReal ε:=by
  let b:=ENNReal.ofReal ε
  have hb:0<b:=ENNReal.ofReal_pos.mpr hε
  have hI:(⨅ (U:ℕ→Set X) (_:E⊆⋃j,U j) (_:∀j,ediam (U j)≤(1:ℝ≥0∞)),
      ∑'j,⨆ _:(U j).Nonempty,ediam (U j)^(d:ℝ))≤μH[(d:ℝ)] E:=by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup_of_le (1:ℝ≥0∞) (le_iSup_of_le (by norm_num:0<(1:ℝ≥0∞)) le_rfl)
  have hh:=hI.trans_lt (show μH[(d:ℝ)] E<b by rw [hE];exact hb)
  simp only [iInf_lt_iff] at hh
  obtain ⟨U,hCov,hDiam,hCost⟩:=hh
  refine ⟨U,hCov,hDiam,(ENNReal.tsum_le_tsum (fun j=>?_)).trans_lt hCost⟩
  by_cases h:(U j).Nonempty
  · rw [←ENNReal.rpow_natCast]
    exact le_iSup_of_le h le_rfl
  · have he:U j=∅:=not_nonempty_iff_eq_empty.mp h
    simp [he,hd.ne']

theorem actual_hausdorff_null_ball_cover {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    {d:ℕ}(hd:0<d){E:Set X}(hEn:E.Nonempty)(hE:μH[(d:ℝ)] E=0)
    {ε:ℝ}(hε:0<ε):
    ∃(x:ℕ→X)(r:ℕ→ℝ),(∀j,x j∈E)∧(∀j,0<r j)∧(E⊆⋃j,ball (x j) (r j))∧
      (∑'j,ENNReal.ofReal ((r j)^d))≤ENNReal.ofReal ε:=by
  let δ:=ε/(4*2^d)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨U,hCov,hDiam,hCost⟩:=actual_hausdorff_null_set_cover hd hE hδ
  let x(j:ℕ):X:=if h:(U j∩E).Nonempty then h.some else hEn.some
  have hxE(j:ℕ):x j∈E:=by
    unfold x;split_ifs with h
    · exact h.some_mem.2
    · exact hEn.some_mem
  have hxU(j:ℕ)(h:(U j∩E).Nonempty):x j∈U j:=by
    unfold x;rw [dif_pos h];exact h.some_mem.1
  let a:ℝ:=min 1 (ε/4)
  have ha:0<a:=lt_min (by norm_num) (by positivity)
  have ha1:a≤1:=min_le_left _ _
  let v(j:ℕ):ℝ:=a*(1/2:ℝ)^(j+1)
  let D(j:ℕ):ℝ:=(ediam (U j)).toReal
  have hD(j:ℕ):0≤D j:=ENNReal.toReal_nonneg
  have hDT(j:ℕ):ediam (U j)≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (hDiam j)
  have hv(j:ℕ):0<v j:=by unfold v;positivity
  have hv1(j:ℕ):v j≤1:=by
    unfold v
    exact (mul_le_of_le_one_right ha.le (pow_le_one₀ (by norm_num) (by norm_num))).trans ha1
  let r(j:ℕ):ℝ:=max (2*D j) (v j)
  have hr(j:ℕ):0<r j:=(hv j).trans_le (le_max_right _ _)
  have hBall:E⊆⋃j,ball (x j) (r j):=by
    intro y hy
    obtain ⟨j,hj⟩:=mem_iUnion.mp (hCov hy)
    have hIn:(U j∩E).Nonempty:=⟨y,hj,hy⟩
    have hDist:dist y (x j)≤D j:=by
      have h:=edist_le_ediam_of_mem hj (hxU j hIn)
      have hR:=ENNReal.toReal_mono (hDT j) h
      rwa [edist_dist,ENNReal.toReal_ofReal dist_nonneg] at hR
    refine mem_iUnion.2 ⟨j,?_⟩
    change dist y (x j)<r j
    by_cases hZero:D j=0
    · exact (hDist.trans_eq hZero).trans_lt (hr j)
    · exact hDist.trans_lt ((by linarith [lt_of_le_of_ne (hD j) (Ne.symm hZero)] : D j<2*D j).trans_le
        (le_max_left _ _))
  have hVpow(j:ℕ):(v j)^d≤v j:=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left (hv j).le (pow_le_one₀ (hv j).le (hv1 j))
  have hVs:(∑'j,ENNReal.ofReal (v j))=ENNReal.ofReal a:=by
    have he(j:ℕ):ENNReal.ofReal (v j)=ENNReal.ofReal a*(2⁻¹:ℝ≥0∞)^(j+1):=by
      unfold v
      rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
      rw [show (1/2:ℝ)=2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num),show ENNReal.ofReal (2:ℝ)=2 by norm_num]
    simp_rw [he]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
    have h:1-(2⁻¹:ℝ≥0∞)=2⁻¹:=by norm_num
    rw [h,inv_inv,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),mul_one]
  have hTerm(j:ℕ):ENNReal.ofReal ((r j)^d)≤
      (2:ℝ≥0∞)^d*(ediam (U j))^d+ENNReal.ofReal (v j):=by
    have hP:(r j)^d≤(2*D j)^d+(v j)^d:=by
      unfold r
      rcases le_total (2*D j) (v j) with h|h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    apply (ENNReal.ofReal_le_ofReal (hP.trans (add_le_add (le_refl _) (hVpow j)))).trans_eq
    rw [ENNReal.ofReal_add (pow_nonneg (by positivity :0≤2*D j) _) (hv j).le,
      mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),
      ENNReal.ofReal_pow (hD j),ENNReal.ofReal_toReal (hDT j)]
    norm_num
  have hSum:(∑'j,ENNReal.ofReal ((r j)^d))≤(2:ℝ≥0∞)^d*ENNReal.ofReal δ+ENNReal.ofReal a:=by
    calc
      _≤(∑'j,((2:ℝ≥0∞)^d*(ediam (U j))^d+ENNReal.ofReal (v j))):=ENNReal.tsum_le_tsum hTerm
      _≤_:=by rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,hVs];gcongr
  refine ⟨x,r,hxE,hr,hBall,hSum.trans ?_⟩
  rw [←show ENNReal.ofReal (2:ℝ)=2 by norm_num,←ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) ha.le]
  apply ENNReal.ofReal_le_ofReal
  have he:2^d*δ=ε/4:=by unfold δ;field_simp <;> ring
  rw [he]
  exact (add_le_add (le_refl _) (min_le_right _ _)).trans (by linarith)

end Caloric.Actual
