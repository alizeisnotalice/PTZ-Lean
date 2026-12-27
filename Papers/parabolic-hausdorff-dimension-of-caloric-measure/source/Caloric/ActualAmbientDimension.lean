import Caloric.ActualDensityCarrier

/-! Actual ambient parabolic Hausdorff dimension upper bound n+2.
Countable disjoint Vitali balls are measured by the true paraVolume
law. No Euclidean dimension for a snowflaked product is assumed. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Function

def paraVolumeFactor (n : ℕ) : ℝ :=
  2*(√π)^n/Gamma ((n:ℝ)/2+1)

theorem paraVolumeFactor_pos (n : ℕ) : 0<paraVolumeFactor n := by
  unfold paraVolumeFactor
  exact div_pos (mul_pos (by norm_num) (pow_pos (sqrt_pos.mpr Real.pi_pos) _))
    (Real.Gamma_pos_of_pos (by positivity))

theorem paraVolume_ball_simple {n : ℕ} (hn : 0<n) (z : SpaceTime n) {r : ℝ} (hr : 0<r) :
    paraVolume n (ball z r)=ENNReal.ofReal (paraVolumeFactor n)*ENNReal.ofReal (r^(n+2)) := by
  rw [paraVolume_ball hn z hr,←ENNReal.ofReal_pow hr.le,
    ←ENNReal.ofReal_mul (pow_nonneg hr.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _)
      (div_nonneg (pow_nonneg (sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le)),
    ←ENNReal.ofReal_mul (paraVolumeFactor_pos _).le]
  congr 1
  unfold paraVolumeFactor
  rw [pow_add]
  ring

theorem actual_fixed_radius_cover {n : ℕ} (z : SpaceTime n) (R : ℝ)
    {r : ℝ} (hr : 0<r) :
    ∃ U : Set (SpaceTime n),U.Countable ∧ U⊆ball z R ∧
      U.PairwiseDisjoint (fun w=>ball w r) ∧ ball z R⊆⋃ w : U,ball w.val (5*r) := by
  obtain ⟨U,hU,hD,hC⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (ball z R) id (fun _=>r) r (fun _ _=>le_rfl) 5 (by norm_num)
  have hCnt : U.Countable := hD.countable_of_nonempty_interior
    (fun w hw=>⟨w,by rw [isOpen_ball.interior_eq];exact mem_ball_self hr⟩)
  refine ⟨U,hCnt,hU,hD,?_⟩
  intro w hw
  obtain ⟨v,hv,hsub⟩ := hC w hw
  exact mem_iUnion.mpr ⟨⟨v,hv⟩,hsub (mem_ball_self hr)⟩

theorem actual_para_ball_dim_le {n : ℕ} (hn : 0<n) (z : SpaceTime n) {R : ℝ} (hR : 0<R) :
    dimH (ball z R)≤((n+2:ℕ):ℝ≥0∞) := by
  let r (N : ℕ) := 1/((N:ℝ)+1)
  have hr (N : ℕ) : 0<r N := by unfold r;positivity
  have hr1 (N : ℕ) : r N≤1 := by unfold r;apply (div_le_one (by positivity)).2;linarith [(Nat.cast_nonneg N : 0≤(N:ℝ))]
  choose U hcount hU hD hcover using fun N=>actual_fixed_radius_cover z R (hr N)
  letI (N : ℕ) : Countable (U N) := (hcount N).to_subtype
  let B (N : ℕ) (w : U N) := ball w.val (5*r N)
  let δ (N : ℕ) := ENNReal.ofReal (10/((N:ℝ)+1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hh : Tendsto (fun N : ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa [δ,div_eq_mul_inv,Function.comp_def] using ENNReal.tendsto_ofReal (hh.const_mul (10:ℝ))
  have hsmall (N : ℕ) (w : U N) : ediam (B N w)≤δ N := by
    exact (enlarged_ball_ediam_le (hr N).le).trans_eq (by unfold δ r;congr 1;ring)
  let k : ℝ≥0 := (n+2:ℕ)
  have hHaus := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
    (ι:=fun N=>U N) (k:ℝ) (ball z R) δ hδ B
    (Eventually.of_forall hsmall) (Eventually.of_forall hcover)
  let C := ENNReal.ofReal ((10:ℝ)^(n+2)/paraVolumeFactor n)
  have hC : C≠∞ := ENNReal.ofReal_ne_top
  let M := C*paraVolume n (ball z (R+1))
  have hM : M≠∞ := by
    unfold M
    rw [paraVolume_ball_simple hn z (by linarith)]
    finiteness
  have hsum (N : ℕ) : (∑' w : U N,ediam (B N w)^(k:ℝ))≤M := by
    have hterm (w : U N) : ediam (B N w)^(k:ℝ)≤C*paraVolume n (ball w.val (r N)) := by
      calc
        _≤(ENNReal.ofReal (10*r N))^(k:ℝ) :=
          ENNReal.rpow_le_rpow (enlarged_ball_ediam_le (hr N).le) (by positivity)
        _=C*paraVolume n (ball w.val (r N)) := by
          rw [paraVolume_ball_simple hn _ (hr N)]
          unfold C k
          change (ENNReal.ofReal (10*r N))^((n+2:ℕ):ℝ)=_
          rw [ENNReal.rpow_natCast,←ENNReal.ofReal_pow (by positivity),←mul_assoc,
            ←ENNReal.ofReal_mul (div_nonneg (by positivity) (paraVolumeFactor_pos _).le),
            ←ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by positivity) (paraVolumeFactor_pos _).le)
              (paraVolumeFactor_pos _).le)]
          congr 1
          rw [mul_pow]
          field_simp [(paraVolumeFactor_pos _).ne']
    have hd : Pairwise (Disjoint on (fun w : U N=>ball w.val (r N))) := by
      intro w v hwv
      exact hD N w.property v.property (fun he=>hwv (Subtype.ext he))
    have hsub : (⋃ w : U N,ball w.val (r N))⊆ball z (R+1) := by
      intro y hy
      obtain ⟨w,hw⟩ := mem_iUnion.mp hy
      have hW : dist w.val z<R := hU N w.property
      have hY : dist y w.val<r N := hw
      change dist y z<R+1
      exact (dist_triangle y w.val z).trans_lt (by linarith [hr1 N])
    calc
      _≤∑' w : U N,C*paraVolume n (ball w.val (r N)) := ENNReal.tsum_le_tsum hterm
      _≤M := by
        rw [ENNReal.tsum_mul_left,←measure_iUnion hd (fun _=>measurableSet_ball)]
        unfold M
        exact mul_le_mul_right (measure_mono hsub) _
  have hlim : liminf (fun N=>∑' w : U N,ediam (B N w)^(k:ℝ)) atTop≤M :=
    (liminf_le_liminf (Eventually.of_forall hsum)).trans_eq (liminf_const M)
  exact dimH_le_of_hausdorffMeasure_ne_top (ne_top_of_le_ne_top hM (hHaus.trans hlim))

theorem actual_para_ambient_dim_le {n : ℕ} (hn : 0<n) :
    dimH (univ : Set (SpaceTime n))≤((n+2:ℕ):ℝ≥0∞) := by
  let z : SpaceTime n := (0,timeMake 0)
  have he : (univ : Set (SpaceTime n))=⋃ N : ℕ,ball z ((N:ℝ)+1) := by
    ext w
    simp only [mem_univ,true_iff,mem_iUnion,mem_ball]
    obtain ⟨N,hN⟩ := exists_nat_gt (dist w z)
    exact ⟨N,by linarith⟩
  rw [he,dimH_iUnion]
  exact iSup_le fun N=>actual_para_ball_dim_le hn z (by positivity)

theorem actual_upperDim_le_ambient {n : ℕ} (hn : 0<n) (μ : Measure (SpaceTime n)) :
    upperMeasureDim μ≤((n+2:ℕ):ℝ≥0∞) :=
  (upperMeasureDim_le_carrier μ MeasurableSet.univ (by simp)).trans (actual_para_ambient_dim_le hn)

end Caloric.Actual
