import Directional.ActualAxisConjugation
namespace Directional
open MeasureTheory Set Filter Metric Bornology Real
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma axialParam_abs_mul_norm_le {v:V} (hv:v≠0) (x:V):
    |axialParam v x| *‖v‖≤‖x‖:=by
  have h:=norm_pos_iff.mpr hv
  unfold axialParam
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖v‖),div_mul_eq_mul_div,
    mul_div_assoc,show ‖v‖/‖v‖^2=‖v‖⁻¹ by field_simp <;> ring]
  rw [←div_eq_mul_inv,div_le_iff₀ h]
  exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)

lemma transversePart_norm_le_twice {v:V} (hv:v≠0) (x:V):
    ‖transversePart v x‖≤2*‖x‖:=by
  unfold transversePart
  calc
    ‖x-axialParam v x•v‖ ≤ ‖x‖+‖axialParam v x•v‖:=norm_sub_le _ _
    _ ≤ ‖x‖+‖x‖:=by rw [norm_smul,Real.norm_eq_abs];gcongr;exact axialParam_abs_mul_norm_le hv x
    _=_:=by ring

lemma axialParam_scale_axis {v:V} {k:ℝ}(hk:0<k)(x:V):
    axialParam (k•v) x=axialParam v x/k:=by
  by_cases hv:v=0
  · simp [hv,axialParam]
  · unfold axialParam
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    field_simp [hk.ne',norm_ne_zero_iff.mpr hv] <;> ring

lemma transversePart_scale_axis {v:V} {k:ℝ}(hk:0<k)(x:V):
    transversePart (k•v) x=transversePart v x:=by
  unfold transversePart
  rw [axialParam_scale_axis hk,smul_smul,div_mul_cancel₀ _ hk.ne']

lemma axialParam_scale_input (v x:V) (k:ℝ):
    axialParam v (k•x)=k*axialParam v x:=by
  unfold axialParam
  rw [real_inner_smul_right]
  ring

lemma transversePart_scale_input (v x:V) (k:ℝ):
    transversePart v (k•x)=k•transversePart v x:=by
  unfold transversePart
  rw [axialParam_scale_input,smul_sub,smul_smul]

lemma tube_dilate_axis_set (c v:V) (r:ℝ) {k:ℝ}(hk:0<k):
    circularTube c (k•v) (k*r) 1=circularTube c v (k*r) k:=by
  ext x
  change (|axialParam (k•v) (x-c)|≤1/2∧‖transversePart (k•v) (x-c)‖≤k*r)↔
    (|axialParam v (x-c)|≤k/2∧‖transversePart v (x-c)‖≤k*r)
  rw [axialParam_scale_axis hk,transversePart_scale_axis hk,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  ring_nf

lemma tube_dilate_center_zero (v:V) (r:ℝ) {k:ℝ}(hk:0<k):
    circularTube (0:V) (k•v) (k*r) 1=k•circularTube (0:V) v r 1:=by
  ext x
  constructor
  · intro hx
    rw [tube_dilate_axis_set _ _ _ hk] at hx
    change |axialParam v (x-0)|≤k/2∧‖transversePart v (x-0)‖≤k*r at hx
    simp only [sub_zero] at hx
    refine Set.mem_smul_set.mpr ⟨k⁻¹•x,?_,?_⟩
    · change |axialParam v (k⁻¹•x-0)|≤1/2∧‖transversePart v (k⁻¹•x-0)‖≤r
      have hxi:0<k⁻¹:=inv_pos.mpr hk
      rw [sub_zero,axialParam_scale_input,transversePart_scale_input,abs_mul,abs_of_pos hxi,
        norm_smul,Real.norm_eq_abs,abs_of_pos hxi]
      constructor
      · apply le_trans (mul_le_mul_of_nonneg_left hx.1 hxi.le)
        field_simp <;> ring
      · apply le_trans (mul_le_mul_of_nonneg_left hx.2 hxi.le)
        field_simp <;> ring
    · rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
  · intro hx
    obtain ⟨y,hy,rfl⟩:=Set.mem_smul_set.mp hx
    change |axialParam v (y-0)|≤1/2∧‖transversePart v (y-0)‖≤r at hy
    simp only [sub_zero] at hy
    rw [tube_dilate_axis_set _ _ _ hk]
    change |axialParam v (k•y-0)|≤k/2∧‖transversePart v (k•y-0)‖≤k*r
    rw [sub_zero,axialParam_scale_input,transversePart_scale_input,abs_mul,abs_of_pos hk,
      norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact ⟨(mul_le_mul_of_nonneg_left hy.1 hk.le).trans_eq (by ring),
      mul_le_mul_of_nonneg_left hy.2 hk.le⟩

theorem tube_dilate_volume (μ:Measure V) [μ.IsAddHaarMeasure] (c v:V) (r:ℝ)
    {k:ℝ}(hk:0<k):
    μ (circularTube c (k•v) (k*r) 1)=ENNReal.ofReal (k^Module.finrank ℝ V)*μ (circularTube c v r 1):=by
  rw [tube_center_measure μ c,tube_center_measure μ c,tube_dilate_center_zero v r hk,
    Measure.addHaar_smul_of_nonneg μ hk.le]

lemma ball_subset_axial_tube {c v:V}(hv:v≠0){r:ℝ}(hr:0<r):
    ball c (r/2)⊆circularTube c v r (r/‖v‖):=by
  intro x hx
  have h:=norm_pos_iff.mpr hv
  rw [mem_ball,dist_eq_norm] at hx
  refine ⟨?_,?_⟩
  · -- axial component is at most norm of the displacement
    have hA:=axialParam_abs_mul_norm_le hv (x-c)
    have hR: r / ‖v‖ / 2 * ‖v‖=r/2:=by field_simp <;> ring
    exact (mul_le_mul_right h).mp (hA.trans (hx.le.trans_eq hR.symm))
  · linarith [transversePart_norm_le_twice hv (x-c)]

lemma tube_proper_volume_nonzero (μ:Measure V)[μ.IsAddHaarMeasure] {P:ActualTube V}(hP:tubeProper P):
    μ (P.set 1)≠0:=by
  have hv:norm (P.displacement)≠0:=hP.1.ne'
  have hb:=ball_subset_axial_tube (c:=P.center) (norm_ne_zero_iff.mp hv) hP.2.1
  have hsub:circularTube P.center P.displacement P.radius (P.radius/‖P.displacement‖)⊆P.set 1:=by
    intro x hx
    exact ⟨hx.1.trans (div_le_div_of_nonneg_right ((div_le_iff₀ hP.1).mpr (by simpa using hP.2.2)) (by norm_num)),hx.2⟩
  have hball:0<μ (ball P.center (P.radius/2)):=measure_ball_pos μ _ (by linarith [hP.2.1])
  exact (hball.trans_le (measure_mono (hb.trans hsub))).ne'

lemma tube_proper_volume_finite (μ:Measure V)[μ.IsAddHaarMeasure] (P:ActualTube V):
    μ (P.set 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne

end
end Directional
