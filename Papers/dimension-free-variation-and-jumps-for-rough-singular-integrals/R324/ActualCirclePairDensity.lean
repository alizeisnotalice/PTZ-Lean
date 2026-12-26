import R324.ActualAngularMultiplierHigh
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000

lemma unit_mul_conj_eq_one {u:ℂ}(hu:‖u‖=1):u*conj u=1:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

lemma unit_conj_eq_inv {u:ℂ}(hu:‖u‖=1):conj u=u⁻¹:=by
  have hn:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  apply (mul_right_cancel₀ hn)
  rw [mul_comm (conj u),unit_mul_conj_eq_one hu,inv_mul_cancel₀ hn]

/-- Exact chord-product identity behind the conditional pair density.
It avoids differentiating the angular projection near its endpoints. -/
lemma unit_real_difference_chord_product {u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1):
    2 * |u.re-v.re|=‖u-v‖*‖u*v-1‖:=by
  have hn:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hm:v≠0:=by intro h;rw [h,norm_zero] at hv;norm_num at hv
  have he:((2*(u.re-v.re):ℝ):ℂ)*(u*v)=(u-v)*(u*v-1):=by
    have hr:((2*u.re:ℝ):ℂ)=u+conj u:=by apply Complex.ext <;> simp <;> ring
    have hs:((2*v.re:ℝ):ℂ)=v+conj v:=by apply Complex.ext <;> simp <;> ring
    have hr':((2*(u.re-v.re):ℝ):ℂ)=((2*u.re:ℝ):ℂ)-((2*v.re:ℝ):ℂ):=by push_cast;ring
    rw [hr',hr,hs,unit_conj_eq_inv hu,unit_conj_eq_inv hv]
    field_simp [hn,hm]
    <;> ring
  have hh:=congrArg norm he
  rw [norm_mul,norm_mul,hu,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),norm_mul] at hh
  simpa using hh

lemma circle_pair_sublevel_subset (w:ℂ)(hw:‖w‖=1)(y:Circle){δ:ℝ}(hδ:0≤δ):
    {z:Circle| abs (((z:ℂ)*w).re-((y:ℂ)*w).re) ≤ δ} ⊆
      {z:Circle| abs (((z:ℂ)*(w*conj ((y:ℂ)*w)*I)).re) ≤ Real.sqrt (2*δ)} ∪
      {z:Circle| abs (((z:ℂ)*(w*((y:ℂ)*w)*I)).re) ≤ Real.sqrt (2*δ)}:=by
  intro z hz
  let u:ℂ:=(z:ℂ)*w
  let v:ℂ:=(y:ℂ)*w
  have hu:‖u‖=1:=by unfold u;rw [norm_mul,Circle.norm_coe,hw,one_mul]
  have hv:‖v‖=1:=by unfold v;rw [norm_mul,Circle.norm_coe,hw,one_mul]
  have hP:‖u-v‖*‖u*v-1‖≤2*δ:=by
    rw [←unit_real_difference_chord_product hu hv]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  have hAlt:‖u-v‖≤Real.sqrt (2*δ)∨‖u*v-1‖≤Real.sqrt (2*δ):=by
    by_contra h
    push_neg at h
    have hPos:0<‖u-v‖:=lt_of_le_of_lt (Real.sqrt_nonneg _) h.1
    have hh:Real.sqrt (2*δ)*Real.sqrt (2*δ)<‖u-v‖*‖u*v-1‖:=
      (mul_le_mul_of_nonneg_right h.1.le (Real.sqrt_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h.2 hPos)
    rw [←pow_two,Real.sq_sqrt (by positivity)] at hh
    exact (not_lt_of_ge hP) hh
  rcases hAlt with h|h
  · left
    have he:u*conj v*I=(u-v)*conj v*I+I:=by
      have hv1:=unit_mul_conj_eq_one hv
      calc
        _=(u-v)*conj v*I+(v*conj v)*I:=by ring
        _=_:=by rw [hv1,one_mul]
    change |((z:ℂ)*(w*conj v*I)).re|≤_
    have hAssoc:(z:ℂ)*(w*conj v*I)=u*conj v*I:=by unfold u;ring
    rw [hAssoc]
    rw [he,Complex.add_re,Complex.I_re,add_zero]
    have hN:‖(u-v)*conj v*I‖=‖u-v‖:=by rw [norm_mul,norm_mul,Complex.norm_conj,hv,Complex.norm_I,mul_one,mul_one]
    exact (Complex.abs_re_le_norm _).trans (hN.trans_le h)
  · right
    have he:u*v*I=(u*v-1)*I+I:=by ring
    change |((z:ℂ)*(w*v*I)).re|≤_
    have hAssoc:(z:ℂ)*(w*v*I)=u*v*I:=by unfold u;ring
    rw [hAssoc]
    rw [he,Complex.add_re,Complex.I_re,add_zero]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,Complex.norm_I,mul_one];exact h)

/-- Actual conditional Haar small-difference bound. Uniform in the
second point, including angular projection endpoints. -/
theorem actual_circle_pair_small (w:ℂ)(hw:‖w‖=1)(y:Circle){δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (((z:ℂ)*w).re-((y:ℂ)*w).re) ≤ δ}≤
      ENNReal.ofReal (2*Real.sqrt (2*δ)):=by
  have h1:‖w*conj ((y:ℂ)*w)*I‖=1:=by
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_mul,Circle.norm_coe,hw,Complex.norm_I];norm_num
  have h2:‖w*((y:ℂ)*w)*I‖=1:=by
    rw [norm_mul,norm_mul,norm_mul,Circle.norm_coe,hw,Complex.norm_I];norm_num
  refine (measure_mono (circle_pair_sublevel_subset w hw y hδ)).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (actual_circle_small_dot _ h1 (Real.sqrt_nonneg _))
    (actual_circle_small_dot _ h2 (Real.sqrt_nonneg _))).trans_eq ?_
  rw [←ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  congr 1
  ring
end
end R324
