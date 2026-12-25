import R407.GPPWResolventSeries
namespace R407
open MeasureTheory intervalIntegral
noncomputable section

lemma gppwD_le_four (θ:ℝ) : gppwD θ≤4 := by unfold gppwD; nlinarith
lemma gppwWeight_le_sq (θ:ℝ) : gppwWeight θ≤θ^2 := by
  unfold gppwWeight
  rw [div_le_iff₀ (gppwD_pos θ)]
  exact (Real.sin_sq_le_sq).trans (by nlinarith [mul_nonneg (sq_nonneg θ) (sub_nonneg.mpr (gppwD_ge θ))])
lemma gppw_sin_lower_half {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2) : θ/2≤Real.sin θ := by
  have h:=Real.mul_le_sin h0 hπ
  have hpi : (1/2:ℝ)≤2/Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  exact (by nlinarith [mul_le_mul_of_nonneg_right hpi h0] : θ/2≤2/Real.pi*θ).trans h
lemma gppwWeight_lower_sq {θ:ℝ} (h0:0≤θ) (hπ:θ≤Real.pi/2):
    θ^2/16 ≤gppwWeight θ := by
  unfold gppwWeight
  rw [le_div_iff₀ (gppwD_pos θ)]
  have h:=gppw_sin_lower_half h0 hπ
  have hs:=sq_le_sq₀ (by positivity : 0≤θ/2) ((show 0≤θ/2 by positivity).trans h) |>.mpr h
  nlinarith [mul_le_mul_of_nonneg_left (gppwD_le_four θ) (show 0≤θ^2/16 by positivity)]

lemma gppw_realDen (ρ θ:ℝ) :
    gppwDen (ρ:ℂ) θ = ((1-ρ)^2+2*ρ*(1-Real.cos θ):ℝ) := by
  unfold gppwDen
  push_cast
  ring
lemma gppw_realDen_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    (ε+θ)^2/16 ≤ ‖gppwDen ((1-ε:ℝ):ℂ) θ‖ ∧
      ‖gppwDen ((1-ε:ℝ):ℂ) θ‖ ≤ ε^2+θ^2 := by
  rw [gppw_realDen,Complex.norm_real,Real.norm_eq_abs]
  have hn : 0≤(1-(1-ε))^2+2*(1-ε)*(1-Real.cos θ) := by
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr (Real.cos_le_one θ)))
  rw [abs_of_nonneg hn]
  have hcos := Real.cos_le_one_sub_mul_cos_sq (x:=θ) (by rw [abs_of_nonneg hθ.1]; exact hθ.2)
  have hpi : (1/8:ℝ)≤2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity : 0<Real.pi^2)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hc : θ^2/8≤1-Real.cos θ := by
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg θ)]
  have hlow : θ^2/8≤2*(1-ε)*(1-Real.cos θ) := by
    have h := mul_nonneg (show 0≤2*(1-ε)-1 by linarith) (sub_nonneg.mpr (Real.cos_le_one θ))
    nlinarith
  constructor
  · nlinarith [sq_nonneg (ε-θ)]
  · have h:=Real.one_sub_sq_div_two_le_cos (x:=θ)
    have hmul:=mul_nonneg (by linarith : 0≤2*(1-ε)) (show 0≤θ^2/2-(1-Real.cos θ) by linarith)
    nlinarith [mul_nonneg he.le (sq_nonneg θ)]

lemma gppw_realNum_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2):
    2/3≤ ‖(1:ℂ)-((1-ε:ℝ):ℂ)^2/3‖ ∧ ‖(1:ℂ)-((1-ε:ℝ):ℂ)^2/3‖≤1 := by
  have h : 0≤(1-ε)^2 ∧ (1-ε)^2≤1 := ⟨sq_nonneg _,by nlinarith⟩
  have hcast : (1:ℂ)-((1-ε:ℝ):ℂ)^2/3 = ((1-(1-ε)^2/3:ℝ):ℂ) := by push_cast; ring
  rw [hcast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.2])]
  constructor <;> linarith [h.1,h.2]
lemma gppw_realResolvent_upper {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖≤16/(ε+θ)^2 := by
  unfold gppwResolvent
  rw [norm_div]
  have hb:=gppw_realDen_bounds he he2 hθ
  have hn:=gppw_realNum_bounds he he2
  have hθ0 := hθ.1
  have hpos : 0<(ε+θ)^2/16 := by positivity
  calc
    _ ≤ 1/((ε+θ)^2/16) := (div_le_div_of_nonneg_right hn.2 (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by norm_num) hpos hb.1)
    _ = _ := by field_simp <;> norm_num

lemma gppw_realResolvent_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (ε/2) ε) : 1/(3*ε^2)≤‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖ := by
  have hθ' : θ∈Set.Icc 0 Real.pi := ⟨by linarith [hθ.1],by linarith [hθ.2,Real.pi_gt_three]⟩
  have hb:=gppw_realDen_bounds he he2 hθ'
  have hn:=gppw_realNum_bounds he he2
  have hθ0:=hθ'.1
  have hpos : 0<‖gppwDen ((1-ε:ℝ):ℂ) θ‖ := lt_of_lt_of_le (by positivity) hb.1
  have hD : ‖gppwDen ((1-ε:ℝ):ℂ) θ‖≤2*ε^2 := by
    have hsq:=sq_le_sq₀ hθ'.1 he.le |>.mpr hθ.2
    linarith [hb.2]
  unfold gppwResolvent
  rw [norm_div]
  calc
    _ = (2/3)/(2*ε^2) := by ring
    _ ≤ (2/3)/‖gppwDen ((1-ε:ℝ):ℂ) θ‖ :=
      div_le_div_of_nonneg_left (by norm_num) hpos hD
    _ ≤ _ := div_le_div_of_nonneg_right hn.1 hpos.le

lemma gppw_imagDen (ρ θ:ℝ) :
    gppwDen (Complex.I*(ρ:ℂ)) θ =
      ((1-ρ^2:ℝ):ℂ)-Complex.I*((2*ρ*Real.cos θ:ℝ):ℂ) := by
  unfold gppwDen
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring
lemma gppw_center_cos (θ:ℝ) :
    Real.cos θ = -Real.sin (θ-Real.pi/2) := by
  rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring
lemma gppw_abs_cos_bounds {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    |θ-Real.pi/2|/2≤|Real.cos θ| ∧ |Real.cos θ|≤|θ-Real.pi/2| := by
  rw [gppw_center_cos,abs_neg]
  have ht : |θ-Real.pi/2|≤Real.pi/2 := by
    rw [abs_le]; constructor <;> linarith [hθ.1,hθ.2]
  have he : |Real.sin (θ-Real.pi/2)| = Real.sin |θ-Real.pi/2| := by
    by_cases h:0≤θ-Real.pi/2
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hθ.2]))]
    · have h' : 0≤-(θ-Real.pi/2) := by linarith
      rw [abs_of_neg (lt_of_not_ge h),Real.sin_neg,abs_of_nonpos]
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi h' (by linarith [hθ.1,Real.pi_pos])
      rw [Real.sin_neg] at hsin
      linarith
  exact ⟨by rw [he]; exact gppw_sin_lower_half (abs_nonneg _) ht,Real.abs_sin_le_abs⟩

lemma gppw_imagDen_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi):
    (ε+|θ-Real.pi/2|)/4≤‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖ ∧
    ‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤2*(ε+|θ-Real.pi/2|) := by
  rw [gppw_imagDen]
  let z : ℂ := ((1-(1-ε)^2:ℝ):ℂ)-Complex.I*((2*(1-ε)*Real.cos θ:ℝ):ℂ)
  have hre : z.re=1-(1-ε)^2 := by simp only [z,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im]; ring
  have him : z.im=-(2*(1-ε)*Real.cos θ) := by simp only [z,Complex.sub_im,Complex.ofReal_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]; ring
  change _≤‖z‖ ∧ ‖z‖≤_
  have h1 := Complex.abs_re_le_norm z
  rw [hre,abs_of_nonneg (by nlinarith:0≤1-(1-ε)^2)] at h1
  have h2 := Complex.abs_im_le_norm z
  rw [him,abs_neg,abs_mul,abs_of_nonneg (by linarith:0≤2*(1-ε))] at h2
  have hcos:=gppw_abs_cos_bounds hθ
  constructor
  · have heD : ε≤‖z‖ := by nlinarith
    have ha : |Real.cos θ| ≤ 2*(1-ε)*|Real.cos θ| := by
      nlinarith [mul_nonneg (by linarith:0≤2*(1-ε)-1) (abs_nonneg (Real.cos θ))]
    have htD : |θ-Real.pi/2|/2≤‖z‖ := hcos.1.trans (ha.trans h2)
    linarith
  · unfold z
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith:0≤1-(1-ε)^2),abs_mul,abs_of_nonneg (by linarith:0≤2*(1-ε))]
    nlinarith [mul_le_mul_of_nonneg_left hcos.2 (by linarith:0≤2*(1-ε)),
      mul_nonneg he.le (abs_nonneg (θ-Real.pi/2))]

lemma gppw_imagNum_bounds {ε:ℝ} (he:0<ε) (he2:ε<1/2):
    1≤ ‖(1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3‖ ∧
    ‖(1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3‖ ≤ 2 := by
  have h : (1:ℂ)-(Complex.I*((1-ε:ℝ):ℂ))^2/3 = ((1+(1-ε)^2/3:ℝ):ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  constructor <;> nlinarith [sq_nonneg (1-ε)]

lemma gppw_imagResolvent_upper {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    ‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤8/(ε+|θ-Real.pi/2|) := by
  unfold gppwResolvent
  rw [norm_div]
  have hb:=gppw_imagDen_bounds he he2 hθ
  have hn:=gppw_imagNum_bounds he he2
  have hpos : 0<(ε+|θ-Real.pi/2|)/4 := by positivity
  calc
    _ ≤ 2/((ε+|θ-Real.pi/2|)/4) := (div_le_div_of_nonneg_right hn.2 (norm_nonneg _)).trans (div_le_div_of_nonneg_left (by norm_num) hpos hb.1)
    _ = _ := by field_simp <;> norm_num

lemma gppw_imagResolvent_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (Real.pi/2) (Real.pi/2+ε)) :
    1/(4*ε)≤‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖ := by
  have hθ' : θ∈Set.Icc 0 Real.pi := ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,Real.pi_gt_three]⟩
  have hb:=gppw_imagDen_bounds he he2 hθ'
  have hn:=gppw_imagNum_bounds he he2
  have hpos : 0<‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖ :=
    lt_of_lt_of_le (by positivity) hb.1
  have hD : ‖gppwDen (Complex.I*((1-ε:ℝ):ℂ)) θ‖≤4*ε := by
    have h:=hb.2
    rw [abs_of_nonneg (by linarith [hθ.1])] at h
    linarith [hθ.2]
  unfold gppwResolvent
  rw [norm_div]
  exact (div_le_div_of_nonneg_left (by norm_num) hpos hD).trans (div_le_div_of_nonneg_right hn.1 hpos.le)

lemma gppwWeight_center_lower {ε:ℝ} (he:0<ε) (he2:ε<1/2) {θ:ℝ}
    (hθ:θ∈Set.Icc (Real.pi/2) (Real.pi/2+ε)) : 1/16≤gppwWeight θ := by
  have hsin : Real.sin θ=Real.cos (θ-Real.pi/2) := by
    rw [Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  have hc:=Real.one_sub_sq_div_two_le_cos (x:=θ-Real.pi/2)
  have hsq : (θ-Real.pi/2)^2≤ε^2 := (sq_le_sq₀ (by linarith [hθ.1]) he.le).mpr (by linarith [hθ.2])
  have h : 1/2≤Real.sin θ := by rw [hsin]; nlinarith
  have hs : 1/4≤Real.sin θ^2 := by nlinarith [sq_nonneg (Real.sin θ-1/2)]
  unfold gppwWeight
  rw [le_div_iff₀ (gppwD_pos θ)]
  linarith [gppwD_le_four θ]

end
end R407
