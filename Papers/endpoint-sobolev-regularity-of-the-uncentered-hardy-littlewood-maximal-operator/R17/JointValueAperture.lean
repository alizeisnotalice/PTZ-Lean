import R17.GeneralSourceDensity
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Enlarge radius at a fixed center to compare positive apertures.
Unlike a pointwise compactness argument this comparison is uniform in
all radii, all inputs, and all locations. -/
lemma posMax_aperture_ratio {a b:ℝ} (ha:0<a) (hab:a≤b)
    (f:X d→ℝ≥0∞)(x:X d):
    R136.posMax b f x≤ENNReal.ofReal ((b/a)^d)*R136.posMax a f x:=by
  have hb:=ha.trans_le hab
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with h
  · let R:=b/a*r
    have hR:0<R:=mul_pos (div_pos hb ha) h.1
    have hrR:r≤R:=by
      exact (le_mul_iff_one_le_left h.1).mpr ((one_le_div ha).mpr hab)
    have hxy:dist y x≤a*R:=by
      have he:a*R=b*r:=by unfold R;field_simp [ha.ne']
      rw [he];exact h.2
    have H:=R136.posAvg_le_max hR hxy (g:=f)
    have hV:=R136.volume_ball_scale y h.1
    have hVR:=R136.volume_ball_scale y hR
    have hM:(∫⁻ z in ball y r,f z ∂volume)≤∫⁻ z in ball y R,f z ∂volume:=lintegral_mono' (Measure.restrict_mono (ball_subset_ball hrR) le_rfl) le_rfl
    have hEq:volume (ball y R)=ENNReal.ofReal ((b/a)^d)*volume (ball y r):=by
      rw [hVR,hV]
      unfold R
      rw [mul_pow,ENNReal.ofReal_mul (pow_nonneg (div_nonneg hb.le ha.le) _),mul_assoc]
    have hVpos:volume (ball y r)≠0:=(measure_ball_pos volume y h.1).ne'
    have hVfin:volume (ball y r)≠⊤:=measure_ball_lt_top.ne
    have hCpos:ENNReal.ofReal ((b/a)^d)≠0:=(ENNReal.ofReal_pos.mpr (pow_pos (div_pos hb ha) _)).ne'
    have hCfin:ENNReal.ofReal ((b/a)^d)≠⊤:=ENNReal.ofReal_ne_top
    calc
      R136.posBallAvg f y r≤(∫⁻z in ball y R,f z ∂volume)/volume (ball y r):=ENNReal.div_le_div_right hM _
      _=ENNReal.ofReal ((b/a)^d)*R136.posBallAvg f y R:=by
        unfold R136.posBallAvg
        rw [hEq]
        let C:=ENNReal.ofReal ((b/a)^d)
        let V:=volume (ball y r)
        let Z:=∫⁻z in ball y R,f z ∂volume
        change Z/V=C*(Z/(C*V))
        have hC0:C≠0:=hCpos
        have hCT:C≠⊤:=hCfin
        rw [div_eq_mul_inv Z V,div_eq_mul_inv Z (C*V),ENNReal.mul_inv (Or.inl hC0) (Or.inl hCT)]
        calc
          _=(C*C⁻¹)*(Z*V⁻¹):=by rw [ENNReal.mul_inv_cancel hC0 hCT,one_mul]
          _=_:=by ac_rfl
      _≤_:=mul_le_mul_left' H _
  · exact bot_le

/-- Real representative comparison on the common finite domain. -/
lemma maxReal_aperture_ratio {a b:ℝ} (ha:0<a) (hab:a≤b)
    (f:X d→ℝ)(x:X d)
    (hF:R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤):
    maxReal b f x≤((b/a)^d)*maxReal a f x:=by
  have H:=posMax_aperture_ratio ha hab (fun y=>ENNReal.ofReal (f y)) x
  have hK:ENNReal.ofReal ((b/a)^d)*R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  have HH:=ENNReal.toReal_mono hK H
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (ha.le.trans hab) ha.le) _)] at HH

lemma maxReal_aperture_difference {a b A:ℝ} (ha:0<a)(hb:0<b)(haA:a≤A)(hbA:b≤A)
    (f:X d→ℝ)(x:X d)
    (hF:R136.posMax A (fun y=>ENNReal.ofReal (f y)) x≠⊤):
    |maxReal b f x-maxReal a f x|≤
      ((max (b/a) (a/b))^d-1)*maxReal A f x:=by
  have hFa:R136.posMax a (fun y=>ENNReal.ofReal (f y)) x≠⊤:=ne_top_of_le_ne_top hF (R136.posMax_mono_alpha haA _ x)
  have hFb:R136.posMax b (fun y=>ENNReal.ofReal (f y)) x≠⊤:=ne_top_of_le_ne_top hF (R136.posMax_mono_alpha hbA _ x)
  have hMa:maxReal a f x ≤ maxReal A f x:=ENNReal.toReal_mono hF (R136.posMax_mono_alpha haA _ x)
  have hMb:maxReal b f x ≤ maxReal A f x:=ENNReal.toReal_mono hF (R136.posMax_mono_alpha hbA _ x)
  by_cases h:a≤b
  · have hmono:maxReal a f x ≤ maxReal b f x:=ENNReal.toReal_mono hFb (R136.posMax_mono_alpha h _ x)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have H:=maxReal_aperture_ratio ha h f x hFa
    have h1:1≤b/a:=(one_le_div ha).mpr h
    have hC:0≤(b/a)^d-1:=sub_nonneg.mpr (one_le_pow₀ h1)
    have hP: (b/a)^d≤(max (b/a) (a/b))^d:=pow_le_pow_left₀ (div_nonneg hb.le ha.le) (le_max_left _ _) _
    calc
      _≤((b/a)^d-1)*maxReal a f x:=by linarith
      _≤((b/a)^d-1)*maxReal A f x:=mul_le_mul_of_nonneg_left hMa hC
      _≤_:=mul_le_mul_of_nonneg_right (sub_le_sub_right hP _) ENNReal.toReal_nonneg
  · have h':b≤a:=le_of_not_ge h
    have hmono:maxReal b f x ≤ maxReal a f x:=ENNReal.toReal_mono hFa (R136.posMax_mono_alpha h' _ x)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono),neg_sub]
    have H:=maxReal_aperture_ratio hb h' f x hFb
    have h1:1≤a/b:=(one_le_div hb).mpr h'
    have hC:0≤(a/b)^d-1:=sub_nonneg.mpr (one_le_pow₀ h1)
    have hP:(a/b)^d≤(max (b/a) (a/b))^d:=pow_le_pow_left₀ (div_nonneg ha.le hb.le) (le_max_right _ _) _
    calc
      _≤((a/b)^d-1)*maxReal b f x:=by linarith
      _≤((a/b)^d-1)*maxReal A f x:=mul_le_mul_of_nonneg_left hMb hC
      _≤_:=mul_le_mul_of_nonneg_right (sub_le_sub_right hP _) ENNReal.toReal_nonneg

end
end R17
