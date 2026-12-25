import R466.ActualBergmanProductRepro
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

def bergmanDiskMeasure (d:ℕ):Measure (Fin d→ℂ):=(bergmanMeasure d).restrict (polydisc d 1)

theorem area_unit_ball : areaMeasure (ball (0:ℂ) 1)=1:=by
  rw [areaMeasure,Measure.smul_apply,Complex.volume_ball,smul_eq_mul]
  simp only [ENNReal.ofReal_one,one_pow,one_mul]
  rw [show (↑NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi by rw [ENNReal.coe_nnreal_eq];rfl,←ENNReal.ofReal_mul (by positivity)]
  rw [one_div_mul_cancel Real.pi_ne_zero,ENNReal.ofReal_one]

instance bergmanDiskMeasure_probability (d:ℕ):IsProbabilityMeasure (bergmanDiskMeasure d):=by
  constructor
  unfold bergmanDiskMeasure bergmanMeasure
  rw [Measure.restrict_apply_univ,polydisc_eq_pi,Measure.pi_pi]
  simp [area_unit_ball]

def bergmanENorm (d:ℕ) (p:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  eLpNorm f (ENNReal.ofReal p) (bergmanDiskMeasure d)

theorem bergmanENorm_zero (d:ℕ) (p:ℝ):bergmanENorm d p 0=0:=by simp [bergmanENorm]

theorem bergmanENorm_add_le {d:ℕ} {p:ℝ} (hp:1≤p) (f g:(Fin d→ℂ)→ℂ)
    (hf:Measurable f) (hg:Measurable g):
    bergmanENorm d p (f+g)≤bergmanENorm d p f+bergmanENorm d p g:=
  eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)

theorem bergmanENorm_neg {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):bergmanENorm d p (-f)=bergmanENorm d p f:=
  eLpNorm_neg f _ _

theorem bergmanENorm_smul {d:ℕ} (p:ℝ) (a:ℂ) (f:(Fin d→ℂ)→ℂ):
    bergmanENorm d p (a•f)=ENNReal.ofReal ‖a‖*bergmanENorm d p f:=by
  unfold bergmanENorm
  rw [ofReal_norm_eq_enorm]
  exact eLpNorm_const_smul a f _ _

theorem disk_local_eval_bound {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hm:Measurable f) (z:Fin d→ℂ)
    (t:ℝ) (ht0:0≤t) (ht1:t<1) (ht:∀ j,‖z j‖≤t):
    ENNReal.ofReal ‖f z‖≤ENNReal.ofReal (((((1-t)/2)^2)^d)⁻¹)*bergmanENorm d p f :=by
  let r:ℝ:=(1-t)/2
  have hr:0<r:=by dsimp [r];linarith
  let Q:=univ.pi (fun j:Fin d=>closedBall (z j) r)
  have hQ:Q⊆polydisc d 1:=by
    intro w hw j
    have H:‖w j-z j‖≤r:=by simpa [dist_eq_norm] using (Set.mem_pi.mp hw j (mem_univ j))
    have H':‖w j‖≤‖z j‖+‖w j-z j‖:=norm_le_norm_add_norm_sub' _ _
    linarith [ht j,hr,show t+r<1 by dsimp [r];linarith]
  have hsub:=product_disk_submean f hf hm z (fun _=>r) (fun _=>hr)
    (fun j=>lt_of_le_of_lt (add_le_add_right (ht j) _) (by dsimp [r];linarith)) 1 (by norm_num)
  simp only [Real.rpow_one,area_volume _ _ hr.le,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hsub
  rw [←ENNReal.ofReal_pow (sq_nonneg _)] at hsub
  change ENNReal.ofReal ((r^2)^d)*ENNReal.ofReal ‖f z‖≤
    ∫⁻ w in Q,ENNReal.ofReal ‖f w‖ ∂bergmanMeasure d at hsub
  have hVol:ENNReal.ofReal ((r^2)^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have H:ENNReal.ofReal ((r^2)^d)*ENNReal.ofReal ‖f z‖≤bergmanENorm d p f:=by
    calc
      _≤∫⁻ w in Q,ENNReal.ofReal ‖f w‖ ∂bergmanMeasure d:=hsub
      _≤∫⁻ w,ENNReal.ofReal ‖f w‖ ∂bergmanDiskMeasure d:=lintegral_mono' (Measure.restrict_mono hQ le_rfl) le_rfl
      _=eLpNorm f 1 (bergmanDiskMeasure d):=by simp_rw [ofReal_norm_eq_enorm,eLpNorm_one_eq_lintegral_enorm]
      _≤_:=eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast ENNReal.ofReal_le_ofReal hp) hm.aestronglyMeasurable
  have hh:= (ENNReal.le_div_iff_mul_le (Or.inl hVol) (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using H)
  rw [div_eq_mul_inv,←ENNReal.ofReal_inv_of_pos (by positivity : 0<(r^2)^d),mul_comm] at hh
  simpa only [ofReal_norm_eq_enorm,r] using hh

theorem bergmanENorm_zero_eval {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hm:Measurable f) (hzero:bergmanENorm d p f=0):
    ∀ z∈polydisc d 1,f z=0:=by
  intro z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  have H:=disk_local_eval_bound hp f hf hm z t ht0 ht1 ht
  rw [hzero,mul_zero] at H
  have he:ENNReal.ofReal ‖f z‖=0:=le_antisymm H (zero_le _)
  exact norm_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp he).antisymm (norm_nonneg _))
end
end R466
