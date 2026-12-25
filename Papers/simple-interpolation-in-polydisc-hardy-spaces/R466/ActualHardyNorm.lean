import R466.ActualHardyObjects
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torusMeasure_probability (d:ℕ):IsProbabilityMeasure (torusMeasure d):=by
  refine ⟨?_⟩
  unfold torusMeasure
  rw [←Set.pi_univ,Measure.pi_pi]
  simp [AddCircle.measure_univ]

abbrev HardyRadius:={R:ℝ//0<R∧R<1}

def hardyENorm (d:ℕ) (p:ℝ) (f:(Fin d→ℂ)→ℂ):ℝ≥0∞:=
  ⨆ R:HardyRadius,eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)

theorem radial_eLpNorm_le {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ) (R:HardyRadius):
    eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)≤hardyENorm d p f:=
  le_iSup (fun R:HardyRadius=>eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)) R

theorem hardyENorm_zero (d:ℕ) (p:ℝ):hardyENorm d p 0=0:=by
  simp [hardyENorm]

theorem hardyENorm_add_le {d:ℕ} {p:ℝ} (hp:1≤p) (f g:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hg:PolydiscAnalytic g):
    hardyENorm d p (f+g)≤hardyENorm d p f+hardyENorm d p g:=by
  apply iSup_le
  intro R
  calc
    _≤eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d)+
        eLpNorm (fun ξ=>g (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d):=
      eLpNorm_add_le (radialFunction_continuous f hf _ R.2.1.le R.2.2).aestronglyMeasurable
        (radialFunction_continuous g hg _ R.2.1.le R.2.2).aestronglyMeasurable (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)
    _≤_:=add_le_add (radial_eLpNorm_le p f R) (radial_eLpNorm_le p g R)

theorem hardyENorm_neg {d:ℕ} (p:ℝ) (f:(Fin d→ℂ)→ℂ):hardyENorm d p (-f)=hardyENorm d p f:=by
  unfold hardyENorm
  congr 1
  funext R
  exact eLpNorm_neg (fun ξ=>f (radialPoint R.val ξ)) _ _

theorem cauchyKernel_norm_bound (R:ℝ) (hR:0<R) (w:ℂ) (t:ℝ) (ht:‖w‖≤t)
    (htR:t<R) (ξ:Torus1):
    ‖cauchyKernel R w ξ‖≤1/(1-t/R):=by
  have hden:1-t/R≤‖1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖:=by
    have H:=norm_le_insert' (1:ℂ) ((w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))
    rw [norm_one,norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at H
    have H':‖w‖/R≤t/R:=div_le_div_of_nonneg_right ht hR.le
    linarith
  have hpos:0<1-t/R:=sub_pos.mpr ((div_lt_one hR).mpr htR)
  rw [cauchyKernel,norm_inv]
  simpa [one_div] using (inv_le_inv₀ (lt_of_lt_of_le hpos hden) hpos).mpr hden

theorem product_cauchy_norm_bound {d:ℕ} (R:ℝ) (hR:0<R) (w:Fin d→ℂ) (t:ℝ) (ht:∀ j,‖w j‖≤t)
    (htR:t<R) (ξ:Fin d→Torus1):
    ‖∏ j,cauchyKernel R (w j) (ξ j)‖≤(1/(1-t/R))^d:=by
  rw [norm_prod]
  calc
    _≤∏ j:Fin d,(1/(1-t/R)):=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>cauchyKernel_norm_bound R hR _ t (ht j) htR _)
    _=_:=by simp

/-- Actual locally uniform trace evaluation bound from Cauchy and normalized Haar. -/
theorem hardy_eval_bound {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:HardyRadius) (w:Fin d→ℂ) (t:ℝ) (ht:∀ j,‖w j‖≤t) (htR:t<R.val):
    ENNReal.ofReal ‖f w‖≤ENNReal.ofReal ((1/(1-t/R.val))^d)*hardyENorm d p f:=by
  let K:ℝ:=(1/(1-t/R.val))^d
  have hK:0≤K:=pow_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ R.2.1).mpr (by simpa using htR.le)))) _
  let G:(Fin d→Torus1)→ℂ:=fun ξ=>(∏ j,cauchyKernel R.val (w j) (ξ j))*f (radialPoint R.val ξ)
  have hG:Continuous G:=cauchyProduct_integrand_continuous f hf _ R.2.1 R.2.2 w (fun j=>lt_of_le_of_lt (ht j) htR)
  have hGc:Integrable G (torusMeasure d):=by rw [←integrableOn_univ];exact hG.continuousOn.integrableOn_compact isCompact_univ
  have hfC:=radialFunction_continuous f hf R.val R.2.1.le R.2.2
  have hfI:Integrable (fun ξ=>f (radialPoint R.val ξ)) (torusMeasure d):=by
    rw [←integrableOn_univ];exact hfC.continuousOn.integrableOn_compact isCompact_univ
  have H:‖f w‖≤∫ ξ,‖G ξ‖ ∂torusMeasure d:=by
    rw [←actual_product_cauchy f hf R.val R.2.1 R.2.2 w (fun j=>lt_of_le_of_lt (ht j) htR)]
    exact norm_integral_le_integral_norm G
  calc
    _≤ENNReal.ofReal (∫ ξ,‖G ξ‖ ∂torusMeasure d):=ENNReal.ofReal_le_ofReal H
    _=∫⁻ ξ,ENNReal.ofReal ‖G ξ‖ ∂torusMeasure d:=
      ofReal_integral_eq_lintegral_ofReal hGc.norm (ae_of_all _ (fun x=>norm_nonneg _))
    _≤∫⁻ ξ,ENNReal.ofReal K*ENNReal.ofReal ‖f (radialPoint R.val ξ)‖ ∂torusMeasure d:=by
      apply lintegral_mono
      intro ξ
      change ENNReal.ofReal ‖G ξ‖≤ENNReal.ofReal K*ENNReal.ofReal ‖f (radialPoint R.val ξ)‖
      rw [←ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (product_cauchy_norm_bound R.val R.2.1 w t ht htR ξ) (norm_nonneg _)
    _=ENNReal.ofReal K*eLpNorm (fun ξ=>f (radialPoint R.val ξ)) 1 (torusMeasure d):=by
      rw [lintegral_const_mul _ hfC.measurable.norm.ennreal_ofReal,eLpNorm_one_eq_lintegral_enorm]
      congr 1
      apply lintegral_congr
      intro ξ
      rw [ofReal_norm_eq_enorm]
    _≤ENNReal.ofReal K*eLpNorm (fun ξ=>f (radialPoint R.val ξ)) (ENNReal.ofReal p) (torusMeasure d):=
      mul_le_mul_left' (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast ENNReal.ofReal_le_ofReal hp) hfC.aestronglyMeasurable) _
    _≤_:=mul_le_mul_left' (radial_eLpNorm_le p f R) _

theorem polydisc_member_uniform_radius {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    ∃ t:ℝ,0≤t∧t<1∧∀ j,‖z j‖≤t:=by
  classical
  -- finite maximum, including 0 to handle d=0
  let s:Finset ℝ:=insert 0 (Finset.univ.image (fun j:Fin d=>‖z j‖))
  have hs:s.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  let t':ℝ:=s.max' hs
  refine ⟨t',Finset.le_max' _ _ (Finset.mem_insert_self _ _),?_,?_⟩
  · unfold t'
    have H:=Finset.max'_mem s hs
    rw [Finset.mem_insert,Finset.mem_image] at H
    rcases H with H|⟨j,_,H⟩
    · rw [H];norm_num
    · rw [←H];exact hz j
  · intro j
    exact Finset.le_max' s _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

theorem hardyENorm_zero_eval {d:ℕ} {p:ℝ} (hp:1≤p) (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hzero:hardyENorm d p f=0):
    ∀ z∈polydisc d 1,f z=0:=by
  intro z hz
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius z hz
  let R:HardyRadius:=⟨(1+t)/2,by constructor<;>linarith⟩
  have H:=hardy_eval_bound hp f hf R z t ht (by change t<(1+t)/2;linarith)
  rw [hzero,mul_zero] at H
  have he:ENNReal.ofReal ‖f z‖=0:=le_antisymm H (zero_le _)
  exact norm_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp he).antisymm (norm_nonneg _))
end
end R466
