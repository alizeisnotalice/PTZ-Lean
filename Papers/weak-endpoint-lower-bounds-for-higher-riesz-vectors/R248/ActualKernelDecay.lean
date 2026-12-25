import R248.ActualExteriorKernel
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine kernel difference decay at infinity, and integrable radial
majorant with the exact dimension exponent. The constants here are only
used for the definition of L∞→BMO modulo constants, not the sharp bound. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def kernelDecayConstant (d:ℕ):ℝ:=rieszConstant d*(2:ℝ)^(d+1)*(1+(d+1:ℝ)*(2:ℝ)^d)

theorem classicalKernel_difference_decay {d:ℕ} (j:Fin d) (x y:Space d)
    (hy:y≠0) (hfar:2*‖x‖≤‖y‖):
    ‖classicalKernel j (x-y)-classicalKernel j (-y)‖≤
      kernelDecayConstant d*‖x‖/‖y‖^(d+1):=by
  let R:=‖y‖
  let r:=‖x-y‖
  let n:=d+1
  have hR:0<R:=norm_pos_iff.mpr hy
  have hlow:R/2≤r:=by dsimp [R,r];have H:=norm_sub_norm_le y x;rw [norm_sub_rev] at H;linarith
  have hr:0<r:=lt_of_lt_of_le (by positivity) hlow
  have hu:r≤2*R:=by dsimp [R,r];have H:=norm_sub_le x y;linarith
  have hdiff:|R-r|≤‖x‖:=by
    apply abs_le.mpr
    constructor
    · dsimp [R,r];linarith [norm_sub_le x y]
    · dsimp [R,r];have h:=norm_sub_norm_le y x;rw [norm_sub_rev] at h;linarith
  have hj:|x j|≤‖x‖:=by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hjy:|y j|≤R:=by simpa [R,Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have hpow:|R^n-r^n|≤‖x‖*(n:ℝ)*(2*R)^d:=by
    have H:=abs_pow_sub_pow_le (a:=R) (b:=r) (n:=n)
    rw [abs_of_pos hR,abs_of_pos hr] at H
    apply H.trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg _)
    · rw [show n-1=d by simp [n]]
      exact pow_le_pow_left₀ (le_trans hR.le (le_max_left R r)) (max_le (by linarith) hu) _
    · positivity
    · positivity
  have hden:(R/2)^n≤r^n:=pow_le_pow_left₀ (by positivity) hlow _
  have hdenpos:0<(R/2)^n:=by positivity
  have hn:0<R^n:=by positivity
  have hrn:0<r^n:=by positivity
  have hdiffEq:classicalKernel j (x-y)-classicalKernel j (-y)=
      ((rieszConstant d*(x j/r^n - y j*(R^n-r^n)/(r^n*R^n)):ℝ):ℂ):=by
    simp only [classicalKernel,PiLp.sub_apply,PiLp.neg_apply,norm_neg]
    change ((rieszConstant d*(x j-y j)/r^n:ℝ):ℂ)-((rieszConstant d*(-y j)/R^n:ℝ):ℂ)=_
    rw [←Complex.ofReal_sub,Complex.ofReal_inj]
    field_simp [hrn.ne',hn.ne']
    ring
  rw [hdiffEq,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (rieszConstant_pos d)]
  calc
    _≤rieszConstant d*(|x j/r^n|+|y j*(R^n-r^n)/(r^n*R^n)|):=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (rieszConstant_pos d).le
    _≤rieszConstant d*(‖x‖/(R/2)^n + R*(‖x‖*(n:ℝ)*(2*R)^d)/((R/2)^n*R^n)):=by
      apply mul_le_mul_of_nonneg_left _ (rieszConstant_pos d).le
      rw [abs_div,abs_div,abs_mul,abs_of_pos hrn,abs_of_pos (mul_pos hrn hn)]
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hj hrn.le).trans
          (div_le_div_of_nonneg_left (norm_nonneg _) hdenpos hden)
      · apply (div_le_div_of_nonneg_right (mul_le_mul hjy hpow (abs_nonneg _) hR.le) (mul_nonneg hrn.le hn.le)).trans
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hdenpos hn) (mul_le_mul_of_nonneg_right hden hn.le)
    _=_:=by
      unfold kernelDecayConstant
      rw [←Nat.cast_succ]
      change _=rieszConstant d*2^n*(1+(n:ℝ)*2^d)*‖x‖/R^n
      rw [div_pow,mul_pow,show R^n=R^d*R by simp [n,pow_succ]]
      field_simp [hR.ne']
      ring

def radialTail (d:ℕ) (r:ℝ):ℝ:=(Ioi (1:ℝ)).indicator (fun r=>r^(-(d:ℝ)-1)) r

theorem radialTail_measurable (d:ℕ):Measurable (radialTail d):=by
  unfold radialTail
  exact (measurable_id.pow_const _).indicator measurableSet_Ioi

theorem radialTail_integrable {d:ℕ} (hd:0<d):
    Integrable (fun y:Space d=>radialTail d ‖y‖):=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ:Measure (Space d):=volume
  let ν:=Measure.volumeIoiPow (d-1)
  let g:Ioi (0:ℝ)→ℝ:=fun r=>radialTail d r.1
  have hg:Integrable g ν:=by
    unfold ν Measure.volumeIoiPow
    apply (integrable_withDensity_iff_integrable_smul' (E:=ℝ)
      (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1)))
      (by fun_prop) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mpr
    have HI:IntegrableOn (fun t:ℝ=>t^(-2:ℝ)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    have HI':IntegrableOn ((Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ))) (Ioi 0):=by
      rw [←integrable_indicator_iff measurableSet_Ioi,Set.indicator_indicator]
      have he:Ioi (0:ℝ)∩Ioi 1=Ioi 1:=inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
      rw [he,integrable_indicator_iff measurableSet_Ioi]
      exact HI
    have Hcomp:Integrable (fun r:Ioi (0:ℝ)=>(Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ)) r.1) (μ:=volume.comap Subtype.val):=
      (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp HI'
    apply Hcomp.congr
    filter_upwards with r
    have hp:0<r.1:=r.property
    change (Ioi (1:ℝ)).indicator (fun t=>t^(-2:ℝ)) r.1=
      (ENNReal.ofReal (r.1^(d-1))).toReal • g r
    rw [ENNReal.toReal_ofReal (pow_nonneg hp.le _),smul_eq_mul]
    by_cases hr:r.1∈Ioi (1:ℝ)
    · simp only [Set.indicator_of_mem hr,g,radialTail]
      rw [←Real.rpow_natCast,←Real.rpow_add hp]
      congr 1
      rw [Nat.cast_sub (by omega : 1≤d)]
      ring
    · simp [g,radialTail,Set.indicator_of_notMem hr]
  have Hprod:Integrable (fun z:sphere (0:Space d) 1 × Ioi (0:ℝ)=>g z.2)
      (μ.toSphere.prod ν):=by
    apply (integrable_prod_iff' ((radialTail_measurable d).comp (measurable_subtype_coe.comp measurable_snd)).aestronglyMeasurable).mpr
    constructor
    · filter_upwards with r
      change Integrable (fun _ : sphere (0:Space d) 1=>g r) μ.toSphere
      exact integrable_const _
    · change Integrable (fun r=>∫ _ : sphere (0:Space d) 1, ‖g r‖ ∂μ.toSphere) ν
      simp_rw [integral_const,smul_eq_mul]
      exact hg.norm.const_mul _
  have Hpres:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at Hpres
  have H:= (Hpres.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mpr Hprod
  have Hsub:Integrable (fun y:({(0:Space d)}ᶜ:Set (Space d))=>radialTail d ‖y.1‖)
      (μ.comap Subtype.val):=H
  have Hrest:IntegrableOn (fun y:Space d=>radialTail d ‖y‖) ({0}ᶜ:Set (Space d)) μ:=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mpr Hsub
  simpa [IntegrableOn,μ,restrict_compl_singleton] using Hrest

end
end R248.Actual
