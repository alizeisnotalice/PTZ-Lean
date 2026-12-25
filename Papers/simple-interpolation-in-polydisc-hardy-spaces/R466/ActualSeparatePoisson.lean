import R466.ActualSeparateMeasurability
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem separate_harmonic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (a:ℂ) (ha:‖a‖<1):SeparateDiskHarmonic (fun y:Fin n→ℂ=>f (Fin.cons a y)):=by
  intro z hz j
  have H:=hf (Fin.cons a z) (cons_mem_polydisc a ha z hz) j.succ
  simpa only [Fin.cons_update] using H

theorem separate_harmonic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    ContinuousOn (fun a:ℂ=>f (Fin.cons a x)) (ball 0 1) ∧
      DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).re) ∧
      DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).im):=by
  have H:=hf (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0
  have he:∀ a:ℂ,Function.update (Fin.cons (α:=fun _:Fin (n+1)=>ℂ) (0:ℂ) x) 0 a=
      Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x:=by
    intro a
    funext j
    cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero]
  simpa only [he] using H

theorem product_poisson_complex_integrable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (R:HardyRadius)
    (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    Integrable (fun ξ:Fin d→Torus1=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ))
      (torusMeasure d):=by
  let K:(Fin d→Torus1)→ℂ:=fun ξ=>∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ)
  have hK:Continuous K:=continuous_finset_prod _ (fun j _=>
    Complex.continuous_ofReal.comp ((poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j)))
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact hF.bdd_mul hK.aestronglyMeasurable ⟨C,fun x=>hC x trivial⟩

/-- Product Poisson formula with no joint-continuity premise. At radius R,
only genuine integrability of the complete product boundary is required.
Fubini supplies a.e. integrable slices for the induction. -/
theorem actual_separate_product_poisson {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (R:HardyRadius) (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    (∫ ξ:Fin d→Torus1,(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
    have hG:Integrable G (torusMeasure (n+1)):=product_poisson_complex_integrable f R hF w hw
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    unfold torusMeasure
    let e:=((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>Torus1) 0).symm)
    have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
    rw [←Hpres.integral_comp']
    have hFprod:Integrable (fun p:Torus1×(Fin n→Torus1)=>f (radialPoint R.val (Fin.cons p.1 p.2)))
        (volume.prod (torusMeasure n)):=by
      simpa only [Function.comp_apply,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,torusMeasure] using (Hpres.integrable_comp_emb e.measurableEmbedding).mpr hF
    have hGprod:Integrable (fun p:Torus1×(Fin n→Torus1)=>G (Fin.cons p.1 p.2))
        (volume.prod (torusMeasure n)):=by
      simpa only [Function.comp_apply,Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,torusMeasure] using (Hpres.integrable_comp_emb e.measurableEmbedding).mpr hG
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    change (∫ x:Torus1×(Fin n→Torus1),G (Fin.cons x.1 x.2) ∂volume.prod (torusMeasure n))=f w
    rw [integral_prod _ hGprod]
    have hEqual:∀ᵐ a:Torus1 ∂volume,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      (↑(poissonKernel R.val (w 0) a):ℂ)*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (Fin.tail w)):=by
      filter_upwards [hFprod.prod_right_ae] with a haF
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1];exact R.2.2
      have haF':Integrable (fun y:Fin n→Torus1=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y)))
          (torusMeasure n):=by
        convert haF using 1
        funext y
        congr 1
        funext j
        cases j using Fin.cases <;> rfl
      have H:=ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (separate_harmonic_slice_tail f hf _ ha)
        haF' (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,(↑(poissonKernel R.val (w 0) a):ℂ)*
          ((∏ j:Fin n,(↑(poissonKernel R.val (w j.succ) (y j)):ℂ))*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul];exact congrArg (fun t=>(↑(poissonKernel R.val (w 0) a):ℂ)*t) H
    rw [integral_congr_ae hEqual]
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have H:=separate_harmonic_slice_head f hf (Fin.tail w) htail
    have Hcont:ContinuousOn (fun a=>f (Fin.cons a (Fin.tail w))) (closedBall 0 R.val):=
      H.1.mono (closedBall_subset_ball R.2.2)
    have Hmean:=actual_poisson_complex_harmonic R.val R.2.1
      (fun a=>f (Fin.cons a (Fin.tail w))) Hcont
      (H.2.1.mono R.2.2.le) (H.2.2.mono R.2.2.le) (w 0) (hw 0)
    dsimp only at Hmean
    rw [Fin.cons_self_tail] at Hmean
    exact Hmean

theorem separate_harmonic_radial_integrable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞) (R:HardyRadius):
    Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d):=by
  have hs0:0<s:=by linarith
  have H:(eLpNorm (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d))^s≠∞:=by
    rw [←radial_norm_power_eq f s hs0 R]
    exact ne_top_of_le_ne_top hfinite (le_iSup
      (fun R:HardyRadius=>∫⁻ ξ,ENNReal.ofReal (‖f (radialPoint R.val ξ)‖^s) ∂torusMeasure d) R)
  have eNormFinite:eLpNorm (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d)≠∞:=by
    intro he
    rw [he,ENNReal.top_rpow_of_pos hs0] at H
    exact H rfl
  have hm:MemLp (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (ENNReal.ofReal s) (torusMeasure d):=
    ⟨(separate_harmonic_radial_measurable f hf R).aestronglyMeasurable,lt_top_iff_ne_top.mpr eNormFinite⟩
  exact hm.integrable (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hs.le)
end
end R466
