import R466.ActualCauchy
namespace R466
open MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torusMeasure_isFinite (d:ℕ):IsFiniteMeasure (torusMeasure d):=by unfold torusMeasure;infer_instance

def polydisc (d:ℕ) (R:ℝ):Set (Fin d→ℂ):={z|∀ j,‖z j‖<R}
def closedPolydisc (d:ℕ) (R:ℝ):Set (Fin d→ℂ):={z|∀ j,‖z j‖≤R}

/-- Actual continuous separately holomorphic functions on the open polydisc.
The argument applies in this class and hence to every jointly holomorphic function. -/
def PolydiscAnalytic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop :=
  ContinuousOn f (polydisc d 1) ∧
    ∀ z∈polydisc d 1, ∀ j, DifferentiableOn ℂ (fun w=>f (Function.update z j w)) (ball 0 1)

def radialPoint {d:ℕ} (R:ℝ) (ξ:Fin d→Torus1):Fin d→ℂ:=fun j=>(↑R:ℂ)*circlePoint (ξ j)
theorem radialPoint_continuous {d:ℕ} (R:ℝ):Continuous (radialPoint (d:=d) R):=
  continuous_pi (fun j=>continuous_const.mul (circlePoint_continuous.comp (continuous_apply j)))
theorem radialPoint_norm {d:ℕ} (R:ℝ) (hR:0≤R) (ξ:Fin d→Torus1) (j:Fin d):‖radialPoint R ξ j‖=R:=by
  rw [radialPoint,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR]

theorem radialPoint_mem {d:ℕ} (R:ℝ) (hR:0≤R) (hR1:R<1) (ξ:Fin d→Torus1):
    radialPoint R ξ∈polydisc d 1:=fun j=>by rw [radialPoint_norm R hR ξ j];exact hR1

theorem radialFunction_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0≤R) (hR1:R<1):Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R ξ)):=
  hf.1.comp_continuous (radialPoint_continuous R) (radialPoint_mem R hR hR1)

def cauchyKernel (R:ℝ) (w:ℂ) (ξ:Torus1):ℂ:=
  (1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹

theorem cauchyKernel_den_ne_zero (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)≠0:=by
  have H:‖(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖<1:=by
    rw [norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_lt_one hR).mpr hw
  intro he
  have h:=congrArg norm (sub_eq_zero.mp he)
  rw [norm_one] at h
  linarith

theorem cauchyKernel_continuous (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    Continuous (cauchyKernel R w):=by
  apply Continuous.inv₀
  · exact continuous_const.sub (continuous_const.mul (Complex.continuous_conj.comp circlePoint_continuous))
  · exact cauchyKernel_den_ne_zero R hR w hw

theorem cons_mem_polydisc {n:ℕ} (a:ℂ) (ha:‖a‖<1) (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    Fin.cons a x∈polydisc (n+1) 1:=by
  intro j
  cases j using Fin.cases with
  | zero => exact ha
  | succ j=>exact hx j

theorem continuous_cons_const {n:ℕ} (a:ℂ):Continuous (fun x:Fin n→ℂ=>Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x):=by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_const
  | succ j=>exact continuous_apply j

theorem analytic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (a:ℂ) (ha:‖a‖<1):PolydiscAnalytic (fun x:Fin n→ℂ=>f (Fin.cons a x)):=by
  refine ⟨hf.1.comp (continuous_cons_const a).continuousOn (fun x hx=>cons_mem_polydisc a ha x hx),?_⟩
  intro x hx j
  refine (hf.2 (Fin.cons a x) (cons_mem_polydisc a ha x hx) j.succ).congr ?_
  intro w hw
  change f (Fin.cons a (Function.update x j w))=_
  rw [Fin.cons_update]

theorem analytic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    DifferentiableOn ℂ (fun a:ℂ=>f (Fin.cons a x)) (ball 0 1):=by
  refine (hf.2 (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0).congr ?_
  intro w hw
  congr 1
  funext j
  cases j using Fin.cases with
  | zero=>simp
  | succ j=>simp [Function.update_noteq (Fin.succ_ne_zero j)]

theorem cauchyProduct_integrand_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R):
    Continuous (fun ξ:Fin d→Torus1=>(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ)):=
  (continuous_finset_prod _ (fun j _=>(cauchyKernel_continuous R hR _ (hw j)).comp (continuous_apply j))).mul
    (radialFunction_continuous f hf R hR.le hR1)

/-- True product Cauchy formula on the normalized torus. -/
theorem actual_product_cauchy {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:ℝ) (hR:0<R) (hR1:R<1) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R):
    (∫ ξ:Fin d→Torus1,(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,cauchyKernel R (w j) (ξ j))*f (radialPoint R ξ)
    have hG:Continuous G:=cauchyProduct_integrand_continuous f hf R hR hR1 w hw
    have hGc:Integrable G (torusMeasure (n+1)):=by
      rw [←integrableOn_univ]
      exact hG.continuousOn.integrableOn_compact isCompact_univ
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    unfold torusMeasure
    have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
    rw [← Hpres.integral_comp']
    have hi:Integrable (fun p:Torus1×(Fin n→Torus1)=>G (Fin.cons p.1 p.2)) (volume.prod (torusMeasure n)):=by
      rw [←integrableOn_univ]
      apply ContinuousOn.integrableOn_compact isCompact_univ
      apply Continuous.continuousOn
      exact hG.comp (continuous_pi (fun j=>by cases j using Fin.cases with
        | zero=>exact continuous_fst
        | succ j=>exact (continuous_apply j).comp continuous_snd))
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    change (∫ x:Torus1×(Fin n→Torus1),G (Fin.cons x.1 x.2) ∂volume.prod (torusMeasure n))=f w
    rw [integral_prod _ hi]
    have He:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
        cauchyKernel R (w 0) a*f (Fin.cons ((↑R:ℂ)*circlePoint a) (Fin.tail w)):=by
      intro a
      have hA:‖(↑R:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR];exact hR1
      have hs:=ih (fun x=>f (Fin.cons ((↑R:ℂ)*circlePoint a) x)) (analytic_slice_tail f hf _ hA)
        (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,cauchyKernel R (w 0) a*((∏ j:Fin n,cauchyKernel R (w j.succ) (y j))*f (Fin.cons ((↑R:ℂ)*circlePoint a) (radialPoint R y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul]
                exact congrArg (fun t=>cauchyKernel R (w 0) a*t) hs
    change (∫ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n))=f w
    simp only [He]
    unfold cauchyKernel
    rw [actual_cauchy_szego (fun a=>f (Fin.cons a (Fin.tail w))) R hR (w 0) (hw 0)
      ((analytic_slice_head f hf (Fin.tail w) (fun j=>lt_trans (hw j.succ) hR1)).mono
        (fun a ha=>by change dist a 0<1;rw [dist_zero_right];exact lt_of_le_of_lt (by simpa [dist_zero_right] using ha) hR1))]
    rw [Fin.cons_self_tail]
end
end R466
