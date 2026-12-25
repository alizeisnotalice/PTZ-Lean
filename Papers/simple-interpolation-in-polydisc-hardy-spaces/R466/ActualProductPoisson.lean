import R466.ActualSubmean
namespace R466
open MeasureTheory Set Metric Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem continuous_torusProduct_integrable {d:ℕ} {E:Type*} [NormedAddCommGroup E]
    (f:(Fin d→Torus1)→E) (hf:Continuous f):Integrable f (torusMeasure d):=by
  rw [←integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

theorem continuous_torusProduct_memLp {d:ℕ} {E:Type*} [NormedAddCommGroup E]
    (f:(Fin d→Torus1)→E) (hf:Continuous f) (p:ℝ≥0∞):MemLp f p (torusMeasure d):=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_torusProduct_split {n:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f:(Fin (n+1)→Torus1)→E) (hf:Continuous f):
    (∫ x,f x ∂torusMeasure (n+1))=∫ a:Torus1,(∫ y:Fin n→Torus1,f (Fin.cons a y) ∂torusMeasure n):=by
  unfold torusMeasure
  have Hpres:=((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>(volume:Measure Torus1)) 0).symm)
  rw [←Hpres.integral_comp']
  have hi:Integrable (fun p:Torus1×(Fin n→Torus1)=>f (Fin.cons p.1 p.2)) (volume.prod (torusMeasure n)):=by
    rw [←integrableOn_univ]
    apply ContinuousOn.integrableOn_compact isCompact_univ
    apply Continuous.continuousOn
    exact hf.comp (continuous_pi (fun j=>by cases j using Fin.cases with
      | zero=>exact continuous_fst
      | succ j=>exact (continuous_apply j).comp continuous_snd))
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
  exact integral_prod _ hi

theorem actual_product_poisson_power {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val) (s:ℝ) (hs:0<s):
    ‖f w‖^s≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^s ∂torusMeasure d:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℝ:=fun ξ=>(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖^s
    have hG:Continuous G:=(continuous_finset_prod _ (fun j _=>(poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j))).mul
      ((radialFunction_continuous f hf _ R.2.1.le R.2.2).norm.rpow_const (fun _=>Or.inr hs.le))
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have hHead:DifferentiableOn ℂ (fun a=>f (Fin.cons a (Fin.tail w))) (closedBall 0 R.val):=
      (analytic_slice_head f hf (Fin.tail w) htail).mono (fun a ha=>by
        change dist a 0<1
        exact lt_of_le_of_lt ha R.2.2)
    have Hhead:=actual_analytic_poisson_power (fun a=>f (Fin.cons a (Fin.tail w))) R.val R.2.1 (w 0) (hw 0) hHead s hs
    dsimp only at Hhead
    rw [Fin.cons_self_tail] at Hhead
    apply Hhead.trans
    change _≤∫ ξ,G ξ ∂torusMeasure (n+1)
    rw [integral_torusProduct_split G hG]
    have hEqual:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      poissonKernel R.val (w 0) a*
      (∫ y:Fin n→Torus1,(∏ j,poissonKernel R.val (w j.succ) (y j))*
        ‖f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))‖^s ∂torusMeasure n) :=by
      intro a
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold G
      rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
      simp only [Fin.cons_succ]
      congr 2
      apply congrArg (fun a=>‖f a‖^s)
      funext j
      cases j using Fin.cases <;> rfl
    simp only [hEqual]
    have hIntegrableRight:Integrable
        (fun a:Torus1=>∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n) volume:=by
      have H:Continuous (fun z:Torus1×(Fin n→Torus1)=>G (Fin.cons z.1 z.2)):=
        hG.comp (continuous_pi (fun j=>by cases j using Fin.cases with
          | zero=>exact continuous_fst
          | succ j=>exact (continuous_apply j).comp continuous_snd))
      have hi:Integrable (fun z:Torus1×(Fin n→Torus1)=>G (Fin.cons z.1 z.2)) (volume.prod (torusMeasure n)):=by
        rw [←integrableOn_univ]
        exact H.continuousOn.integrableOn_compact isCompact_univ
      exact hi.integral_prod_left
    apply integral_mono
    · exact continuous_torus_integrable _ ((poissonKernel_continuous _ R.2.1 _ (hw 0)).mul
        (((hf.1.comp_continuous (continuous_pi (fun j=>by cases j using Fin.cases with
          | zero=>exact continuous_const.mul circlePoint_continuous
          | succ j=>exact continuous_const))
          (fun ξ=>cons_mem_polydisc _ (by
            rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
            exact R.2.2) _ htail)).norm).rpow_const (fun _=>Or.inr hs.le)))
    · simpa only [hEqual] using hIntegrableRight
    · intro a
      apply mul_le_mul_of_nonneg_left _ (poissonKernel_nonneg _ R.2.1 _ (hw 0) a)
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
        exact R.2.2
      exact ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (analytic_slice_tail f hf _ ha)
        (Fin.tail w) (fun j=>hw j.succ)
end
end R466
