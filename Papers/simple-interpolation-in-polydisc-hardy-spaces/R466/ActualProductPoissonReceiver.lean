import R466.ActualProductPoisson
import R466.ActualPoissonReceiver
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000

/-- Actual product Poisson weighted integral controlled by iterated strong
maximal at every simultaneous nearby receiver. -/
theorem product_poisson_receiver (d:ℕ) (f:(Fin d→Torus1)→ℝ≥0∞) (hf:Measurable f)
    (R:ℝ) (hR:0<R) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R)
    (θ y:Fin d→Torus1) (hθ:∀ j,w j=(↑‖w j‖:ℂ)*circlePoint (θ j))
    (M:ℝ) (hM:1≤M) (hy:∀ j,dist (y j) (θ j)≤M*(1-‖w j‖/R)):
    (∫⁻ ξ:Fin d→Torus1,(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*f ξ ∂torusMeasure d)≤
      (ENNReal.ofReal (2048*M))^d*circleStrongMax f y:=by
  let A:=ENNReal.ofReal (2048*M)
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f ξ=f y:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.pi_empty_univ,circleStrongMax,productBallMax]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℝ≥0∞:=fun ξ=>(∏ j,ENNReal.ofReal (poissonKernel R (w j) (ξ j)))*f ξ
    have hG:Measurable G:=(measurable_pi_prod
      (fun j ξ=>ENNReal.ofReal (poissonKernel R (w j) ξ))
      (fun j=>(poissonKernel_continuous _ hR _ (hw j)).measurable.ennreal_ofReal)).mul hf
    let g:Torus1→ℝ≥0∞:=fun t=>productBallMax volume denseBallCenter denseBallRadius n
      (fun x=>f (Fin.cons t x)) (Fin.tail y)
    have hg:Measurable g:=
      (productBallMax_measurable_param volume denseBallCenter denseBallRadius n Torus1
        (fun z=>f (Fin.cons z.1 z.2)) (hf.comp measurable_cons)).comp measurable_prodMk_right
    change (∫⁻ ξ,G ξ ∂torusMeasure (n+1))≤A^(n+1)*_
    unfold torusMeasure
    rw [lintegral_product_split (fun _=>volume) G hG]
    have Hpoint:∀ t:Torus1,
      (∫⁻ ξ:Fin n→Torus1,G (Fin.cons t ξ) ∂torusMeasure n)≤
      ENNReal.ofReal (poissonKernel R (w 0) t)*(A^n*g t):=by
      intro t
      have H:=ih (fun ξ=>f (Fin.cons t ξ)) (hf.comp (measurable_cons.comp (measurable_prodMk_left (x:=t))))
        (Fin.tail w) (fun j=>hw j.succ) (Fin.tail θ) (Fin.tail y) (fun j=>hθ j.succ) (fun j=>hy j.succ)
      have hmeas:Measurable (fun ξ:Fin n→Torus1=>(∏ j,ENNReal.ofReal (poissonKernel R (w j.succ) (ξ j)))*f (Fin.cons t ξ)):=
        (measurable_pi_prod (fun (j:Fin n) (ξ:Torus1)=>ENNReal.ofReal (poissonKernel R (w j.succ) ξ))
          (fun j:Fin n=>(poissonKernel_continuous R hR (w j.succ) (hw j.succ)).measurable.ennreal_ofReal)).mul
          (hf.comp (measurable_cons.comp (measurable_prodMk_left (x:=t))))
      unfold G
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]
      rw [lintegral_const_mul _ hmeas]
      exact mul_le_mul_left' H _
    calc
      _≤∫⁻ t:Torus1,ENNReal.ofReal (poissonKernel R (w 0) t)*(A^n*g t):=lintegral_mono Hpoint
      _=A^n*(∫⁻ t:Torus1,ENNReal.ofReal (poissonKernel R (w 0) t)*g t):=by
        rw [←lintegral_const_mul _ (((poissonKernel_continuous R hR _ (hw 0)).measurable.ennreal_ofReal).mul hg)]
        apply lintegral_congr
        intro t
        ac_rfl
      _≤A^n*(A*circleOneMax g (y 0)):=
        mul_le_mul_left' (circle_poisson_receiver_bound g hg R hR _ (hw 0) _ _ (hθ 0) M hM (hy 0)) _
      _=_:=by rw [pow_succ,circleStrongMax,productBallMax];unfold circleOneMax g;ac_rfl
end
end R466
