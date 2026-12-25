import R17.ActualJointGradientPoint
import R17.JointValueBV
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

theorem actual_max_error_inMeasure {A:ℝ}(hA:0≤A)(E:ℕ→X d→ℝ)
    (hi:∀n,Integrable (E n) volume)(hN:∀n x,0≤E n x)
    (hT:Tendsto (fun n=>∫x,E n x) atTop (𝓝 0)):
    TendstoInMeasure volume (fun n=>actualMaxReal A (E n)) atTop (fun _=>0):=by
  intro ε hε
  let c:=ENNReal.ofReal (ε/2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (half_pos hε)
  have hd:0<d:=by simpa using Fintype.card_pos (α:=Fin d)
  let C:=ENNReal.ofReal ((1+A)^d)*(3:ℝ≥0∞)^d
  have hC:C≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  have hcf:c≠⊤:=ENNReal.ofReal_ne_top
  have hCt:C/c≠⊤:=ENNReal.div_ne_top hC hc.ne'
  have hL:Tendsto (fun n=>(C/c)*ENNReal.ofReal (∫x,E n x)) atTop (𝓝 0):=by
    simpa using (ENNReal.continuous_const_mul hCt).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hT)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL (fun _=>zero_le _)
  intro n
  have hI:∫⁻x,ENNReal.ofReal (E n x)=ENNReal.ofReal (∫x,E n x):=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hN n))).symm
  have hif:(∫⁻x,ENNReal.ofReal (E n x))≠⊤:=hI.trans_ne ENNReal.ofReal_ne_top
  have hB:=aperture_weak_11 hd hA (fun x=>ENNReal.ofReal (E n x)) hif hc hcf
  have hsub:{x:X d|ε≤dist (actualMaxReal A (E n) x) 0}⊆{x|c<posMax A (fun y=>ENNReal.ofReal (E n y)) x}:=by
    intro x hx
    have h0:0≤actualMaxReal A (E n) x:=ENNReal.toReal_nonneg
    change ε≤dist (actualMaxReal A (E n) x) 0 at hx
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg h0] at hx
    have hlt:ε/2<actualMaxReal A (E n) x:=(half_lt_self hε).trans_le hx
    exact ((ENNReal.ofReal_lt_ofReal_iff ((half_pos hε).trans hlt)).mpr hlt).trans_le ENNReal.ofReal_toReal_le
  refine (measure_mono hsub).trans (hB.trans_eq ?_)
  rw [hI]
  change C*ENNReal.ofReal (∫x,E n x)/c=(C/c)*ENNReal.ofReal (∫x,E n x)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

lemma actual_max_real_mono_ae {A:ℝ}{f g:X d→ℝ}(h:∀x,f x≤g x)
    (x:X d)(hFin:posMax A (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    actualMaxReal A f x≤actualMaxReal A g x:=
  ENNReal.toReal_mono hFin (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (h y)) A x)

theorem actual_joint_error_subsequence {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:Integrable F volume)
    (gs:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)(hgs:∀n,Integrable (gs n) volume)(hFs:∀n,Integrable (Fs n) volume)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0))
    {A:ℝ}(hA:0≤A):
    ∃ k:ℕ→ℕ,StrictMono k ∧∀ᵐx∂(volume:Measure (X d)),
      Tendsto (fun n=>gs (k n) x) atTop (𝓝 (g x)) ∧
      Tendsto (fun n=>actualMaxReal A (fun y=>|gs (k n) y-g y|) x) atTop (𝓝 0) ∧
      Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs (k n) y-F y‖) x) atTop (𝓝 0) ∧
      (∀n,posMax A (fun y=>ENNReal.ofReal |gs (k n) y-g y|) x≠⊤) ∧
      (∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs (k n) y-F y‖) x≠⊤):=by
  let E:=fun n (y:X d)=>|gs n y-g y|+‖Fs n y-F y‖
  have hEi(n:ℕ):Integrable (E n) volume:=((hgs n).sub hg).abs.add ((hFs n).sub hF).norm
  have hN(n:ℕ)(y:X d):0≤E n y:=by unfold E;positivity
  have hET:Tendsto (fun n=>∫x,E n x) atTop (𝓝 0):=by
    have H(n:ℕ):(∫x,E n x)=(∫x,|gs n x-g x|)+(∫x,‖Fs n x-F x‖):=by
      exact integral_add (show Integrable (fun x=>|gs n x-g x|) volume from ((hgs n).sub hg).abs)
        (show Integrable (fun x=>‖Fs n x-F x‖) volume from ((hFs n).sub hF).norm)
    simpa only [H,zero_add] using hG.add hV
  obtain ⟨k,hk,hT⟩:=(actual_max_error_inMeasure hA E hEi hN hET).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  have hFin:∀ᵐx∂(volume:Measure (X d)),∀n,posMax A (fun y=>ENNReal.ofReal (E (k n) y)) x≠⊤:=
    ae_all_iff.mpr fun n=>posMax_nonnegative_ae_finite hA (hEi (k n)) (hN (k n))
  have hLower:∀ᵐx∂(volume:Measure (X d)),∀n,ENNReal.ofReal (E (k n) x)≤posMax A (fun y=>ENNReal.ofReal (E (k n) y)) x:=
    ae_all_iff.mpr fun n=>posMax_ge_input_ae (hEi (k n)) (hN (k n)) hA
  filter_upwards [hT,hFin,hLower] with x hx hfin hl
  have hLE(n:ℕ):|gs (k n) x-g x|≤actualMaxReal A (E (k n)) x:=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (by simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN (k n) x)] using ENNReal.toReal_mono (hfin n) (hl n))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>norm_nonneg _) hLE
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>ENNReal.toReal_nonneg)
      (fun n=>actual_max_real_mono_ae (fun y=>le_add_of_nonneg_right (norm_nonneg _)) x (hfin n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _=>ENNReal.toReal_nonneg)
      (fun n=>actual_max_real_mono_ae (fun y=>le_add_of_nonneg_left (abs_nonneg _)) x (hfin n))
  · intro n
    exact ne_top_of_le_ne_top (hfin n) (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg (Fs (k n) y-F y)))) A x)
  · intro n
    exact ne_top_of_le_ne_top (hfin n) (posMax_pointwise_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (abs_nonneg (gs (k n) y-g y)))) A x)

end
end R17
