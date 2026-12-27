import Caloric.ActualPositiveErrorTools

/-! Generic exact two-label positive mixture comparison. This separates
finite algebra and Tonelli from the large actual renewal definitions,
avoiding definal unfolding of the entire labelled kernel during Lean
elaboration. It is an actual theorem for arbitrary measurable inputs,
not a statement about a symbolic pair model. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open MeasureTheory Filter

lemma two_mixture_error_le {A B X Y Z:ℝ≥0∞}(hA:A≠⊤)(hB:B≠⊤):
    pairOutputError (X*A+Y*B) (Z*(A+B))+
      pairOutputError (Y*A+X*B) (Z*(A+B))≤
        (A+B)*(pairOutputError X Z+pairOutputError Y Z) := by
  have h1:pairOutputError (X*A+Y*B) (Z*(A+B))≤
      A*pairOutputError X Z+B*pairOutputError Y Z:=by
    rw [mul_add,mul_comm X A,mul_comm Y B,mul_comm Z A,mul_comm Z B]
    exact (pairOutputError_add_le _ _ _ _).trans_eq (by rw [pairOutputError_mul_left _ _ _ hA,pairOutputError_mul_left _ _ _ hB])
  have h2:pairOutputError (Y*A+X*B) (Z*(A+B))≤
      A*pairOutputError Y Z+B*pairOutputError X Z:=by
    rw [mul_add,mul_comm Y A,mul_comm X B,mul_comm Z A,mul_comm Z B]
    exact (pairOutputError_add_le _ _ _ _).trans_eq (by rw [pairOutputError_mul_left _ _ _ hA,pairOutputError_mul_left _ _ _ hB])
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem two_mixture_lintegral_error {H:Type*}[MeasurableSpace H](μ:Measure H)
    (A B X Y Z:H→ℝ≥0∞)(hA:Measurable A)(hB:Measurable B)(hX:Measurable X)(hY:Measurable Y)(hZ:Measurable Z)
    (hFin:∀ᵐh∂μ,A h≠⊤∧B h≠⊤):
    pairOutputError (∫⁻h,X h*A h+Y h*B h∂μ) (∫⁻h,Z h*(A h+B h)∂μ)+
      pairOutputError (∫⁻h,Y h*A h+X h*B h∂μ) (∫⁻h,Z h*(A h+B h)∂μ)≤
        ∫⁻h,(A h+B h)*(pairOutputError (X h) (Z h)+pairOutputError (Y h) (Z h))∂μ := by
  let U(h:H):=X h*A h+Y h*B h
  let V(h:H):=Y h*A h+X h*B h
  let W(h:H):=Z h*(A h+B h)
  let E(h:H):=pairOutputError (U h) (W h)
  let F(h:H):=pairOutputError (V h) (W h)
  have hU:Measurable U:=(hX.mul hA).add (hY.mul hB)
  have hV:Measurable V:=(hY.mul hA).add (hX.mul hB)
  have hW:Measurable W:=hZ.mul (hA.add hB)
  have hE:Measurable E:=(hU.sub hW).add (hW.sub hU)
  change pairOutputError (∫⁻h,U h∂μ) (∫⁻h,W h∂μ)+
      pairOutputError (∫⁻h,V h∂μ) (∫⁻h,W h∂μ)≤_
  calc
    _≤(∫⁻h,E h∂μ)+(∫⁻h,F h∂μ):=add_le_add (pairOutputError_lintegral_le μ U W hU hW)
      (pairOutputError_lintegral_le μ V W hV hW)
    _=∫⁻h,E h+F h∂μ:=(lintegral_add_left hE F).symm
    _≤_:=by
      apply lintegral_mono_ae
      filter_upwards [hFin] with h hh
      exact two_mixture_error_le hh.1 hh.2


/-- Generic release-row budget: Tonelli before applying the genuine
per-state mass bound. The kernel may depend arbitrarily on h. -/
theorem weighted_error_lintegral_le {H:Type*}[MeasurableSpace H]
    (μ:Measure H)[SFinite μ](A:H→ℝ≥0∞)(K:H→ℝ→ℝ≥0∞)(C:H→ℝ≥0∞)
    (hA:Measurable A)(hK:Measurable (Function.uncurry K))
    (hC:∀ᵐh∂μ,(∫⁻r,K h r)≤C h):
    (∫⁻r:ℝ,∫⁻h,A h*K h r∂μ)≤∫⁻h,A h*C h∂μ := by
  have hF:Measurable (fun z:ℝ×H=>A z.2*K z.2 z.1):=(hA.comp measurable_snd).mul (hK.comp measurable_swap)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hS(h:H):(∫⁻r,A h*K h r)=A h*(∫⁻r,K h r):=
    lintegral_const_mul _ (hK.comp (measurable_const.prodMk measurable_id))
  simp_rw [hS]
  apply lintegral_mono_ae
  filter_upwards [hC] with h hh
  exact mul_le_mul_right hh _

end Caloric.Actual
