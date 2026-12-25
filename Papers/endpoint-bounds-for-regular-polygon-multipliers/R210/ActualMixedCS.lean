import R210.ActualLpTools
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2100000

lemma weighted_sqrt_mem2 {f:Plane→ℂ} (hf:MemLp f 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    MemLp (fun x=>‖f x‖*Real.sqrt (w x)) 2 volume:=by
  have B0:0≤B:=(hB 0).1.trans (hB 0).2
  apply (hf.norm.const_mul (Real.sqrt B)).mono'
    (hf.aestronglyMeasurable.norm.mul (Real.continuous_sqrt.measurable.comp hw).aestronglyMeasurable)
  filter_upwards with x
  change ‖‖f x‖*Real.sqrt (w x)‖≤Real.sqrt B*‖f x‖
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB x).2) (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma weighted_mixed_integral {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    (∫ x,‖f x‖*‖g x‖*w x)≤
       Real.sqrt (∫ x,‖f x‖^2*w x)*Real.sqrt (∫ x,‖g x‖^2*w x):=by
  have hF:=weighted_sqrt_mem2 hf hw hB
  have hG:=weighted_sqrt_mem2 hg hw hB
  have H:=weighted_cs_real hF hG (fun _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (fun _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have he:∀ x,(‖f x‖*Real.sqrt (w x))*(‖g x‖*Real.sqrt (w x))=‖f x‖*‖g x‖*w x:=by
    intro x
    calc
      _ = ‖f x‖*‖g x‖*(Real.sqrt (w x))^2:=by ring
      _ = _:=by rw [Real.sq_sqrt (hB x).1]
  simp_rw [he,mul_pow,Real.sq_sqrt (hB _).1] at H
  exact H

theorem weighted_mixed_sum {ι:Type*} [Fintype ι] (f g:ι→Plane→ℂ)
    (hf:∀ i,MemLp (f i) 2 volume) (hg:∀ i,MemLp (g i) 2 volume)
    (w:ι→Plane→ℝ) (hw:∀ i,Measurable (w i)) (hB:∀ i,∃ B:ℝ,∀ x,0≤w i x∧w i x≤B):
    (∑ i,∫ x,‖f i x‖*‖g i x‖*w i x)≤
      Real.sqrt (∑ i,∫ x,‖f i x‖^2*w i x)*Real.sqrt (∑ i,∫ x,‖g i x‖^2*w i x):=by
  classical
  let A:=fun i:ι=>∫ x,‖f i x‖^2*w i x
  let B:=fun i:ι=>∫ x,‖g i x‖^2*w i x
  have hA:∀ i,0≤A i:=fun i=>integral_nonneg fun x=>mul_nonneg (sq_nonneg _) (by obtain ⟨_,h⟩:=hB i;exact (h x).1)
  have hBB:∀ i,0≤B i:=fun i=>integral_nonneg fun x=>mul_nonneg (sq_nonneg _) (by obtain ⟨_,h⟩:=hB i;exact (h x).1)
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι) (fun i=>Real.sqrt (A i)) (fun i=>Real.sqrt (B i))
  simp_rw [Real.sq_sqrt (hA _),Real.sq_sqrt (hBB _)] at hCS
  have hcs':∑ i,Real.sqrt (A i)*Real.sqrt (B i)≤Real.sqrt (∑ i,A i)*Real.sqrt (∑ i,B i):=by
    have H:=Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (sum_nonneg fun i _=>hA i)] at H
    exact (le_abs_self _).trans H
  refine (sum_le_sum (fun i _=>?_)).trans hcs'
  obtain ⟨_,hb⟩:=hB i
  exact weighted_mixed_integral (hf i) (hg i) (hw i) hb

lemma weighted_mixed_integrable {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    Integrable (fun x=>‖f x‖*‖g x‖*w x):=by
  have hF:=weighted_sqrt_mem2 hf hw hB
  have hG:=weighted_sqrt_mem2 hg hw hB
  have H:=hF.integrable_mul hG
  apply H.congr
  filter_upwards with x
  change (‖f x‖*Real.sqrt (w x))*(‖g x‖*Real.sqrt (w x))=_
  calc
    _ = ‖f x‖*‖g x‖*(Real.sqrt (w x))^2:=by ring
    _ = _:=by rw [Real.sq_sqrt (hB x).1]
end
end R210.Actual
