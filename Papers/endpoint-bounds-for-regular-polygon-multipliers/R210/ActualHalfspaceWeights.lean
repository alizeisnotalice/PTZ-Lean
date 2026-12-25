import R210.ActualPositivePairing
import R210.ActualHalfspacePair
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def testOutput (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℝ) (h:L2) (x:Plane):ℝ:=
    ‖pointwiseT (rotateSymbol β γ lam mu θ 0 0 H) h x‖
lemma testOutput_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    Continuous (testOutput β γ lam mu H θ h):=
  (pointwiseT_continuous _ (rotate_compact β γ hlam hmu θ 0 0 H) h).norm
lemma testOutput_mem2 (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    MemLp (testOutput β γ lam mu H θ h) 2 volume:=
  ((Lp.memLp (T (rotateSymbol β γ lam mu θ 0 0 H) h)).ae_eq (pointwiseT_ae _ (rotate_compact β γ hlam hmu θ 0 0 H) h).symm).norm
lemma testOutput_nonneg (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℝ) (h:L2) (x:Plane):
    0≤testOutput β γ lam mu H θ h x:=norm_nonneg _
lemma testOutput_bounded (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    ∃ B:ℝ,∀ x,testOutput β γ lam mu H θ h x≤B:=
  ⟨_,pointwiseT_bound _ (rotate_compact β γ hlam hmu θ 0 0 H) h⟩

lemma convMax_bound_each (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (h:L2) {M:ℕ} (j:Fin (M+1)) (x:Plane):
    positiveConv (kernelP lam mu (θ j)) (testOutput β γ lam mu H (θ j) h) x≤convMax β γ lam mu H θ h M x:=
  finiteMax_ge (fun k y=>∫ z,kernelP lam mu (θ k) z*‖pointwiseT (rotateSymbol β γ lam mu (θ k) 0 0 H) h (y-z)‖) (Nat.le_of_lt_succ j.isLt) x

lemma max_bound_each (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (h:L2) {M:ℕ} (j:Fin (M+1)) (x:Plane):
    testOutput β γ lam mu H (θ j) h x≤translatedMax β γ lam mu 0 0 H θ h M x:=by
  unfold translatedMax testOutput
  have E:∀ k:ℕ,shift lam mu (θ k) 0 0=0:=by intro k;simp [shift]
  simp_rw [E,sub_zero]
  exact finiteMax_ge (fun k y=>‖pointwiseT (rotateSymbol β γ lam mu (θ k) 0 0 H) h y‖) (Nat.le_of_lt_succ j.isLt) x

lemma convMax_nonneg (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):
    0≤convMax β γ lam mu H θ f M x:=by
  unfold convMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  exact integral_nonneg fun z=>mul_nonneg (kernelP_nonneg hlam hmu (θ j) z) (norm_nonneg _)

/-- All actual kernel-weighted tests in the first line of Proposition 3.1.
The right-hand maximal profile is the actual convolution maximal function
already established by Lemma 2.1. -/
theorem kernel_weighted_sum (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (h:L2) (M:ℕ) (X A:Fin (M+1)→Spectrum)
    {C1:ℝ} (hC1:0≤C1) (hA:∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)
    (hMax:Integrable (fun x=>convMax β γ lam mu H θ h M x^2)):
    (∑ j:Fin (M+1),∫ x,‖((X j).apply (A j).symbol).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤
      (C1^2*∫ z,weight z)*squareEnergy (fun j=>(X j).inverse)*
       Real.sqrt (∫ x,convMax β γ lam mu H θ h M x^2):=by
  let Y:=fun j:Fin (M+1)=>(X j).apply (A j).symbol
  let w:=fun j:Fin (M+1)=>testOutput β γ lam mu H (θ j) h
  let g:=fun (j:Fin (M+1)) (x:Plane)=>‖(X j).inverse x‖^2
  let P:=fun j:Fin (M+1)=>kernelP lam mu (θ j)
  let W:=convMax β γ lam mu H θ h M
  let J:=C1^2*∫ z,weight z
  have J0:0≤J:=mul_nonneg (sq_nonneg _) (integral_nonneg fun z=>(weight_positive z).le)
  have hw:∀ j,MemLp (w j) 2 volume:=fun j=>testOutput_mem2 β γ hlam hmu H (θ j) h
  have hwM:∀ j,Measurable (w j):=fun j=>(testOutput_continuous β γ hlam hmu H (θ j) h).measurable
  have hg:∀ j,MemLp (g j) 2 volume:=fun j=>mem2_normsq (X j).inverse_mem4
  have hgM:∀ j,Measurable (g j):=fun j=>(X j).inverse_continuous.norm.measurable.pow_const 2
  have hgm:∀ j x,0≤g j x:=fun _ _=>sq_nonneg _
  have hwm:∀ j x,0≤w j x:=fun _ _=>norm_nonneg _
  have hPair:∀ j,Integrable (fun x=>positiveConv (P j) (g j) x*w j x)∧
      (∫ x,positiveConv (P j) (g j) x*w j x)=∫ x,g j x*positiveConv (P j) (w j) x:=fun j=>
        actual_positive_pair (kernelP_integrable hlam hmu (θ j)) (kernelP_continuous hlam hmu (θ j)).measurable
          (kernelP_nonneg hlam hmu (θ j)) (kernelP_even lam mu (θ j)) (hg j) (hgM j) (hgm j)
          (hw j) (hwM j) (hwm j)
  have hMaxM:Measurable W:=convMax_measurable β γ hlam hmu H θ h M
  have hW0:∀ x,0≤W x:=convMax_nonneg β γ hlam hmu H θ h M
  have hW:MemLp W 2 volume:=(memLp_two_iff_integrable_sq_norm hMaxM.aestronglyMeasurable).mpr
    (by simpa [Real.norm_eq_abs,sq_abs] using hMax)
  have hWi:∀ j,Integrable (fun x=>g j x*W x):=fun j=>(hg j).integrable_mul hW
  have hYi:∀ j,Integrable (fun x=>‖(Y j).inverse x‖^2*w j x):=fun j=>(mem2_normsq (Y j).inverse_mem4).integrable_mul (hw j)
  have hPi:∀ j,Integrable (fun x=>g j x*positiveConv (P j) (w j) x):=fun j=>
    (actual_positive_pair (kernelP_integrable hlam hmu (θ j)) (kernelP_continuous hlam hmu (θ j)).measurable
      (kernelP_nonneg hlam hmu (θ j)) (kernelP_even lam mu (θ j)) (hw j) (hwM j) (hwm j) (hg j) (hgM j) (hgm j)).1.congr
      (Eventually.of_forall fun x=>mul_comm _ _)
  have Hsum:∑ j:Fin (M+1),(∫ x,‖(Y j).inverse x‖^2*w j x)≤J*(∑ j:Fin (M+1),∫ x,g j x*W x):=by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    calc
      _ ≤ ∫ x,J*(positiveConv (P j) (g j) x*w j x):=by
        apply integral_mono (hYi j) ((hPair j).1.const_mul J)
        intro x
        have H:=smooth_kernel_bound_actual hlam hmu (θ j) (A j) (X j) hC1 (hA j) x
        change ‖(Y j).inverse x‖^2≤J*positiveConv (P j) (g j) x at H
        exact (mul_le_mul_of_nonneg_right H (hwm j x)).trans_eq (mul_assoc _ _ _)
      _ = J*(∫ x,g j x*positiveConv (P j) (w j) x):=by rw [integral_const_mul,(hPair j).2]
      _ ≤ J*(∫ x,g j x*W x):=mul_le_mul_of_nonneg_left
        (integral_mono (hPi j) (hWi j) (fun x=>mul_le_mul_of_nonneg_left
          (convMax_bound_each β γ lam mu H θ h j x) (hgm j x))) J0
  refine Hsum.trans ?_
  exact (mul_le_mul_of_nonneg_left (pair_squareProfile (fun j=>(X j).inverse_mem4) hW hW0) J0).trans_eq (by unfold J W;ring)

theorem unweighted_max_sum (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℕ→ℝ) (h:L2)
    (M:ℕ) (Q:Fin (M+1)→Spectrum)
    (hMax:Integrable (fun x=>translatedMax β γ lam mu 0 0 H θ h M x^2)):
    (∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤
      squareEnergy (fun j=>(Q j).inverse)*Real.sqrt (∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2):=by
  let W:=translatedMax β γ lam mu 0 0 H θ h M
  have hWM:Measurable W:=(translatedMax_continuous β γ hlam hmu 0 0 H θ h M).measurable
  have hW:MemLp W 2 volume:=(memLp_two_iff_integrable_sq_norm hWM.aestronglyMeasurable).mpr (by simpa [Real.norm_eq_abs,sq_abs] using hMax)
  have hW0:∀ x,0≤W x:=translatedMax_nonneg β γ lam mu 0 0 H θ h M
  refine (sum_le_sum (fun j _=>integral_mono ((mem2_normsq (Q j).inverse_mem4).integrable_mul (testOutput_mem2 β γ hlam hmu H _ h))
    ((mem2_normsq (Q j).inverse_mem4).integrable_mul hW) (fun x=>mul_le_mul_of_nonneg_left (max_bound_each β γ lam mu H θ h j x) (sq_nonneg _)))).trans ?_
  exact pair_squareProfile (fun j=>(Q j).inverse_mem4) hW hW0
end
end R210.Actual
