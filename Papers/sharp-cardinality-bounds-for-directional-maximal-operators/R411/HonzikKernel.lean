import R411.HonzikPhase
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

lemma honzikInverse_memLp {n : ℕ} {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    MemLp (𝓕⁻ w) 2 volume :=
  (Lp.memLp ((actualFourierL2 n).symm (hw2.toLp w))).ae_eq (honzikInverse_ae hw hw2).symm

lemma honzikInverse_normSq {n : ℕ} {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    (∫ x,‖𝓕⁻ w x‖^2) = ∫ ξ,‖w ξ‖^2 := by
  calc
    _ = ∫ x,‖(actualFourierL2 n).symm (hw2.toLp w) x‖^2 := by
      apply integral_congr_ae
      filter_upwards [honzikInverse_ae hw hw2] with x hx
      rw [hx]
    _ = ‖(actualFourierL2 n).symm (hw2.toLp w)‖^2 := (actualL2_norm_sq_integral _).symm
    _ = ‖hw2.toLp w‖^2 := by rw [LinearIsometryEquiv.norm_map]
    _ = ∫ ξ,‖hw2.toLp w ξ‖^2 := actualL2_norm_sq_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hw2.coeFn_toLp] with ξ hξ
      rw [hξ]

lemma honzikIteratedDerivative_integrable {n N : ℕ} {b : DInput n}
    (hb : ContDiff ℝ N b) (hbS : HasCompactSupport b) (k : ℕ) (hk : k ≤ N) :
    Integrable (iteratedFDeriv ℝ k b) :=
  (hb.continuous_iteratedFDeriv (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hbS.iteratedFDeriv k)

lemma honzikDerivativeComponent_continuous {n N k : ℕ} {b : DInput n}
    (hb : ContDiff ℝ N b) (hk : k ≤ N) (u : Fin k→DVec n) :
    Continuous (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) := by
  have H := hb.continuous_iteratedFDeriv (show (k:WithTop ℕ∞) ≤ N from by exact_mod_cast hk)
  exact H.eval continuous_const

lemma honzikDerivativeComponent_support {n k : ℕ} {b : DInput n} (hS : HasCompactSupport b)
    (u : Fin k→DVec n) : HasCompactSupport (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) :=
  (hS.iteratedFDeriv (𝕜:=ℝ) k).comp_left
    (g:=fun M : ContinuousMultilinearMap ℝ (fun _ : Fin k=>DVec n) ℂ=>M u) (by simp)

lemma honzikDerivativeInverse_norm {n N k : ℕ} {b : DInput n} (hb : ContDiff ℝ N b)
    (hbS : HasCompactSupport b) (hk : k ≤ N) (u : Fin k→DVec n) (y : DVec n) :
    ‖𝓕⁻ (fun ξ=>(iteratedFDeriv ℝ k b ξ) u) y‖ =
      (2*Real.pi)^k*(∏ i, |inner ℝ y (u i)|)*‖𝓕⁻ b y‖ := by
  have hI : ∀ j : ℕ,(j:ℕ∞) ≤ N→Integrable (iteratedFDeriv ℝ j b) :=
    fun j hj=>honzikIteratedDerivative_integrable hb hbS j (by exact_mod_cast hj)
  have H := Real.fourierIntegral_iteratedFDeriv (N:=(N:ℕ∞)) hb hI (show (k:ℕ∞) ≤ N by exact_mod_cast hk)
  simp only [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  rw [← Real.fourierIntegral_continuousMultilinearMap_apply (hI k (by exact_mod_cast hk)),H,
    VectorFourier.fourierPowSMulRight_apply,norm_smul,norm_smul,norm_pow,norm_neg,norm_mul,
      Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖=2 by norm_num,abs_of_pos Real.pi_pos,Real.norm_eq_abs,Finset.abs_prod]
  simp only [ContinuousLinearMap.neg_apply,innerSL_apply,inner_neg_left,neg_neg,abs_neg]
  ring

/-- Weighted monomial L² mass on the true inverse kernel, from exact
multidimensional integration by parts and L¹∩L² Plancherel. -/
lemma honzikDerivativeInverse_energy {n N k : ℕ} {b : DInput n} (hb : ContDiff ℝ N b)
    (hbS : HasCompactSupport b) (hk : k ≤ N) (u : Fin k→DVec n) :
    Integrable (fun y=>(∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2) ∧
    (∫ y,(∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2) =
     ((2*Real.pi)^(2*k))⁻¹ * ∫ ξ, ‖(iteratedFDeriv ℝ k b ξ) u‖^2 := by
  let D (ξ : DVec n) := (iteratedFDeriv ℝ k b ξ) u
  have hC := honzikDerivativeComponent_continuous hb hk u
  have hS := honzikDerivativeComponent_support hbS u
  have hL1 : Integrable D := hC.integrable_of_hasCompactSupport hS
  have hL2 : MemLp D 2 volume := hC.memLp_of_hasCompactSupport hS
  have hF2 := honzikInverse_memLp hL1 hL2
  have hI : Integrable (fun x=>‖𝓕⁻ D x‖^2) := hF2.integrable_norm_pow (by norm_num)
  let C := (2*Real.pi)^(2*k)
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hE (y : DVec n) :
      (∏ i, (inner ℝ y (u i))^2)*‖𝓕⁻ b y‖^2 = C⁻¹*‖𝓕⁻ D y‖^2 := by
    rw [show ‖𝓕⁻ D y‖=(2*Real.pi)^k*(∏ i,|inner ℝ y (u i)|)*‖𝓕⁻ b y‖ from honzikDerivativeInverse_norm hb hbS hk u y,
      mul_pow,mul_pow,← pow_mul,← Finset.prod_pow]
    simp_rw [sq_abs]
    dsimp [C]
    rw [Nat.mul_comm k 2,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  simp_rw [hE]
  refine ⟨hI.const_mul _,?_⟩
  rw [integral_const_mul,honzikInverse_normSq hL1 hL2]

def honzikKernelWeight {n : ℕ} (y : DVec n) : ℝ := ∏ i : Fin n, (1+(y i)^2)

lemma honzikKernelWeight_pos {n : ℕ} (y : DVec n) : 0 < honzikKernelWeight y := by
  unfold honzikKernelWeight
  exact Finset.prod_pos (fun i hi=>by positivity)

lemma honzikKernelWeight_inv_integrable (n : ℕ) :
    Integrable (fun y : DVec n=>(honzikKernelWeight y)⁻¹) := by
  have hI : Integrable (fun y : Fin n→ℝ=>∏ i : Fin n,(1+(y i)^2)⁻¹) :=
    Integrable.fintype_prod (μ:=fun _ : Fin n=>(volume:Measure ℝ)) (fun _=>integrable_inv_one_add_sq)
  have H := ((EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).integrable_comp hI.1).2 hI
  change Integrable (fun y : DVec n=>∏ i : Fin n,(1+(y i)^2)⁻¹) at H
  simpa only [honzikKernelWeight,Finset.prod_inv_distrib] using H

lemma honzikKernelWeight_inv_mass (n : ℕ) :
    (∫ y : DVec n,(honzikKernelWeight y)⁻¹)=Real.pi^n := by
  simp only [honzikKernelWeight,← Finset.prod_inv_distrib]
  change (∫ y : DVec n,(fun z : Fin n→ℝ=>∏ i : Fin n,(1+(z i)^2)⁻¹) ((EuclideanSpace.measurableEquiv (Fin n)) y))=_
  calc
    _ = ∫ z : Fin n→ℝ,∏ i : Fin n,(1+(z i)^2)⁻¹ :=
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin n)).integral_comp' (fun z=>∏ i : Fin n,(1+(z i)^2)⁻¹)
    _ = _ := by
      rw [integral_fin_nat_prod_volume_eq_prod (fun (_ : Fin n) (x : ℝ)=>(1+x^2)⁻¹)]
      simp [integral_univ_inv_one_add_sq]

def honzikMixedBasis {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) : DVec n :=
  EuclideanSpace.single (S.equivFin.symm i).val 1

lemma honzikMixedBasis_prod {n : ℕ} (S : Finset (Fin n)) (y : DVec n) :
    (∏ i : Fin S.card,(inner ℝ y (honzikMixedBasis S i))^2) =
      ∏ j ∈ S,(y j)^2 := by
  simp only [honzikMixedBasis,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]
  rw [S.equivFin.symm.prod_comp (fun i=> (y i.val)^2)]
  exact Finset.prod_coe_sort S (fun i=> (y i)^2)

lemma honzikKernelWeight_expansion {n : ℕ} (y : DVec n) :
    honzikKernelWeight y = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        ∏ j ∈ S,(y j)^2 := by
  unfold honzikKernelWeight
  rw [Finset.prod_congr rfl (fun i hi=>add_comm (1:ℝ) ((y i)^2)),Finset.prod_add]
  simp

/-- Exact product Sobolev kernel energy. Every term is a genuine mixed
first derivative in a distinct subset of coordinates. -/
theorem honzikKernelWeight_energy {n : ℕ} {b : DInput n}
    (hb : ContDiff ℝ n b) (hbS : HasCompactSupport b) :
    Integrable (fun y=>honzikKernelWeight y*‖𝓕⁻ b y‖^2) ∧
    (∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
       ((2*Real.pi)^(2*S.card))⁻¹ *
         ∫ ξ, ‖(iteratedFDeriv ℝ S.card b ξ) (honzikMixedBasis S)‖^2 := by
  have hT (S : Finset (Fin n)) :
      Integrable (fun y=>(∏ j ∈ S,(y j)^2)*‖𝓕⁻ b y‖^2) ∧
      (∫ y,(∏ j ∈ S,(y j)^2)*‖𝓕⁻ b y‖^2) =
       ((2*Real.pi)^(2*S.card))⁻¹ *
         ∫ ξ, ‖(iteratedFDeriv ℝ S.card b ξ) (honzikMixedBasis S)‖^2 := by
    have H := honzikDerivativeInverse_energy hb hbS
       (show S.card ≤ n by simpa using S.card_le_univ) (honzikMixedBasis S)
    simpa only [honzikMixedBasis_prod] using H
  simp_rw [honzikKernelWeight_expansion,Finset.sum_mul]
  constructor
  · exact integrable_finset_sum _ (fun S hS=>(hT S).1)
  · rw [integral_finset_sum _ (fun S hS=>(hT S).1)]
    exact Finset.sum_congr rfl (fun S hS=>(hT S).2)

lemma honzikKernelWeight_continuous (n : ℕ) : Continuous (honzikKernelWeight (n:=n)) := by
  unfold honzikKernelWeight
  fun_prop

lemma honzikKernelWeight_inv_continuous (n : ℕ) :
    Continuous (fun y : DVec n=>(honzikKernelWeight y)⁻¹) :=
  (honzikKernelWeight_continuous n).inv₀ (fun y=>(honzikKernelWeight_pos y).ne')

lemma honzikKernelWeight_sqrt_cancel {n : ℕ} (y : DVec n) :
    Real.sqrt (honzikKernelWeight y)*Real.sqrt ((honzikKernelWeight y)⁻¹)=1 := by
  rw [← Real.sqrt_mul (honzikKernelWeight_pos y).le,
    mul_inv_cancel₀ (honzikKernelWeight_pos y).ne',Real.sqrt_one]

/-- Finite product Sobolev energy yields the actual inverse kernel L¹. -/
lemma honzikKernel_integrable {n : ℕ} {b : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) : Integrable (𝓕⁻ b) := by
  have hBc := hb.continuous
  have hBI := hBc.integrable_of_hasCompactSupport hbS (μ:=volume)
  have hK := honzikInverse_continuous hBI
  let F (y : DVec n) := Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖
  let G (y : DVec n) := Real.sqrt ((honzikKernelWeight y)⁻¹)
  have hF : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq (((honzikKernelWeight_continuous n).sqrt.mul hK.norm).aestronglyMeasurable)).2
    change Integrable (fun y=>F y^2)
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
    exact (honzikKernelWeight_energy hb hbS).1
  have hG : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq ((honzikKernelWeight_inv_continuous n).sqrt.aestronglyMeasurable)).2
    change Integrable (fun y=>G y^2)
    simp_rw [G,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    exact honzikKernelWeight_inv_integrable n
  have H := hF.integrable_mul hG
  apply (integrable_norm_iff hK.aestronglyMeasurable).1
  convert H using 1
  funext y
  change ‖𝓕⁻ b y‖ = (Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖)*Real.sqrt ((honzikKernelWeight y)⁻¹)
  rw [mul_right_comm,honzikKernelWeight_sqrt_cancel,one_mul]

lemma honzikKernel_fourier {n : ℕ} {b : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) : 𝓕 (𝓕⁻ b)=b := by
  have hI := honzikKernel_integrable hb hbS
  have H := ((LinearIsometryEquiv.neg ℝ : DVec n≃ₗᵢ[ℝ]DVec n).measurePreserving.integrable_comp hI.aestronglyMeasurable).2 hI
  have hEq : (𝓕⁻ b) ∘ (LinearIsometryEquiv.neg ℝ : DVec n≃ₗᵢ[ℝ]DVec n)=𝓕 b := by
    funext y
    change 𝓕⁻ b (-y)=𝓕 b y
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg]
  rw [hEq] at H
  exact hb.continuous.fourier_inversion_inv (hb.continuous.integrable_of_hasCompactSupport hbS) H

lemma honzikInverse_bound {n : ℕ} (w : DInput n) (x : DVec n) :
    ‖𝓕⁻ w x‖ ≤ ∫ ξ,‖w ξ‖ := by
  rw [Real.fourierIntegralInv_eq']
  have H := norm_integral_le_integral_norm (μ:=volume)
      (fun ξ=>Complex.exp ((2*Real.pi*inner ℝ ξ x:ℝ)*Complex.I)•w ξ)
  simpa only [norm_smul,show ∀ ξ : DVec n,‖Complex.exp ((2*Real.pi*inner ℝ ξ x:ℝ)*Complex.I)‖=1
    from fun ξ=>honzikPhase_norm _,one_mul] using H

/-- Genuine convolution representation for the compact C^n symbol acting on
an arbitrary integrable frequency input. Uses already proved Fourier bilinear
duality and the actual inverse kernel L¹, not a formal convolution premise. -/
lemma honzikKernel_apply {n : ℕ} {b w : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) (hw : Integrable w) (x : DVec n) :
    𝓕⁻ (fun ξ=>b ξ*w ξ) x = ∫ y,𝓕⁻ b y*𝓕⁻ w (x-y) := by
  let g (ξ : DVec n) := honzikPhase (inner ℝ ξ x)*w ξ
  have hg : Integrable g := hw.bdd_mul
    (honzikPhase_continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    ⟨1,fun _=>by simp⟩
  have H := actual_fourier_bilinear (honzikKernel_integrable hb hbS) hg
  rw [honzikKernel_fourier hb hbS] at H
  have hA (y : DVec n) : 𝓕 g y = 𝓕⁻ w (x-y) := by
    rw [Real.fourierIntegral_eq',Real.fourierIntegralInv_eq']
    congr 1
    funext ξ
    simp only [g,inner_sub_right,smul_eq_mul]
    rw [show -2*Real.pi*inner ℝ ξ y=2*Real.pi*(-inner ℝ ξ y) by ring]
    change honzikPhase (-inner ℝ ξ y)*(honzikPhase (inner ℝ ξ x)*w ξ)=
      honzikPhase (inner ℝ ξ x-inner ℝ ξ y)*w ξ
    rw [sub_eq_add_neg,honzikPhase_add]
    ring
  simp_rw [hA] at H
  rw [← H,Real.fourierIntegralInv_eq']
  congr 1
  funext ξ
  change honzikPhase (inner ℝ ξ x)*(b ξ*w ξ)=b ξ*(honzikPhase (inner ℝ ξ x)*w ξ)
  ring

def honzikKernelReceiver {n : ℕ} (f : DInput n) (x : DVec n) : ℝ :=
  ∫ y,(honzikKernelWeight y)⁻¹*‖f (x-y)‖^2

lemma honzikKernelReceiver_integrable {n : ℕ} {w : DInput n} (hw : Integrable w)
    (x : DVec n) :
    Integrable (fun y=>(honzikKernelWeight y)⁻¹*‖𝓕⁻ w (x-y)‖^2) := by
  let A := ∫ ξ,‖w ξ‖
  have hA : 0 ≤ A := integral_nonneg (fun _=>norm_nonneg _)
  have hC := honzikInverse_continuous hw
  apply ((honzikKernelWeight_inv_integrable n).const_mul (A^2)).mono'
  · exact ((honzikKernelWeight_inv_continuous n).mul ((hC.comp (continuous_const.sub continuous_id)).norm.pow 2)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (honzikInverse_bound w _) _) (inv_nonneg.mpr (honzikKernelWeight_pos y).le)

lemma honzikKernelReceiver_nonneg {n : ℕ} (f : DInput n) (x : DVec n) :
    0 ≤ honzikKernelReceiver f x :=
  integral_nonneg (fun y=>mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _))

/-- Pointwise weighted common-kernel estimate, with a real integral output
and exactly the actual inverse-transform multiplier. -/
lemma honzikKernel_pointwise {n : ℕ} {b w : DInput n} (hb : ContDiff ℝ n b)
    (hbS : HasCompactSupport b) (hw : Integrable w) (x : DVec n)
    (B : ℝ) (hB : 0 ≤ B) (hBound : ∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2 ≤ B) :
    ‖𝓕⁻ (fun ξ=>b ξ*w ξ) x‖^2 ≤ B*honzikKernelReceiver (𝓕⁻ w) x := by
  let F (y : DVec n) := Real.sqrt (honzikKernelWeight y)*‖𝓕⁻ b y‖
  let G (y : DVec n) := Real.sqrt ((honzikKernelWeight y)⁻¹)*‖𝓕⁻ w (x-y)‖
  have hK := honzikInverse_continuous (hb.continuous.integrable_of_hasCompactSupport hbS)
  have hW := honzikInverse_continuous hw
  have hF : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq (((honzikKernelWeight_continuous n).sqrt.mul hK.norm).aestronglyMeasurable)).2
    change Integrable (fun y=>F y^2)
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
    exact (honzikKernelWeight_energy hb hbS).1
  have hG : MemLp G 2 volume := by
    apply (memLp_two_iff_integrable_sq
      (((honzikKernelWeight_inv_continuous n).sqrt.mul ((hW.comp (continuous_const.sub continuous_id)).norm)).aestronglyMeasurable)).2
    change Integrable (fun y=>G y^2)
    simp_rw [G,mul_pow,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    exact honzikKernelReceiver_integrable hw x
  have hE (y : DVec n) : ‖𝓕⁻ b y*𝓕⁻ w (x-y)‖=F y*G y := by
    rw [norm_mul]
    dsimp [F,G]
    calc
      _ = 1*(‖𝓕⁻ b y‖*‖𝓕⁻ w (x-y)‖) := by rw [one_mul]
      _ = _ := by rw [← honzikKernelWeight_sqrt_cancel y]; ring
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two (μ:=volume) (f:=F) (g:=G)
    (Eventually.of_forall (fun y=>by dsimp [F]; positivity))
    (Eventually.of_forall (fun y=>by dsimp [G]; positivity))
    (by simpa using hF) (by simpa using hG)
  have hN := norm_integral_le_integral_norm (μ:=volume) (fun y=>𝓕⁻ b y*𝓕⁻ w (x-y))
  simp_rw [hE] at hN
  have hP := hN.trans hHolder
  simp only [show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast] at hP
  norm_num at hP
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hP
  have hFX : (∫ y,F y^2) = ∫ y,honzikKernelWeight y*‖𝓕⁻ b y‖^2 := by
    simp_rw [F,mul_pow,Real.sq_sqrt (honzikKernelWeight_pos _).le]
  have hGX : (∫ y,G y^2) = honzikKernelReceiver (𝓕⁻ w) x := by
    simp_rw [G,mul_pow,Real.sq_sqrt (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    rfl
  rw [hFX,hGX] at hP
  have hQ := hP.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hBound) (Real.sqrt_nonneg _))
  have hS := pow_le_pow_left₀ (norm_nonneg _) hQ 2
  rw [mul_pow,Real.sq_sqrt hB,Real.sq_sqrt (honzikKernelReceiver_nonneg _ _)] at hS
  rw [honzikKernel_apply hb hbS hw]
  exact hS

lemma honzikKernelReceiver_lintegral {n : ℕ} {w : DInput n} (hw : Integrable w) :
    (∫⁻ x,ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)) =
      ENNReal.ofReal (Real.pi^n) * ∫⁻ x,ENNReal.ofReal (‖𝓕⁻ w x‖^2) := by
  let F (x y : DVec n) := ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
    ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)
  have hW := honzikInverse_continuous hw
  have hF : Measurable (Function.uncurry F) :=
    (ENNReal.measurable_ofReal.comp ((honzikKernelWeight_inv_continuous n).comp continuous_snd).measurable).mul
      (ENNReal.measurable_ofReal.comp ((hW.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable)
  have hE (x : DVec n) : ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)=∫⁻ y,F x y := by
    unfold honzikKernelReceiver
    rw [ofReal_integral_eq_lintegral_ofReal (honzikKernelReceiver_integrable hw x) (Eventually.of_forall (fun y=>
      mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)))]
    simp_rw [F,ENNReal.ofReal_mul (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
  simp_rw [hE]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hT (y : DVec n) : (∫⁻ x,F x y)=ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
      ∫⁻ x,ENNReal.ofReal (‖𝓕⁻ w x‖^2) := by
    unfold F
    have hM : Measurable (fun x : DVec n=>ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)) :=
      ENNReal.measurable_ofReal.comp ((hW.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable
    rw [lintegral_const_mul (μ:=volume) _ hM]
    have H := (measurePreserving_add_right (volume:Measure (DVec n)) (-y)).lintegral_comp
       (ENNReal.measurable_ofReal.comp (hW.norm.pow 2).measurable)
    simpa only [sub_eq_add_neg] using congrArg (fun z=>ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*z) H
  simp_rw [hT]
  have hM : Measurable (fun y : DVec n=>ENNReal.ofReal ((honzikKernelWeight y)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (honzikKernelWeight_inv_continuous n).measurable
  rw [lintegral_mul_const (μ:=volume) _ hM,
    ← ofReal_integral_eq_lintegral_ofReal (honzikKernelWeight_inv_integrable n)
      (Eventually.of_forall (fun y=>inv_nonneg.mpr (honzikKernelWeight_pos y).le)),
    honzikKernelWeight_inv_mass]

/-- Uniform L² bound for the maximum of any finite family of compact
C^n symbols with a common mixed-derivative energy budget. No dependence on
the number of symbols occurs in this local frequency block bound. -/
theorem honzikKernelFamily_bound {n : ℕ} {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (b : I→DInput n) (hb : ∀ i ∈ s,ContDiff ℝ n (b i)) (hbS : ∀ i ∈ s,HasCompactSupport (b i))
    (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ i ∈ s,∫ y,honzikKernelWeight y*‖𝓕⁻ (b i) y‖^2 ≤ B)
    {w : DInput n} (hw : Integrable w) (hw2 : MemLp w 2 volume) :
    honzikFamilyEnergy s hs (fun i=>𝓕⁻ (fun ξ=>b i ξ*w ξ)) ≤
      ENNReal.ofReal (B*Real.pi^n)*ENNReal.ofReal (∫ ξ,‖w ξ‖^2) := by
  have hP (x : DVec n) : honzikComplexMaxSq s hs (fun i=>𝓕⁻ (fun ξ=>b i ξ*w ξ) x) ≤
      B*honzikKernelReceiver (𝓕⁻ w) x := Finset.sup'_le hs _
      (fun i hi=>honzikKernel_pointwise (hb i hi) (hbS i hi) hw x B hB (hBound i hi))
  have hM : Measurable (fun x=>ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)) := by
    have hW := honzikInverse_continuous hw
    let F (x y : DVec n) := ENNReal.ofReal ((honzikKernelWeight y)⁻¹)*
      ENNReal.ofReal (‖𝓕⁻ w (x-y)‖^2)
    have hF : Measurable (Function.uncurry F) :=
      (ENNReal.measurable_ofReal.comp ((honzikKernelWeight_inv_continuous n).comp continuous_snd).measurable).mul
        (ENNReal.measurable_ofReal.comp ((hW.comp (continuous_fst.sub continuous_snd)).norm.pow 2).measurable)
    have hE (x : DVec n) : ENNReal.ofReal (honzikKernelReceiver (𝓕⁻ w) x)=∫⁻ y,F x y := by
      unfold honzikKernelReceiver
      rw [ofReal_integral_eq_lintegral_ofReal (honzikKernelReceiver_integrable hw x) (Eventually.of_forall (fun y=>
        mul_nonneg (inv_nonneg.mpr (honzikKernelWeight_pos y).le) (sq_nonneg _)))]
      simp_rw [F,ENNReal.ofReal_mul (inv_nonneg.mpr (honzikKernelWeight_pos _).le)]
    simp_rw [hE]
    exact hF.lintegral_prod_right
  unfold honzikFamilyEnergy
  have H := lintegral_mono (μ:=volume) (fun x=>ENNReal.ofReal_le_ofReal (hP x))
  simp_rw [ENNReal.ofReal_mul hB] at H
  rw [lintegral_const_mul _ hM,honzikKernelReceiver_lintegral hw] at H
  have hL2 := honzikInverse_memLp hw hw2
  rw [← ofReal_integral_eq_lintegral_ofReal (hL2.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
      (Eventually.of_forall (fun x=>sq_nonneg _)),honzikInverse_normSq hw hw2,← mul_assoc,← ENNReal.ofReal_mul hB] at H
  exact H

end
end R411
