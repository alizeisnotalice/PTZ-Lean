import R493.FrequencyLocalization
import R493.LatticeCutoff
namespace R493
open MeasureTheory Set Filter Metric
open scoped FourierTransform SchwartzMap RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def BFBand {d:ℕ} (ρ:ℝ) (φ:𝓢(DVec d,ℂ)) : Prop :=
  ∀ ξ, ρ < ‖ξ‖ → 𝓕 (⇑φ) ξ=0

theorem BFinverse_neg {d:ℕ} (f:DVec d→ℂ) (ξ:DVec d) :
    𝓕⁻ f ξ=𝓕 f (-ξ) := by
  rw [Real.fourierIntegralInv_eq',Real.fourierIntegral_eq']
  congr 1; funext x
  simp [inner_neg_right]

theorem BFfourier_smul {d:ℕ} (φ:𝓢(DVec d,ℂ)) (c:ℂ) (ξ:DVec d) :
    𝓕 (⇑(c • φ)) ξ=c*𝓕 (⇑φ) ξ :=
  congrFun (congrArg (fun f:𝓢(DVec d,ℂ)=> (f:DVec d→ℂ))
    ((SchwartzMap.fourierTransformCLM ℂ).map_smul c φ)) ξ

theorem BFband_smul {d:ℕ} {ρ:ℝ} {φ:𝓢(DVec d,ℂ)} (hφ:BFBand ρ φ) (c:ℂ) :
    BFBand ρ (c • φ) := by intro ξ hξ; rw [BFfourier_smul,hφ ξ hξ,mul_zero]

theorem BFband_sub {d:ℕ} {ρ:ℝ} {φ ψ:𝓢(DVec d,ℂ)} (hφ:BFBand ρ φ) (hψ:BFBand ρ ψ) :
    BFBand ρ (φ-ψ) := by
  intro ξ hξ
  change (SchwartzMap.fourierTransformCLM ℂ (φ-ψ)) ξ=0
  rw [map_sub]
  change 𝓕 (⇑φ) ξ-𝓕 (⇑ψ) ξ=0
  rw [hφ ξ hξ,hψ ξ hξ,sub_zero]

lemma BFschwartz_sum_apply {d:ℕ} {ι:Type*} (F:Finset ι) (φ:ι→𝓢(DVec d,ℂ)) (x:DVec d) :
    (∑ i ∈ F,φ i) x=∑ i ∈ F,φ i x := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi,SchwartzMap.add_apply,ih]

theorem BFband_sum {d:ℕ} {ρ:ℝ} {ι:Type*} [Fintype ι] (φ:ι→𝓢(DVec d,ℂ)) (hφ:∀ i,BFBand ρ (φ i)) :
    BFBand ρ (∑ i,φ i) := by
  intro ξ hξ
  change (SchwartzMap.fourierTransformCLM ℂ (∑ i,φ i)) ξ=0
  rw [map_sum]
  simp only [BFschwartz_sum_apply]
  apply Finset.sum_eq_zero; intro i hi; exact hφ i ξ hξ

def BFconjSchwartz {d:ℕ} (φ:𝓢(DVec d,ℂ)) : 𝓢(DVec d,ℂ) where
  toFun := fun x=>star (φ x)
  smooth' := Complex.conjLIE.toLinearIsometry.toContinuousLinearMap.contDiff.comp φ.smooth'
  decay' k j := by
    obtain ⟨C,hC⟩ := φ.decay' k j
    refine ⟨C,fun x=>?_⟩
    change ‖x‖^k * ‖iteratedFDeriv ℝ j (Complex.conjLIE ∘ (⇑φ)) x‖≤C
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hC x

lemma BFconjSchwartz_apply {d:ℕ} (φ:𝓢(DVec d,ℂ)) (x:DVec d) : BFconjSchwartz φ x=star (φ x) := rfl

theorem BFband_conj {d:ℕ} {ρ:ℝ} (φ:𝓢(DVec d,ℂ)) (hφ:BFBand ρ φ) :
    BFBand ρ (BFconjSchwartz φ) := by
  intro ξ hξ
  change 𝓕 (fun x=>star (φ x)) ξ=0
  rw [actual_fourier_conj_inverse,BFinverse_neg,hφ _ (by simpa using hξ),star_zero]

theorem BFband_mul {d:ℕ} {r s:ℝ} (φ ψ:𝓢(DVec d,ℂ)) (hφ:BFBand r φ) (hψ:BFBand s ψ) :
    BFBand (r+s) (schwartzMul φ ψ) := by
  intro ξ hξ
  let G := (SchwartzMap.fourierTransformCLE ℂ).symm ψ
  have hG : SchwartzMap.fourierTransformCLE ℂ G=ψ := LinearEquiv.apply_symm_apply _ _
  have hG' : ∀ x, G x=𝓕 (⇑ψ) (-x) := by
    intro x; change ((SchwartzMap.fourierTransformCLE ℂ).symm ψ : DVec d→ℂ) x=_
    rw [SchwartzMap.fourierTransformCLE_symm_apply,BFinverse_neg]
  have hG'' : ∀ x,𝓕 (⇑G) x=ψ x := fun x => congrArg (fun f:𝓢(DVec d,ℂ)=>f x) hG
  have he : (⇑(schwartzMul φ ψ):DVec d→ℂ)=fun x=>φ x*𝓕 (⇑G) x := by
    ext x; rw [schwartzMul_apply,hG'']
  rw [he,←show 𝓕⁻ (fun x=>φ x*𝓕 (⇑G) x) (-ξ)=𝓕 (fun x=>φ x*𝓕 (⇑G) x) ξ by rw [BFinverse_neg,neg_neg],
    inverse_product_fourier]
  apply integral_eq_zero_of_ae
  filter_upwards with ζ
  by_cases h : s < ‖ζ‖
  · rw [hG',hψ _ (by simpa using h),zero_mul]; rfl
  · have hs : ‖ζ‖≤s := le_of_not_gt h
    have hfar : r<‖ζ-(-ξ)‖ := by
      have ht := norm_sub_le (ζ+ξ) ζ
      rw [add_sub_cancel_left] at ht
      simp only [sub_neg_eq_add]
      linarith
    rw [hφ _ hfar,mul_zero]; rfl

def BFcoordinateCLM {d:ℕ} (e:DVec d) : DVec d→L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ e)

def BFcoordinateMul {d:ℕ} (e:DVec d) (φ:𝓢(DVec d,ℂ)) : 𝓢(DVec d,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (BFcoordinateCLM e).hasTemperateGrowth φ

lemma BFcoordinateMul_apply {d:ℕ} (e x:DVec d) (φ:𝓢(DVec d,ℂ)) :
    BFcoordinateMul e φ x = ((inner ℝ e x:ℝ):ℂ)*φ x := by
  change φ x * ((inner ℝ e x:ℝ):ℂ)=_
  ring

theorem BFband_coordinate {d:ℕ} {ρ:ℝ} (φ:𝓢(DVec d,ℂ)) (e:DVec d) (hφ:BFBand ρ φ) :
    BFBand ρ (BFcoordinateMul e φ) := by
  intro ξ hξ
  have hψ : 𝓕 (⇑φ)=ᶠ[𝓝 ξ] (fun _=>0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with z hz
    exact hφ z hz
  have hd : fderiv ℝ (𝓕 (⇑φ)) ξ=0 := by rw [hψ.fderiv_eq]; simp
  have hmoment : Integrable (fun x:DVec d=>‖x‖*‖φ x‖) := by
    simpa using φ.integrable_pow_mul volume 1
  have HM := Real.fderiv_fourierIntegral φ.integrable hmoment
  have hM : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) (⇑φ)) := by
    apply (hmoment.const_mul (2*Real.pi*‖innerSL ℝ (E:=DVec d)‖)).mono'
      φ.continuous.aestronglyMeasurable.fourierSMulRight
    filter_upwards with z
    exact (VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) (⇑φ) z).trans_eq (by ring)
  have hEq := congrArg (fun G:DVec d→DVec d→L[ℝ] ℂ=>G ξ e) HM
  change fderiv ℝ (𝓕 (⇑φ)) ξ e = 𝓕 (VectorFourier.fourierSMulRight (innerSL ℝ) (⇑φ)) ξ e at hEq
  rw [hd,ContinuousLinearMap.zero_apply,Real.fourierIntegral_continuousLinearMap_apply hM] at hEq
  have heq : (fun x=>VectorFourier.fourierSMulRight (innerSL ℝ) (⇑φ) x e)=
    (⇑((-(2*Real.pi*Complex.I)) • BFcoordinateMul e φ):DVec d→ℂ) := by
    funext x
    simp only [VectorFourier.fourierSMulRight_apply,SchwartzMap.smul_apply,
      BFcoordinateMul_apply,real_inner_comm x e,Complex.real_smul,smul_eq_mul]
    rw [show (innerSL ℝ x) e=inner ℝ x e by rfl]
  rw [heq,BFfourier_smul] at hEq
  exact (mul_eq_zero.mp hEq.symm).resolve_left (neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))

theorem BFband_radial_sq {d:ℕ} {ρ:ℝ} (φ:𝓢(DVec d,ℂ)) (hφ:BFBand ρ φ) :
    ∃ Ψ:𝓢(DVec d,ℂ), BFBand ρ Ψ ∧ ∀ x, Ψ x=(‖x‖^2:ℝ)*φ x := by
  let e (i:Fin d) := EuclideanSpace.single i (1:ℝ)
  let ψ (i:Fin d) := BFcoordinateMul (e i) (BFcoordinateMul (e i) φ)
  refine ⟨∑ i,ψ i,BFband_sum ψ (fun i=>BFband_coordinate _ _ (BFband_coordinate _ _ hφ)),?_⟩
  intro x
  simp only [BFschwartz_sum_apply,ψ,BFcoordinateMul_apply,e,EuclideanSpace.inner_single_left,
    Complex.conj_ofReal,one_mul]
  have he : ‖x‖^2=∑ i, (x i)^2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs,sq_abs]
  rw [he,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i hi
  simp only [map_one]; push_cast; ring

end
end R493
