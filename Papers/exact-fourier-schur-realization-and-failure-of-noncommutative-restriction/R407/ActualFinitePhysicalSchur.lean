import R407.ActualBlockCoefficient
import R407.ActualBlockTraceP
import R407.ActualSimpleSchur
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

def actualHaarField (f:HaarHilbert (actualHaar ρ)) (x:RealMat d) (t s:Γ):ℂ :=
  actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s

include hdis in
/-- Genuine L² field recovery is unique. An almost-everywhere equality of
all orbit matrix coefficients determines the actual physical Haar L² vector,
using the full orbit measure disintegration, not an injected norm axiom. -/
theorem actualHaarField_injective_ae (f g:HaarHilbert (actualHaar ρ))
    (hEq:∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]fun x=>actualHaarField ρ g x t s) :
    f=g := by
  let a:=fun γ=>partialCoefficients d (actualHaarToProduct ρ f) γ
  let b:=fun γ=>partialCoefficients d (actualHaarToProduct ρ g) γ
  have hCoeff(γ:Γ):(a γ:RealMat d→ℂ)=ᵐ[volume] b γ := by
    let F:RealMat d→ℝ≥0∞:=fun x=>‖a γ x-b γ x‖ₑ^2
    have hFm:Measurable F:=(((Lp.stronglyMeasurable (a γ)).measurable.sub
      (Lp.stronglyMeasurable (b γ)).measurable).enorm.pow_const 2)
    have hZero(t:Γ):∀ᵐ x ∂volume.restrict D,F (realDualAct ρ t x)=0 := by
      filter_upwards [hEq t (γ⁻¹*t)] with x hx
      have hLabel:t*(γ⁻¹*t)⁻¹=γ:=by group
      change a (t*(γ⁻¹*t)⁻¹) (realDualAct ρ t x)=b (t*(γ⁻¹*t)⁻¹) (realDualAct ρ t x) at hx
      rw [hLabel] at hx
      simp [F,hx]
    have he:∫⁻ x,F x∂volume=0 := by
      rw [hdis F hFm]
      have hsum:(fun x=>∑'t:Γ,F (realDualAct ρ t x))=ᵐ[volume.restrict D]0 := by
        filter_upwards [ae_all_iff.mpr hZero] with x hx
        simp_rw [hx,tsum_zero]
        rfl
      rw [lintegral_congr_ae hsum];simp
    filter_upwards [(lintegral_eq_zero_iff hFm).mp he] with x hx
    change ‖a γ x-b γ x‖ₑ^2=0 at hx
    have hz:‖a γ x-b γ x‖ₑ=0:=by simpa only [pow_eq_zero_iff (by norm_num:2≠0)] using hx
    exact sub_eq_zero.mp (enorm_eq_zero.mp hz)
  have hp:(fun z:RealMat d×Γ=>a z.2 z.1)=ᵐ[volume.prod Measure.count]fun z=>b z.2 z.1 :=
    (counted_ae_eq volume
      (measurable_from_prod_countable (fun γ=>(Lp.stronglyMeasurable (a γ)).measurable))
      (measurable_from_prod_countable (fun γ=>(Lp.stronglyMeasurable (b γ)).measurable))).mpr hCoeff
  apply (actualGroupPartialFourier ρ).injective
  apply Lp.ext
  exact (actualGroupPartialFourier_ae ρ f).trans (hp.trans (actualGroupPartialFourier_ae ρ g).symm)

variable {I:Type*} [Fintype I] (ι:I↪Γ) (E:Set (RealMat d)) (hE:MeasurableSet E)
def blockSchur (m:Γ→ℂ) (A:Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j=>m (ι i*(ι j)⁻¹)*A i j

lemma finiteBlockField_schur (m:Γ→ℂ) (A:Matrix I I ℂ) (x:RealMat d) (t s:Γ) :
    finiteBlockField E ι (blockSchur ι m A) x t s=m (t*s⁻¹)*finiteBlockField E ι A x t s := by
  unfold finiteBlockField
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:x∈E∧t=ι i∧s=ι j
  · simp [blockSchur,h,h.2.1,h.2.2]
  · simp [h]

variable (e:D×Γ≃ᵐnonsingular d)
variable (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)

include hD hE he hdis in
/-- Every finite spatial test matrix has a genuine Haar L² convolution
coefficient vector; its actual physical multiplication by m(g) is the
genuine Haar L² vector for the Schur product, not a merely formal
identification of two matrices. -/
theorem actual_finite_physical_Schur (m:Γ→ℂ) {C:ℝ}(hm:∀γ,‖m γ‖≤C)
    (A:Matrix I I ℂ)(hED:E⊆D)(hEf:volume E<∞) :
    ∃ f:HaarHilbert (actualHaar ρ),
      (∀t s:Γ,(fun x=>actualHaarField ρ f x t s)=ᵐ[volume.restrict D]
        fun x=>finiteBlockField E ι A x t s) ∧
      (∀t s:Γ,(fun x=>actualHaarField ρ (haarLabelMul ρ m hm f) x t s)=ᵐ[volume.restrict D]
        fun x=>finiteBlockField E ι (blockSchur ι m A) x t s) := by
  obtain ⟨f,hf,_⟩:=finiteBlock_true_Haar_witness ρ D hD E hE ι e he hdis A hED hEf
  refine ⟨f,hf,fun t s=>?_⟩
  have h:=ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D))
    (actual_L2_Schur_intertwine ρ m hm f t s)
  filter_upwards [h,hf t s] with x h1 h2
  change actualHaarField ρ (haarLabelMul ρ m hm f) x t s=
      m (t*s⁻¹)*actualHaarField ρ f x t s at h1
  change actualHaarField ρ f x t s=finiteBlockField E ι A x t s at h2
  rw [h1,h2]
  exact (finiteBlockField_schur (Γ:=Γ) (E:=E) (ι:=ι) m A x t s).symm

end
end R407
