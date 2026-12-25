import R407.ActualOrbitRegular
import R407.ActualL1FourierUniqueness
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ}

abbrev FreqH (d:ℕ) (Γ:Type*) [MeasurableSpace Γ] := ProductL2 (I:=Γ) (volume:Measure (RealMat d))

def freqDiagonal (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    FreqH d Γ→L[ℂ]FreqH d Γ :=
  boundedMulOp (b ∘ Prod.fst) (hb.comp measurable_fst) (fun p=>hC p.1)

lemma freqDiagonal_ae (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f:FreqH d Γ) :
    (freqDiagonal b hb hC f:RealMat d×Γ→ℂ)=ᵐ[volume.prod Measure.count] fun p=>b p.1*f p :=
  boundedMulOp_ae _ _ _ f

def freqCharOp (v:RealMat d) : FreqH d Γ→L[ℂ]FreqH d Γ :=
  freqDiagonal (matChar v) (matChar_cont v).measurable (fun x=>(matChar_norm v x).le)

lemma freqPairing_integrable (f g:FreqH d Γ) :
    Integrable (fun p:RealMat d×Γ=>star (g p)*f p) (volume.prod Measure.count) := by
  simpa only [RCLike.inner_apply,starRingEnd_apply,mul_comm] using (L2.integrable_inner (𝕜:=ℂ) g f)

lemma freqDiagonal_inner (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f g:FreqH d Γ) :
    ⟪g,freqDiagonal b hb hC f⟫_ℂ = ∫ p:RealMat d×Γ,b p.1*(star (g p)*f p) ∂volume.prod Measure.count := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [freqDiagonal_ae b hb hC f] with p hp
  rw [RCLike.inner_apply,hp,starRingEnd_apply]
  ring

lemma weightedPairing_integrable (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f g:FreqH d Γ) :
    Integrable (fun p:RealMat d×Γ=>b p.1*(star (g p)*f p)) (volume.prod Measure.count) := by
  apply ((freqPairing_integrable f g).norm.const_mul C).mono'
    (((hb.comp measurable_fst).mul ((continuous_star.measurable.comp (Lp.stronglyMeasurable g).measurable).mul
       (Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable)
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg _)

def commutationDensity (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) (p:RealMat d×Γ) : ℂ :=
  star (g p)*(T f p)-star ((ContinuousLinearMap.adjoint T g) p)*f p

def marginalDensity (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) (ξ:RealMat d) : ℂ :=
  ∫ η:Γ,commutationDensity T f g (ξ,η) ∂Measure.count

lemma marginalDensity_integrable (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) :
    Integrable (marginalDensity T f g) := by
  have h:Integrable (commutationDensity T f g) (volume.prod Measure.count) :=
    (freqPairing_integrable (T f) g).sub (freqPairing_integrable f (ContinuousLinearMap.adjoint T g))
  exact h.integral_prod_left

lemma actual_commutation_pairing (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ)
    (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    ⟪g,freqDiagonal b hb hC (T f)⟫_ℂ-⟪g,T (freqDiagonal b hb hC f)⟫_ℂ=
    ∫ ξ,b ξ*marginalDensity T f g ξ := by
  rw [←ContinuousLinearMap.adjoint_inner_left T, freqDiagonal_inner,freqDiagonal_inner]
  rw [←integral_sub (weightedPairing_integrable b hb hC (T f) g)
    (weightedPairing_integrable b hb hC f (ContinuousLinearMap.adjoint T g))]
  have he : (fun x:RealMat d×Γ=>b x.1*(star (g x)*T f x)-b x.1*(star (ContinuousLinearMap.adjoint T g x)*f x)) =
      fun x=>b x.1*commutationDensity T f g x := by
    funext x; unfold commutationDensity; ring
  rw [he]
  have hI : Integrable (fun x:RealMat d×Γ=>b x.1*commutationDensity T f g x) (volume.prod Measure.count) := by
    rw [←he]
    exact (weightedPairing_integrable b hb hC (T f) g).sub
      (weightedPairing_integrable b hb hC f (ContinuousLinearMap.adjoint T g))
  rw [integral_prod _ hI]
  simp only [marginalDensity,integral_const_mul]

/-- All actual bounded measurable multiplication operators belong to the
double commutant of the true Euclidean characters, even with arbitrary
countably many Hilbert multiplicity labels. No generated-algebra density
or Stone-Weierstrass premise is left as a theorem-shaped assumption. -/
theorem characters_generate_diagonals
    (T:FreqH d Γ→L[ℂ]FreqH d Γ)
    (hT:∀v:RealMat d,T.comp (freqCharOp v)=(freqCharOp v).comp T)
    (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    T.comp (freqDiagonal b hb hC)=(freqDiagonal b hb hC).comp T := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  have hzero:∀v:RealMat d,matFourierIntegral (marginalDensity T f g) v=0 := by
    intro v
    have h := congrArg (fun A:FreqH d Γ→L[ℂ]FreqH d Γ=>A f) (hT v)
    change T (freqCharOp v f)=freqCharOp v (T f) at h
    have hI:=actual_commutation_pairing T f g (matChar v) (matChar_cont v).measurable (fun x=>(matChar_norm v x).le)
    change ⟪g,freqCharOp v (T f)⟫_ℂ-⟪g,T (freqCharOp v f)⟫_ℂ=
      ∫ ξ,matChar v ξ*marginalDensity T f g ξ at hI
    rw [h,sub_self] at hI
    unfold matFourierIntegral
    simp_rw [matPairing_comm _ v]
    exact hI.symm
  have hz:=actual_matrix_L1_fourier_zero (marginalDensity_integrable T f g) hzero
  have hI : ∫ ξ,b ξ*marginalDensity T f g ξ=0 := by
    calc _=(∫ξ,(0:ℂ)):=integral_congr_ae (hz.mono fun x hx=>by simpa [hx])
      _=0:=integral_zero _ _
  have h:=actual_commutation_pairing T f g b hb hC
  rw [hI] at h
  exact (sub_eq_zero.mp h).symm

end
end R407
