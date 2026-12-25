import R210.ActualAngularPatches
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2800000

def rawBand (s:Spectrum) (j:ℕ):Spectrum:=bandSpectrum s (fun _=>1) continuous_const (by simp) j

lemma angularBand_sum (s:Spectrum) {j:ℕ} (hj:7 ≤ j) (x:Plane):
    (rawBand s j).inverse x=∑ i:Fin 4,
      (bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
        (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j).inverse x:=by
  let A:=fun i:Fin 4=>bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change ↑(bandFn j ξ*1)*s ξ=∑ i:Fin 4,↑(bandFn j ξ*angularPatch i ξ)*s ξ
  rw [←Finset.sum_mul,←Complex.ofReal_sum,←Finset.mul_sum]
  by_cases H:bandFn j ξ=0
  · simp [H]
  · rw [angularPatch_sum ξ (band_norm_lower hj H)]

theorem actual_smooth_disk_high :
    ∃ C:ℝ,0≤C∧∀ (J:ℕ) (s:Spectrum),
      (∫ x,‖∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  have H (i:Fin 4):∃ C:ℝ,0≤C∧∀ J s,(∫ x,‖∑ j∈Finset.Icc 7 J,
      (bandSpectrum s (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) j).inverse x‖^4)≤
        C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=actual_smooth_patch_upper _ (upperPatch_smooth i) (upperPatch_bound i) (upperPatch_support i)
  choose C hC HC using H
  let D:=64*∑ i,C i
  refine ⟨D,mul_nonneg (by norm_num) (sum_nonneg fun i _=>hC i),?_⟩
  intro J s
  let U:=Finset.Icc 7 J
  let P:=fun (i:Fin 4) (j:ℕ)=>bandSpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) j
  have hP:∀ i,(∫ x,‖∑ j∈U,(P i j).inverse x‖^4)≤C i*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
    intro i
    let R:=(rotateIndex i).symm
    have Hi:=HC i J (s.rotate R)
    rw [Spectrum.rotate_fourth] at Hi
    have he:∀ j x,(bandSpectrum (s.rotate R) (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) j).inverse x=(P i j).inverse (R x):=by
      intro j x
      exact band_rotates s (angularPatch i) (angularPatch_smooth i).continuous _ R j x
    simp_rw [he] at Hi
    have HM:=R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x:Plane=>‖∑ j∈U,(P i j).inverse x‖^4)
    change (∫ x,‖∑ j∈U,(P i j).inverse (R x)‖^4)=(∫ x,‖∑ j∈U,(P i j).inverse x‖^4) at HM
    rw [HM] at Hi
    exact Hi
  have he:∀ x,(∑ j∈U,(rawBand s j).inverse x)=∑ i:Fin 4,∑ j∈U,(P i j).inverse x:=by
    intro x
    calc
      _=∑ j∈U,∑ i:Fin 4,(P i j).inverse x:=sum_congr rfl fun j hj=>angularBand_sum s (Finset.mem_Icc.mp hj).1 x
      _=_:=sum_comm
  change (∫ x,‖∑ j∈U,(rawBand s j).inverse x‖^4)≤_
  simp_rw [he]
  have hI (i:Fin 4):MemLp (fun x=>∑ j∈U,(P i j).inverse x) 4 volume:=
    memLp_finset_sum _ (fun j _=>(P i j).inverse_mem4)
  have hTot:MemLp (fun x=>∑ i:Fin 4,∑ j∈U,(P i j).inverse x) 4 volume:=
    memLp_finset_sum _ (fun i _=>hI i)
  have hF (i:Fin 4):Integrable (fun x=>‖∑ j∈U,(P i j).inverse x‖^4):=square_norm_integrable (hI i)
  have H1:(∫ x,‖∑ i:Fin 4,∑ j∈U,(P i j).inverse x‖^4)≤64*∑ i:Fin 4,∫ x,‖∑ j∈U,(P i j).inverse x‖^4:=by
    rw [←integral_finset_sum _ (fun i _=>hF i),←integral_const_mul]
    apply integral_mono (square_norm_integrable hTot) ((integrable_finset_sum _ (fun i _=>hF i)).const_mul 64)
    intro x
    have H:=finite_sum_fourth (univ:Finset (Fin 4)) (fun i=>∑ j∈U,(P i j).inverse x)
    norm_num at H
    exact H
  refine H1.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hP i)) (by norm_num) |>.trans_eq ?_)
  unfold D
  rw [←sum_mul,←sum_mul]
  ring

/-- Actual fourth power scalar multiplier estimate for a fixed genuine
Schwartz symbol, using its true integrable inverse kernel and full L². -/
theorem actual_fixed_smooth_multiplier (a:𝓢(Plane,ℂ)) {K B:ℝ} (hK:0≤K) (hB:0<B)
    (ha:∀ x,‖a x‖≤K) (hL1:(∫ z,‖(spectrumOfSchwartz a).inverse z‖)≤B)
    (s:Spectrum):
    (∫ x,‖(s.apply (spectrumOfSchwartz a).symbol).inverse x‖^4)≤
      32*K^2*B^2*(∫ x,‖s.inverse x‖^4):=by
  let p:=fun (_:Unit) (_:Unit)=>spectrumOfSchwartz a
  have hSpec:∀ ξ,∑ i:Unit,∑ j:Unit,‖p i j ξ‖^2≤K^2:=by
    intro ξ;simp [p,spectrumOfSchwartz];exact pow_le_pow_left₀ (norm_nonneg _) (ha ξ) 2
  have hTop:∀ i:Unit,∀ c:Unit→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=by
    intro i c hc
    have hc1:‖c ()‖≤1:=by simp at hc;nlinarith [norm_nonneg (c ())]
    refine ⟨schwartz_kernel_sum_integrable (fun _=>a) c,?_⟩
    simp [p,norm_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_right hc1 (integral_nonneg fun _=>norm_nonneg _)).trans (by simpa using hL1)
  have H:=actual_mixed_packet_fourth p hK hB hSpec hTop s.inverse s.inverse_continuous.measurable s.inverse_mem2
  have he:∀ x,packetSq (p ()) s.inverse x^4=‖(s.apply (spectrumOfSchwartz a).symbol).inverse x‖^4:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    simp [p,packetConv_spectrum,pow_mul]
    ring
  simp_rw [he] at H
  simp only [Fintype.sum_unique] at H
  rw [lintegral_eq_ofReal_integral_nonneg (square_norm_integrable (s.apply (spectrumOfSchwartz a).symbol).inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun _=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*K^2*B^2)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp H

end
end R210.Actual
