import R210.ActualPairExpansion
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

def zeroSpectrum:Spectrum:=⟨fun _=>0,measurable_const,integrable_zero Plane ℂ volume,⟨0,by simp⟩⟩
lemma zeroSpectrum_inverse:zeroSpectrum.inverse=0:=by ext x;unfold Spectrum.inverse zeroSpectrum;rw [Real.fourierIntegralInv_eq'];simp

def classProduct {I K M:Type*} (q:M→I→K) (classify:K→K→M) (fine:M→I→Spectrum)
    (m:M) (ij:I×I):Spectrum:=
  if classify (q m ij.1) (q m ij.2)=m then (fine m ij.1).product (fine m ij.2) else zeroSpectrum

/-- Actual four-power annular receiver. A genuine scale-dependent refinement
of the coarse spectra, a genuine bounded product-frequency overlap, and
bounded neighboring blocks imply the fine-group fourth-power sum.
No Fourier/interpolation conclusion is a premise. -/
theorem actual_annular_receiver {I K M G:Type*} [Fintype I] [Fintype K] [Fintype M] [Fintype G]
    (q:M→I→K) (classify:K→K→M) (group:M→I→G)
    (near:G→G→Prop) [DecidableRel near]
    (hSym:∀ k l,near k l↔near l k) {R B:ℝ} (hR:0≤R) (hB:0≤B)
    (hNear:∀ k,((univ.filter (near k)).card:ℝ)≤B)
    (coarse:K→Spectrum) (fine:M→I→Spectrum)
    (hRef:∀ m k x,∑ i∈univ.filter (fun i=>q m i=k),(fine m i).inverse x=(coarse k).inverse x)
    (hSupport:∀ ξ,((univ.filter fun p:M×(I×I)=>classProduct q classify fine p.1 p.2 ξ≠0).card:ℝ)≤R)
    (hBlock:∀ m i j,classify (q m i) (q m j)=m→near (group m i) (group m j)):
    (∫ x,‖∑ k,(coarse k).inverse x‖^4)≤R*B*(∑ m,∑ k,
      ∫ x,(blockMass (group m) (fun i=>‖(fine m i).inverse x‖^2) k)^2):=by
  let P:M×(I×I)→Spectrum:=fun p=>classProduct q classify fine p.1 p.2
  have hProd:∀ x,(sumSpectrum P).inverse x=(∑ k,(coarse k).inverse x)^2:=by
    intro x
    rw [sumSpectrum_inverse,Fintype.sum_prod_type]
    have H:=partitioned_pair_expansion q classify (fun k=>(coarse k).inverse x) (fun m i=>(fine m i).inverse x) (fun m k=>hRef m k x)
    convert H using 1
    apply sum_congr rfl;intro m hm
    apply sum_congr rfl;intro ij hij
    unfold P classProduct
    split_ifs <;> simp [Spectrum.inverse_product,zeroSpectrum_inverse]
  have H:=finite_spectral_sum_cs P R hSupport
  simp_rw [hProd,norm_pow,←pow_mul] at H
  norm_num only [Nat.reduceMul] at H
  refine H.trans ?_
  rw [Fintype.sum_prod_type]
  have H1:∑ m,∑ ij:I×I,∫ x,‖(P (m,ij)).inverse x‖^2≤
      B*(∑ m,∑ k,∫ x,(blockMass (group m) (fun i=>‖(fine m i).inverse x‖^2) k)^2):=by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [←integral_finset_sum]
    · have hGroup (k:G):MemLp (fun x=>blockMass (group m) (fun i=>‖(fine m i).inverse x‖^2) k) 2 volume:=by
        unfold blockMass
        exact memLp_finset_sum _ (fun i _=>mem2_normsq (fine m i).inverse_mem4)
      have hGint (k:G):Integrable (fun x=>(blockMass (group m) (fun i=>‖(fine m i).inverse x‖^2) k)^2):=by
        simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm (hGroup k).aestronglyMeasurable).mp (hGroup k)
      rw [←integral_finset_sum _ (fun k _=>hGint k),←integral_const_mul]
      apply integral_mono (integrable_finset_sum _ (fun ij _=>(memLp_two_iff_integrable_sq_norm (P (m,ij)).inverse_mem2.aestronglyMeasurable).mp (P (m,ij)).inverse_mem2))
        ((integrable_finset_sum _ (fun k _=>hGint k)).const_mul B)
      intro x
      let a:=fun i=>‖(fine m i).inverse x‖^2
      change (∑ ij:I×I,‖(P (m,ij)).inverse x‖^2)≤B*∑ k,blockMass (group m) a k^2
      refine (sum_le_sum (fun ij _=>?_)).trans (finite_block_pair_sum (group m) a (fun i=>sq_nonneg _) near hSym hNear)
      unfold P classProduct
      by_cases HC:classify (q m ij.1) (q m ij.2)=m
      · rw [if_pos HC,if_pos (hBlock m ij.1 ij.2 HC),Spectrum.inverse_product,norm_mul,mul_pow]
      · rw [if_neg HC,zeroSpectrum_inverse,Pi.zero_apply,norm_zero,zero_pow (by norm_num)]
        split_ifs <;> positivity
    · intro ij hij
      exact (memLp_two_iff_integrable_sq_norm (P (m,ij)).inverse_mem2.aestronglyMeasurable).mp (P (m,ij)).inverse_mem2
  exact (mul_le_mul_of_nonneg_left H1 hR).trans_eq (by ring)

end
end R210.Actual
