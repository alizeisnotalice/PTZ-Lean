import R157.WeightedBudgetHelpers
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

/-- A single approximant handles any prescribed finite block of actual
weighted Fourier seminorms. This is the principal receiver for Thm4.2. -/
theorem actual_weighted_finite_standard_real_aware {ι:Type*}(I:Finset ι)
    (A:Aut (d+1))(hA:Expansive A)(f:X (d+1)→ℂ)(hf:Measurable f)
    (p:ι→ℝ)(w:ι→X (d+1)→ℝ≥0∞)
    (hp:∀i∈I,1≤p i)
    (hW:∀i∈I,∀K:Set (X (d+1)),IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i∈I,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i)))
    {ε:ℝ}(hε:0<ε):
    ∃u:FreqL2 (d+1),ActualRieszWavelet A u∧CompactFourierAnnulus (actualFourier _ u)∧
      (∀i∈I,eLpNorm (fun x=>actualFourier _ u x-f x) (ENNReal.ofReal (p i))
        (volume.withDensity (w i))<ENNReal.ofReal ε)∧
      (ConjugateSymmetric f→ realLp u):=by
  let μ:=fun i=>volume.withDensity (w i)
  let P:=fun i=>ENNReal.ofReal (p i)
  let e:=ENNReal.ofReal (ε/3)
  have he:0<e:=ENNReal.ofReal_pos.mpr (by positivity)
  have hT:∀ᶠ n:ℕ in atTop,∀i∈I,eLpNorm (fun x=>f x-boundedFreqTrunc f n x) (P i) (μ i)<e:=by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (weighted_trunc_tendsto (μ i) (withDensity_absolutelyContinuous _ _) hf
      (zero_lt_one.trans_le (hp _ hi)) (hL _ hi)).eventually (gt_mem_nhds he)
  obtain ⟨n,hn⟩:=hT.exists
  let f0:=boundedFreqTrunc f n
  let K:=truncAnnulus d n
  let M:ℝ:=(n:ℝ)+1
  have hM:0<M:=by unfold M;positivity
  have hC:IsCompact K:=truncAnnulus_compact d n
  have hMe0:Measurable f0:=boundedFreqTrunc_measurable hf n
  have hKB:∀x∈K,M⁻¹≤‖x‖∧‖x‖≤M:=fun x hx=>hx
  have hB:∀x,‖f0 x‖≤M:=boundedFreqTrunc_bound f n
  have hS:∀x∉K,f0 x=0:=fun x hx=>boundedFreqTrunc_support f n hx
  have hMem:=bounded_compact_memL2 hMe0 hC hM.le hB hS
  obtain ⟨D,hD⟩:=spatial_expansive_adjoint_data A hA
  obtain ⟨S,hEsc,hE⟩:=actual_weighted_tile_budget I D f0 hMe0 hC hM
    (fun x hx=>(hKB x hx).2) hB hS p w
    (fun i hi=>zero_lt_one.trans_le (hp i hi)) (fun i hi=>hW i hi K hC) he
  obtain ⟨δ,hδ,hRef⟩:=actual_weighted_reference_budget I S p w
    (fun i hi=>zero_lt_one.trans_le (hp i hi)) hW he
  obtain ⟨Q,hQ,hQK,hQM⟩:=cutWaveletData_exists D S hMe0 hC.measurableSet hM hM.le
    (fun x hx=>(hKB x hx).2) hB hS hEsc
  have hEdit:=editFrequency_memLp S hMem
  have hQL:MemLp Q.h 2 volume:=hQ.symm ▸ hEdit
  let G:=hEdit.toLp (editFrequency S f0)+(δ:ℂ)•waveletReferenceL2 S
  have hG:ActualFourierRieszWavelet D.B G:=by
    have H:=actual_cut_wavelet_riesz Q hQL hδ
    have hEq:hQL.toLp Q.h=hEdit.toLp (editFrequency S f0):=by
      apply Lp.ext
      have hAe:Q.h=ᵐ[(volume:Measure (X (d+1)))] editFrequency S f0:=
        Filter.Eventually.of_forall (fun x=>congrFun hQ x)
      exact hQL.coeFn_toLp.trans (hAe.trans hEdit.coeFn_toLp.symm)
    rw [hEq] at H
    exact H
  let u:FreqL2 (d+1):=(actualFourier _).symm G
  have huF:actualFourier _ u=G:=(actualFourier _).apply_symm_apply _
  refine ⟨u,?_ ,?_ ,?_ ,?_⟩
  · apply (spatial_fourier_riesz_equiv A u).mpr
    rw [huF,←hD]
    exact hG
  · rw [huF]
    exact edited_plus_reference_annulus D S f0 hMe0 (inv_pos.mpr hM) hM.le hδ hB hKB hS hMem
  · intro i hi
    rw [huF]
    have hAe:G=ᵐ[volume] fun x=>editFrequency S f0 x+(δ:ℂ)*waveletReference S x:=
      (Lp.coeFn_add _ _).trans (hEdit.coeFn_toLp.add
        ((Lp.coeFn_smul _ _).trans ((waveletReference_memLp S).coeFn_toLp.const_smul _)))
    have hAew:(fun x=>G x-f x)=ᵐ[μ i] fun x=>editFrequency S f0 x+(δ:ℂ)*waveletReference S x-f x:=
      (withDensity_absolutelyContinuous _ _).ae_le (hAe.mono fun x h=>by
        change G x-f x=editFrequency S f0 x+(δ:ℂ)*waveletReference S x-f x
        rw [h])
    rw [eLpNorm_congr_ae hAew]
    have hP:1≤P i:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (hp i hi)
    exact weighted_three_error hP f f0 (editFrequency S f0) (waveletReference S) δ hε
      (hn i hi) (hE i hi) (hRef i hi)


  · intro hFsym
    have hF0S:ConjugateSymmetric f0:=boundedFreqTrunc_symmetric hFsym n
    let H:X (d+1)→ℂ:=fun x=>editFrequency S f0 x+(δ:ℂ)*waveletReference S x
    have hHS:ConjugateSymmetric H:=by
      intro x
      simp only [H,editFrequency_symmetric S hF0S x,waveletReference_symmetric S x,map_add,map_mul,Complex.conj_ofReal]
    have hAe:G=ᵐ[volume] H:=
      (Lp.coeFn_add _ _).trans (hEdit.coeFn_toLp.add
        ((Lp.coeFn_smul _ _).trans ((waveletReference_memLp S).coeFn_toLp.const_smul _)))
    have hAeN: (fun x=>G (-x))=ᵐ[volume] (fun x=>H (-x)):=
      (Measure.measurePreserving_neg (volume:Measure (X (d+1)))).quasiMeasurePreserving.ae_eq_comp hAe
    apply (actualFourier_real_iff u).2
    rw [huF,symmetricLp_iff_ae]
    filter_upwards [hAe,hAeN] with x hx hxn
    rw [hx,hxn,hHS x,Complex.conj_conj]

theorem actual_weighted_finite_standard {ι:Type*}(I:Finset ι)
    (A:Aut (d+1))(hA:Expansive A)(f:X (d+1)→ℂ)(hf:Measurable f)
    (p:ι→ℝ)(w:ι→X (d+1)→ℝ≥0∞)
    (hp:∀i∈I,1≤p i)
    (hW:∀i∈I,∀K:Set (X (d+1)),IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i∈I,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i)))
    {ε:ℝ}(hε:0<ε):
    ∃u:FreqL2 (d+1),ActualRieszWavelet A u∧CompactFourierAnnulus (actualFourier _ u)∧
      ∀i∈I,eLpNorm (fun x=>actualFourier _ u x-f x) (ENNReal.ofReal (p i))
        (volume.withDensity (w i))<ENNReal.ofReal ε:=by
  obtain ⟨u,h1,h2,h3,_⟩:=actual_weighted_finite_standard_real_aware I A hA f hf p w hp hW hL hε
  exact ⟨u,h1,h2,h3⟩

/-- Actual countable simultaneous approximation by the diagonal
first-N weighted finite receiver. -/
theorem actual_weighted_countable_standard_real_aware (A:Aut (d+1))(hA:Expansive A)
    (f:X (d+1)→ℂ)(hf:Measurable f)(p:ℕ→ℝ)(w:ℕ→X (d+1)→ℝ≥0∞)
    (hp:∀i,1≤p i)(hW:∀i K,IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i))):
    ∃u:ℕ→FreqL2 (d+1),(∀n,ActualRieszWavelet A (u n)∧CompactFourierAnnulus (actualFourier _ (u n)))∧
      (∀i,Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (u n) x-f x)
        (ENNReal.ofReal (p i)) (volume.withDensity (w i))) atTop (𝓝 0))∧
      (ConjugateSymmetric f→∀n,realLp (u n)):=by
  have H:∀n:ℕ,∃u:FreqL2 (d+1),ActualRieszWavelet A u∧CompactFourierAnnulus (actualFourier _ u)∧
      (∀i∈Finset.range (n+1),eLpNorm (fun x=>actualFourier _ u x-f x) (ENNReal.ofReal (p i))
        (volume.withDensity (w i))<ENNReal.ofReal (((n:ℝ)+1)⁻¹))∧
      (ConjugateSymmetric f→ realLp u):=fun n=>actual_weighted_finite_standard_real_aware
      (Finset.range (n+1)) A hA f hf p w (fun i _=>hp i) (fun i _=>hW i) (fun i _=>hL i) (by positivity)
  choose u hu using H
  refine ⟨u,fun n=>⟨(hu n).1,(hu n).2.1⟩,?_ ,fun hf n=>(hu n).2.2.2 hf⟩
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds positive_inverse_nat_ofReal_limit
  · exact Eventually.of_forall (fun _=>zero_le)
  · filter_upwards [eventually_ge_atTop i] with n hn
    exact ((hu n).2.2.1 i (Finset.mem_range.mpr (by omega))).le
end
end R157
