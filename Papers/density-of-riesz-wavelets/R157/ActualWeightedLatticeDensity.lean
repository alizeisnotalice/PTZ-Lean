import R157.WeightedLinearChange
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

lemma weighted_transformed_target_memLp (B:Aut (d+1))(w:X (d+1)→ℝ≥0∞)
    {f:X (d+1)→ℂ}(hf:Measurable f){p:ℝ}(hp:0<p)
    (hL:MemLp f (ENNReal.ofReal p) (volume.withDensity w)):
    MemLp (fun y=>(Real.sqrt (detAbs B):ℂ)⁻¹*f (B⁻¹ y)) (ENNReal.ofReal p)
      (volume.withDensity (fun y=>w (B⁻¹ y))):=by
  let μ:=volume.withDensity (fun y=>w (B⁻¹ y))
  let g:=fun y=>f (B⁻¹ y)
  have hG:Measurable g:=hf.comp B.symm.continuous.measurable
  have h1:=weighted_linear_comp_norm B w hG hp
  have he:g∘B=f:=by funext x;unfold g;rw [Function.comp_apply,←aut_mul_apply,inv_mul_cancel];rfl
  rw [he] at h1
  have hPos:0<ENNReal.ofReal ((detAbs B)⁻¹)^(1/p):=
    ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr (inv_pos.mpr (detAbs_pos _))) (by positivity)
  have hMem:MemLp g (ENNReal.ofReal p) μ:=by
    rw [memLp_iff]
    by_contra! H
    have hTop:eLpNorm g (ENNReal.ofReal p) μ=⊤:=top_le_iff.mp H
    change eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)=_ *eLpNorm g (ENNReal.ofReal p) μ at h1
    rw [hTop,ENNReal.mul_top hPos.ne'] at h1
    exact hL.ne h1
  exact hMem.const_smul ((Real.sqrt (detAbs B):ℂ)⁻¹)

lemma weighted_transformed_target_symmetric (B:Aut (d+1)){f:X (d+1)→ℂ}(hf:ConjugateSymmetric f):
    ConjugateSymmetric (fun y=>(Real.sqrt (detAbs B):ℂ)⁻¹*f (B⁻¹ y)):=by
  intro y
  simp [map_neg,hf, map_mul,map_inv₀,Complex.conj_ofReal,hf _]

/-- Exact countable weighted approximation on an arbitrary full-rank
lattice. Frequency norm convergence is actual eLpNorm for the actual
weighted measures, with compact-annulus support and real case. -/
theorem actual_weighted_lattice_density (A M:Aut (d+1))(hA:Expansive A)
    (f:X (d+1)→ℂ)(hf:Measurable f)(p:ℕ→ℝ)(w:ℕ→X (d+1)→ℝ≥0∞)
    (hp:∀i,1≤p i)(hW:∀i K,IsCompact K→(volume.withDensity (w i)) K<⊤)
    (hL:∀i,MemLp f (ENNReal.ofReal (p i)) (volume.withDensity (w i))):
    ∃u:ℕ→FreqL2 (d+1),
      (∀n,ActualLatticeRieszWavelet A M (u n)∧CompactFourierAnnulus (actualFourier _ (u n)))∧
      (∀i,Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (u n) x-f x)
        (ENNReal.ofReal (p i)) (volume.withDensity (w i))) atTop (𝓝 0))∧
      (ConjugateSymmetric f→∀n,realLp (u n)):=by
  let B:=adjointAut M
  let c:ℝ:=Real.sqrt (detAbs B)
  have hc:0<c:=Real.sqrt_pos.mpr (detAbs_pos _)
  let g:X (d+1)→ℂ:=fun y=>(c:ℂ)⁻¹*f (B⁻¹ y)
  let w0:=fun i y=>w i (B⁻¹ y)
  let A0:=M⁻¹*A*M
  have hMe:Measurable g:=measurable_const.mul (hf.comp B.symm.continuous.measurable)
  have hW0:∀i K,IsCompact K→(volume.withDensity (w0 i)) K<⊤:=
    fun i=>weighted_transformed_locally_finite B (w i) (hW i)
  have hL0:∀i,MemLp g (ENNReal.ofReal (p i)) (volume.withDensity (w0 i)):=
    fun i=>weighted_transformed_target_memLp B (w i) hf (zero_lt_one.trans_le (hp i)) (hL i)
  obtain ⟨v,hV,hCV,hReal⟩:=actual_weighted_countable_standard_real_aware
    A0 (expansive_similarity A M hA) g hMe p w0 hp hW0 hL0
  let u:=fun n=>normalizedLinearAct M⁻¹ (v n)
  have hu:∀n,normalizedLinearAct M (u n)=v n:=by
    intro n
    simpa only [inv_inv] using normalizedLinearAct_inv M⁻¹ (v n)
  have huF:∀n,actualFourier _ (u n)=normalizedLinearAct B (actualFourier _ (v n)):=by
    intro n
    dsimp only [u]
    rw [normalizedLinearAct_fourier,adjointAut_inv,inv_inv]
  refine ⟨u,?_ ,?_ ,?_⟩
  · intro n
    refine ⟨(actual_lattice_riesz_conjugacy A M (u n)).2 ?_,?_⟩
    · rw [hu]
      exact (hV n).1
    · rw [huF]
      exact CompactFourierAnnulus_linear B _ (hV n).2
  · intro i
    let μ:=volume.withDensity (w i)
    let μ0:=volume.withDensity (w0 i)
    let q:=ENNReal.ofReal (p i)
    let K:=ENNReal.ofReal c*(ENNReal.ofReal ((detAbs B)⁻¹)^(1/p i))
    have hKfin:K≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one (zero_le_one.trans (hp i))) ENNReal.ofReal_ne_top)
    have hEq:∀n,eLpNorm (fun x=>actualFourier _ (u n) x-f x) q μ=
        K*eLpNorm (fun y=>actualFourier _ (v n) y-g y) q μ0:=by
      intro n
      let G:=actualFourier _ (v n)
      let G0:=measurableLpRep G
      have hGMe:=measurableLpRep_measurable G
      have hGa:=measurableLpRep_ae G
      have hAe:actualFourier _ (u n)=ᵐ[volume] fun x=>(c:ℂ)*G0 (B x):=by
        rw [huF]
        exact (normalizedLinearAct_ae B G).trans
          (((dilation_quasi B).ae_eq_comp hGa.symm).mono fun x hx=>by
            simp only [Function.comp_apply] at hx
            change (Real.sqrt (detAbs B):ℂ)*G (B x)=(c:ℂ)*G0 (B x)
            rw [hx])
      have hComp:∀x,(c:ℂ)*G0 (B x)-f x=(c:ℂ)*(G0 (B x)-g (B x)):=by
        intro x
        have H:B⁻¹ (B x)=x:=by rw [aut_inv_apply,B.symm_apply_apply]
        have hcC:(c:ℂ)≠0:=by exact_mod_cast hc.ne'
        have hgB:g (B x)=(c:ℂ)⁻¹*f x:=by unfold g;rw [H]
        rw [hgB,mul_sub,←mul_assoc,mul_inv_cancel₀ hcC,one_mul]
      have hAew:(fun x=>actualFourier _ (u n) x-f x)=ᵐ[μ] (fun x=>(c:ℂ)*(G0 (B x)-g (B x))):=
        (withDensity_absolutelyContinuous _ _).ae_le (hAe.mono fun x hx=>by
          change actualFourier _ (u n) x-f x=(c:ℂ)*(G0 (B x)-g (B x))
          rw [hx,hComp])
      rw [eLpNorm_congr_ae hAew]
      change eLpNorm ((c:ℂ)•((G0-g)∘B)) q μ=_
      rw [eLpNorm_const_smul,weighted_linear_comp_norm B (w i) (hGMe.sub hMe) (zero_lt_one.trans_le (hp i))]
      rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg hc.le,mul_assoc]
      have hAew':G0-g=ᵐ[μ0] (fun y=>G y-g y):=
        (withDensity_absolutelyContinuous _ _).ae_le (hGa.mono fun y hy=>by
          change G0 y=G y at hy
          change G0 y-g y=G y-g y
          rw [hy])
      rw [eLpNorm_congr_ae hAew']
    change Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (u n) x-f x) q μ) atTop (𝓝 0)
    simp_rw [hEq]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hCV i) (Or.inr hKfin)
  · intro hfs n
    exact normalizedLinearAct_real _ _ (hReal (weighted_transformed_target_symmetric B hfs) n)
end
end R157
