import R369.ActualSeries
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

lemma unit_normalization [Nontrivial E] (x:E):∃ y:E,‖y‖=1 ∧ (‖x‖:𝕜) • y=x:=by
  by_cases hx:x=0
  · obtain ⟨z,hz⟩:=exists_ne (0:E)
    let y:=(‖z‖:𝕜)⁻¹ • z
    refine ⟨y,?_,by simp [hx]⟩
    unfold y;rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let y:=(‖x‖:𝕜)⁻¹ • x
  refine ⟨y,?_,?_⟩
  · unfold y;rw [norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · unfold y;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx),one_smul]

def originalBessel (f:ℕ→E):ℝ≥0∞:=
  ⨆ x:sphere (0:E) 1,∑' n,ENNReal.ofReal (‖inner 𝕜 (f n) x.1‖^2)

def originalC (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):ℝ≥0∞:=
  ⨆ x:sphere (0:E) 1,⨆ y:sphere (0:F) 1,
    ∑' i,ENNReal.ofReal (‖m i‖*‖inner 𝕜 (ψ i) x.1‖*‖inner 𝕜 (φ i) y.1‖)

theorem seriesBessel_eq_original [Nontrivial E] (f:ℕ→E):
    seriesBessel (𝕜:=𝕜) f=originalBessel (𝕜:=𝕜) f:=by
  apply le_antisymm
  · apply iSup_le;intro s
    by_cases hTop:originalBessel (𝕜:=𝕜) f=⊤
    · rw [hTop];exact le_top
    rw [←ENNReal.ofReal_toReal hTop]
    apply ENNReal.ofReal_le_ofReal
    apply besselBound_le
    intro x hx
    obtain ⟨y,hy,hxy⟩:=unit_normalization (𝕜:=𝕜) x
    have hY:ENNReal.ofReal (besselSum (𝕜:=𝕜) (fun i:↥s=>f i.1) y)≤originalBessel (𝕜:=𝕜) f:=by
      unfold originalBessel besselSum momentVector
      have hE:(∑ i:↥s,‖inner 𝕜 (f i.1) y‖^2)=∑ i∈s,‖inner 𝕜 (f i) y‖^2:=by rw [Finset.univ_eq_attach];exact sum_attach s (fun i=>‖inner 𝕜 (f i) y‖^2)
      rw [hE,ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
      exact (ENNReal.sum_le_tsum s).trans (le_iSup (fun y:sphere (0:E) 1=>∑' i,ENNReal.ofReal (‖inner 𝕜 (f i) y.1‖^2)) ⟨y,by rw [mem_sphere,dist_zero_right,hy]⟩)
    have hY':besselSum (𝕜:=𝕜) (fun i:↥s=>f i.1) y≤(originalBessel (𝕜:=𝕜) f).toReal:=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by rwa [ENNReal.ofReal_toReal hTop])
    apply le_trans _ hY'
    conv_lhs => rw [←hxy]
    unfold besselSum momentVector
    simp_rw [inner_smul_right,norm_mul,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),mul_pow,←mul_sum]
    exact mul_le_of_le_one_left (sum_nonneg (fun _ _=>sq_nonneg _)) (pow_le_one₀ (norm_nonneg _) hx)
  · apply iSup_le;intro x
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le;intro s
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
    have he:(∑ i∈s,‖inner 𝕜 (f i) x.1‖^2)=besselSum (𝕜:=𝕜) (fun i:↥s=>f i.1) x.1:=by
      unfold besselSum momentVector
      rw [Finset.univ_eq_attach]
      exact (sum_attach s (fun i=>‖inner 𝕜 (f i) x.1‖^2)).symm
    rw [he]
    have hx:‖x.1‖≤1:=by rw [←dist_zero_right,mem_sphere.mp x.2]
    have H:=besselSum_le_bound (𝕜:=𝕜) (fun i:↥s=>f i.1) hx
    exact (ENNReal.ofReal_le_ofReal H).trans (le_iSup (fun s:Finset ℕ=>ENNReal.ofReal (besselBound (𝕜:=𝕜) (fun i:↥s=>f i.1))) s)

theorem seriesC_eq_original [Nontrivial E] [Nontrivial F] (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):
    seriesC m ψ φ=originalC m ψ φ:=by
  apply le_antisymm
  · apply iSup_le;intro s
    by_cases hTop:originalC m ψ φ=⊤
    · rw [hTop];exact le_top
    rw [←ENNReal.ofReal_toReal hTop]
    apply ENNReal.ofReal_le_ofReal
    apply uncondNorm_le
    intro x y hx hy
    obtain ⟨x',hx',hxx⟩:=unit_normalization (𝕜:=𝕜) x
    obtain ⟨y',hy',hyy⟩:=unit_normalization (𝕜:=𝕜) y
    have hU:ENNReal.ofReal (uncondSum (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x' y')≤originalC m ψ φ:=by
      unfold uncondSum originalC
      have hE:(∑ i:↥s,‖m i.1‖*‖inner 𝕜 (ψ i.1) x'‖*‖inner 𝕜 (φ i.1) y'‖)=
        ∑ i∈s,‖m i‖*‖inner 𝕜 (ψ i) x'‖*‖inner 𝕜 (φ i) y'‖:=by rw [Finset.univ_eq_attach];exact sum_attach s (fun i=>‖m i‖*‖inner 𝕜 (ψ i) x'‖*‖inner 𝕜 (φ i) y'‖)
      rw [hE,ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity)]
      exact (ENNReal.sum_le_tsum s).trans ((le_iSup (fun y:sphere (0:F) 1=>∑' i,ENNReal.ofReal (‖m i‖*‖inner 𝕜 (ψ i) x'‖*‖inner 𝕜 (φ i) y.1‖)) ⟨y',by rw [mem_sphere,dist_zero_right,hy']⟩).trans
        (le_iSup (fun x:sphere (0:E) 1=>⨆ y:sphere (0:F) 1,∑' i,ENNReal.ofReal (‖m i‖*‖inner 𝕜 (ψ i) x.1‖*‖inner 𝕜 (φ i) y.1‖)) ⟨x',by rw [mem_sphere,dist_zero_right,hx']⟩))
    have hU':uncondSum (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x' y'≤(originalC m ψ φ).toReal:=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (by rwa [ENNReal.ofReal_toReal hTop])
    apply le_trans _ hU'
    rw [←hxx,←hyy,uncondSum_hom,RCLike.norm_ofReal,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_left (uncondSum_nonneg _ _ _ _ _) (mul_le_one₀ hx (norm_nonneg _) hy)
  · apply iSup_le;intro x;apply iSup_le;intro y
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le;intro s
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity)]
    have hx:‖x.1‖≤1:=(by rw [←dist_zero_right,mem_sphere.mp x.2])
    have hy:‖y.1‖≤1:=(by rw [←dist_zero_right,mem_sphere.mp y.2])
    have H:=uncondSum_le_norm (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) hx hy
    have he:(∑ i∈s,‖m i‖*‖inner 𝕜 (ψ i) x.1‖*‖inner 𝕜 (φ i) y.1‖)=
      uncondSum (fun i:↥s=>m i.1) (fun i=>ψ i.1) (fun i=>φ i.1) x.1 y.1:=(sum_attach s _).symm
    rw [he]
    exact (ENNReal.ofReal_le_ofReal H).trans (series_finiteC_le m ψ φ s)

end
end R369.Actual
