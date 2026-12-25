import R17.GeneralMovingTermBounds
import R17.GeneralCenterAveraging

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}

lemma general_weighted_direction_interval_integrable (k:GeneralDensity d B) {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) (r ε:ℝ) {t:ℝ} (ht:0≤t):
    Integrable (fun z=>f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g
      (c+l • velocity w b ε z) r u) 0 t volume) volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d×ℝ→ℝ:=fun p=>kernelAvgDerivative k g
    (c+p.2 • velocity w b ε p.1) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_kernelAvgDerivative k hg r).comp
      (show Continuous (fun p:X d×ℝ=>c+p.2 • velocity w b ε p.1) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤C*‖u‖:=fun p=>kernelAvgDerivative_bound k hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hf h1 hfm measurable_const hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:X d×ℝ=>f p.1*D p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have H:=hi'.integral_prod_left
  have he : (fun z=>∫ l,f z*D (z,l) ∂μ) =
      fun z=>f z*intervalIntegral (fun l:ℝ=>kernelAvgDerivative k g (c+l • velocity w b ε z) r u) 0 t volume := by
    funext z
    rw [integral_const_mul,intervalIntegral.integral_of_le ht]
  rw [he] at H
  exact H

/-- Actual moving-center derivative expanded over a finite family of
directional terms, paired with their true swept kernels. The geometric
direction representation on the support is the only input, and no
estimate on the original maximal gradient is assumed. -/
theorem general_band_move_swept_decomposition {ι I:Type*} [Fintype ι]
    [Fintype I] [Nonempty I] [DecidableEq I]
    (F:I→GeneralPair d B ρ δ) (idx:I)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) {r ε t:ℝ}
    (hr1:1≤r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    {x b w:X d} (hb:b∈(F idx).L.body) (hρ:0<ρ)
    (hm:generalFiniteBand F g J x=kernelAvg (F idx).κ g (x-r • b) r)
    (u:ι→X d) (A f:ι→X d→ℝ)
    (hrep:∀ z∈ball (0:X d) ρ, velocity w (b-(F idx).L.anchor) ε z=∑ i,A i z • u i)
    (hf:∀i,Integrable (f i) volume) (hfm:∀i,Measurable (f i))
    (hf_eq:∀i z,f i z=normalizedBump ρ z*A i z) :
    (∑ i,∫ y, fderiv ℝ g y (u i)*generalMovingTerm (F idx).κ (f i) (x-r • b) w (b-(F idx).L.anchor) r ε t y ∂volume)≤
      generalFiniteBand F g J (x+t • w)-generalFiniteBand F g J x := by
  let c:=x-r • b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d→ℝ→(X d→L[ℝ]ℝ):=fun z l=>kernelAvgDerivative (F idx).κ g (c+l • velocity w (b-(F idx).L.anchor) ε z) r
  have hband:=general_band_move_bump F hg hS hJ (one_pos.trans_le hr1) hrJ ht he hle idx hb hρ (w:=w) hm
  have hψ:=normalizedBump_properties (d:=d) hρ
  have hFi (i:ι) : Integrable (fun z=>f i z*
      intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) volume :=
    general_weighted_direction_interval_integrable (F idx).κ hg hS (hf i) (hfm i) c w (b-(F idx).L.anchor) (u i) r ε ht
  have hEq : (fun z=>normalizedBump ρ z*intervalIntegral (fun l:ℝ=>D z l (velocity w (b-(F idx).L.anchor) ε z)) 0 t volume)=
      (fun z=>∑ i,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) := by
    funext z
    by_cases hz:normalizedBump ρ z=0
    · simp [hf_eq,hz]
    · have hz' := hψ.2.2.2.2.1 hz
      have hrp := hrep z hz'
      have hI (i:ι):Integrable (fun l:ℝ=>D z l (u i)) μ := by
        have hc : Continuous (fun l:ℝ=>D z l (u i)) :=
          ((continuous_kernelAvgDerivative (F idx).κ hg r).comp (show Continuous
            (fun l:ℝ=>c+l • velocity w (b-(F idx).L.anchor) ε z) by fun_prop)).clm_apply continuous_const
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Set.Ioc_subset_Icc_self
      have hDrep : (fun l:ℝ=>D z l (velocity w (b-(F idx).L.anchor) ε z)) =
          (fun l:ℝ=>∑ i,A i z*D z l (u i)) := by
        funext l
        rw [hrp,map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_smul,smul_eq_mul]
      rw [hDrep,intervalIntegral.integral_of_le ht,integral_finset_sum _ (fun i _=>(hI i).const_mul (A i z)),
        mul_sum]
      simp_rw [integral_const_mul,hf_eq,intervalIntegral.integral_of_le ht,mul_assoc]
      rfl
  have hPair : (∑ i,∫ y, fderiv ℝ g y (u i)*generalMovingTerm (F idx).κ (f i) (x-r • b) w (b-(F idx).L.anchor) r ε t y ∂volume) =
      ∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume := by
    apply sum_congr rfl
    intro i hi
    exact generalMovingTerm_pair (F idx).κ hg hS (hf i) (hfm i) c w (b-(F idx).L.anchor) (u i) hr1 ht
  rw [hPair]
  have hsumSwap := integral_finset_sum (s:=(univ:Finset ι)) (fun i _=>hFi i)
  change (∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume)≤_
  rw [←hsumSwap,←hEq]
  exact hband

end
end R17
