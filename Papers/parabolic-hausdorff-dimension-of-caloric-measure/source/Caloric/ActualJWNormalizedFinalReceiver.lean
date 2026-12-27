import Caloric.ActualJWGridLocalGlobal
import Caloric.ActualJWInfinityEnergyScaling
import Caloric.ActualAnalyticGapPair

/-! Reduction of the literal n=1,2 original elliptic comparison to
the normalized compact Jones--Wolff local proof. The normalization
uses genuine actual affinity of the full harmonic law, not an
unproved conformal or equilibrium identification. The named
normalized estimate remains explicitly an input here until the
finite stopping and Green entropy are proved. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
set_option maxHeartbeats 1400000

def JWNormalizedInfinityDimension : Prop :=
  ∀K:Set ℂ,IsCompact K→K⊆closedBall 0 (1/4)→
    (∃r>0,ball (0:ℂ) r⊆K)→
      ∃A:Set ℂ,MeasurableSet A∧jwInfinityChartLaw K Aᶜ=0∧dimH A≤1

theorem jw_infinity_dim_one_of_normalized (hJW:JWNormalizedInfinityDimension)
    {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)(hInner:ball (0:ℂ) r⊆K):
    ∃A:Set ℂ,MeasurableSet A∧jwInfinityChartLaw K Aᶜ=0∧dimH A≤1:=by
  obtain ⟨R,hR,hKR⟩:=hK.isBounded.exists_pos_norm_lt
  let d:=4*R+1
  have hd:0<d:=by dsimp [d];positivity
  let A:=jwAffineHomeomorph d (0:ℂ) hd.ne'
  let L:=A.symm '' K
  have hL:IsCompact L:=hK.image A.symm.continuous
  have hEq:L=(fun z:ℂ=>d•z) ⁻¹' K:=by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have h:=A.apply_symm_apply w
      change d•A.symm w+0=w at h
      change d•A.symm w∈K
      rw [show d•A.symm w=w by simpa only [add_zero] using h]
      exact hw
    · intro hz
      have hz':A z∈K:=by
        change d•z∈K at hz
        change d•z+0∈K
        simpa only [add_zero] using hz
      exact ⟨A z,hz',A.symm_apply_apply z⟩
  have hLsmall:L⊆closedBall 0 (1/4):=by
    intro z hz
    have hMem:d•z∈K:=by rw [hEq] at hz;exact hz
    have hN:=hKR _ hMem
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hN
    rw [mem_closedBall,dist_zero_right]
    apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).2
    have hD:4*R<d:=by dsimp [d];linarith
    have hD':4*R≤d:=hD.le
    have hh:R*(‖z‖*4)<R:=by
      calc
        _=4*R*‖z‖:=by ring
        _≤d*‖z‖:=mul_le_mul_of_nonneg_right hD' (norm_nonneg z)
        _<R:=hN
    exact (lt_of_mul_lt_mul_left (show R*(‖z‖*4)<R*1 by simpa only [mul_one] using hh) hR.le).le
  have hLinner:ball (0:ℂ) (r/d)⊆L:=by
    intro z hz
    rw [hEq]
    apply hInner
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    rw [mem_ball,dist_zero_right] at hz
    exact (mul_lt_mul_of_pos_left hz hd).trans_eq (by field_simp [hd.ne'])
  obtain ⟨E,hE,hEfull,hEdim⟩:=hJW L hL hLsmall
    ⟨r/d,div_pos hr hd,hLinner⟩
  have hLaw:jwInfinityChartLaw K=Measure.map A (jwInfinityChartLaw L):=by
    have h:=jwInfinityLawAt_affine_positive hK hr hd hInner
    rw [jwInfinityLawAt_zero] at h
    have H: (fun z:ℂ=>0+d•z)=(A:ℂ→ℂ):=by
      funext z
      change 0+d•z=d•z+0
      simp
    change jwInfinityChartLaw K=
      Measure.map (fun z:ℂ=>0+d•z) (jwInfinityChartLaw ((fun z:ℂ=>0+d•z) ⁻¹' K)) at h
    simp only [zero_add] at h
    have hF:(fun z:ℂ=>d•z)=(A:ℂ→ℂ):=by
      funext z
      change d•z=d•z+0
      simp
    rw [←hEq,hF] at h
    exact h
  have hImg:MeasurableSet (A '' E):=A.toMeasurableEquiv.measurableSet_image.mpr hE
  refine ⟨A '' E,hImg,?_,?_⟩
  · rw [hLaw,Measure.map_apply A.continuous.measurable hImg.compl,
      Set.preimage_compl,Set.preimage_image_eq E A.injective]
    exact hEfull
  · exact ((jwAffineHomeomorph_lip d (0:ℂ) hd).dimH_image_le E).trans hEdim

theorem jw_connected_bounded_brownian_of_normalized
    (hJW:JWNormalizedInfinityDimension):JonesWolffConnectedBoundedBrownian:=by
  intro D hO hConn hB x hx
  let U:=diskCoordinate '' D
  have hU:IsOpen U:=diskCoordinate.toHomeomorph.isOpenMap D hO
  have hUb:Bornology.IsBounded U:=diskCoordinate.isometry.lipschitzWith.isBounded_image hB
  have hxU:diskCoordinate x∈U:=mem_image_of_mem _ hx
  let K:=jwInvertedCompact U (diskCoordinate x)
  have hK:IsCompact K:=jwInvertedCompact_compact hU hxU
  obtain ⟨r,hr,hInner⟩:=jwInvertedCompact_has_inner_ball hUb (diskCoordinate x)
  obtain ⟨E,hE,hFull,hDim⟩:=jw_infinity_dim_one_of_normalized hJW hK hr hInner
  exact jw_original_carrier_of_infinity hO hx hE hFull hDim

theorem actual_elliptic_gap_corollary_from_normalized
    (hJW:JWNormalizedInfinityDimension):
    (bgAnalyticBourgainGap 1<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 1∧harmonicGap 1=1)∧
    (bgAnalyticBourgainGap 2<1-1/26000∧
      (1-1/26000:ℝ)<harmonicGap 2∧harmonicGap 2=1):=
  bgAnalytic_gap_pair_of_JW_connected (jw_connected_bounded_brownian_of_normalized hJW)

end Caloric.Actual
