import R356.ActualDistinctPolynomial
import R356.ActualSphereFourth
import R356.ActualWeakOrdering
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_distinct_angular_lower {d k:ℕ} (hd:0<d):
    max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2))≤
      ∫ u:UnitSphere d,‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖ ∂sphereProb d:=by
  let F:=fun u:UnitSphere d=>‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖
  let G:=fun u:UnitSphere d=>∑ i:Fin d,(u.1 i)^4
  have hF:Continuous F:=((polyVector_continuous (fun i=>(actualDistinct_harmonic i).1.smooth.continuous)).comp continuous_subtype_val).norm
  have hG:Continuous G:=continuous_finset_sum _ (fun i _=>(sphere_coord_cont i).pow 4)
  have hI:=probability_sphere_integrable hd hF
  have hI2:=probability_sphere_integrable hd (hF.pow 2)
  have hIG:=probability_sphere_integrable hd hG
  letI:=sphereProb_probability hd
  have hN:∀ u,0≤F u:=fun _=>norm_nonneg _
  have hLe:∀ u,F u^2≤F u:=by
    intro u
    have hB:(F u)^2≤1:=(distinct_vector_bounds (k:=k) u).2
    have hB1:F u≤1:=by nlinarith [hN u]
    nlinarith [mul_nonneg (hN u) (sub_nonneg.mpr hB1)]
  have hL:∀ u,1-(Nat.choose k 2:ℝ)*G u≤F u^2:=fun u=>(distinct_vector_bounds (k:=k) u).1
  have hM:=integral_mono ((integrable_const (1:ℝ)).sub (hIG.const_mul (Nat.choose k 2:ℝ))) hI2 hL
  change (∫ u:UnitSphere d,1-(Nat.choose k 2:ℝ)*G u ∂sphereProb d)≤∫ u,F u^2 ∂sphereProb d at hM
  rw [integral_sub (integrable_const _) (hIG.const_mul _),integral_const,integral_const_mul] at hM
  simp only [Measure.real,sphereProb_univ hd,ENNReal.toReal_one,one_smul] at hM
  have hGexact:(∫ u,G u ∂sphereProb d)=3/((d:ℝ)+2):=sphereFourth_sum hd
  rw [hGexact] at hM
  exact R356.distinct_weak_lower_bound_factor (integral_nonneg hN) (integral_mono hI2 hI hLe) hM

theorem actual_distinct_weak_lower {d k:ℕ} (hd:0<d) (hk:0<k):
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherV k (actualDistinctPoly (d:=d) (k:=k))) ∧
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherM k (actualDistinctPoly (d:=d) (k:=k))) ∧
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherSep k (actualDistinctPoly (d:=d) (k:=k))) :=by
  have h:=paper_lemma_2_1_weak hd hk (actualDistinct_harmonic (d:=d) (k:=k))
  dsimp only at h
  have hB:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actual_distinct_angular_lower (d:=d) (k:=k) hd) (R356.weakLowerBound_pos (by omega:1≤d) hk).le)
  exact ⟨hB.trans h.1,hB.trans h.2.1,hB.trans h.2.2⟩

theorem distinct_factor_tendsto (k:ℕ):
    Tendsto (fun d:ℕ=>max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2))) atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT:=tendsto_inv_atTop_zero.comp hD
  have hsmall:Tendsto (fun d:ℕ=>3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using hT.const_mul (3*(Nat.choose k 2:ℝ))
  have h0:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
  simpa using h0.max (tendsto_const_nhds.sub hsmall : Tendsto (fun d:ℕ=>1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)) atTop (𝓝 (1-0)))

end
end R356.Actual
