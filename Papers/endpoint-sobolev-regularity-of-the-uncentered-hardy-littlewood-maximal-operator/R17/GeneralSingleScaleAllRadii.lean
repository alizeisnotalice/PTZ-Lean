import R17.GeneralSingleScale
import R17.GeneralBandScaling
import R17.ReverseScaling
import R17.DensityErrorScaling

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {n:ℕ}

/-- Full physical-scale version of the genuine Euclidean single-scale
reverse-gradient estimate, uniform over any compact positive aperture
interval and every mesh scale s>0. Both sides are actual physical
derivative integrals; the Jacobian factor cancels exactly. This is
the scope needed to invoke the source's one-sided lemma at each scale. -/
theorem general_singleScale_all_scales (hd:2≤n+1) {B ρ δ R D:ℝ}
    (hB:0≤B) (hρ:0<ρ) (hδ:0<δ) (hR:0≤R) (hD:0≤D) :
    ∃ C:ℝ,0≤C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair (n+1) B ρ δ) (s:ℝ) (_:0<s)
      (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc s (2*s))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) (s*D))
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (s*(R+6)),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) (s*R) (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  obtain ⟨C,hC,hscale⟩:=general_singleScale_reverse hd hB hρ hδ hR hD
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F s hs g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let J' : Set ℝ:=(fun r=>r/s) '' J
  let g':X (n+1)→ℝ:=dilateInput s g
  let a':X (n+1):=s⁻¹ • a
  let σ':ConeIndex (n+1)→X (n+1)→ℝ:=fun j=>dilateDensity s (σ j)
  let β':ConeIndex (n+1)→ι→X (n+1)→ℝ:=fun j i=>dilateDensity s (β j i)
  let E':∀j i,DensityError (β' j i) D:=fun j i=>normalizeDensityError hs (E j i)
  have hg':ContDiff ℝ 1 g':=dilateInput_contDiff hg s
  have hgS':HasCompactSupport g':=dilateInput_compact hgS hs.ne'
  have hLip':LipschitzWith (K*⟨s,hs.le⟩) g':=dilateInput_lipschitz hLip hs
  have hJ':IsCompact J':=hJ.image (continuous_id.div_const s)
  have hJn':J'.Nonempty:=hJn.image _
  have hJsub':J'⊆Set.Icc 1 2:=by
    rintro r ⟨q,hq,rfl⟩
    exact ⟨(le_div_iff₀ hs).mpr (by simpa using (hJsub hq).1),
      (div_le_iff₀ hs).mpr (hJsub hq).2⟩
  have hσn':∀j x,0≤σ' j x:=fun j x=>mul_nonneg hs.le (hσn j (s • x))
  have hσI':∀j,Integrable (σ' j) volume:=fun j=>dilateDensity_integrable (hσI j) hs.ne'
  have hdecomp':∀j,∀x∈closedBall a' (R+6),
        fderiv ℝ g' x (coneVec e i0 j)=σ' j x+∑ i,β' j i x := by
    intro j x hx
    have hx':s • x∈closedBall a (s*(R+6)):=by
      have hdist:‖x-a'‖≤R+6:=by simpa [dist_eq_norm] using hx
      have he:s • (x-a')=s • x-a:=by dsimp [a'];simp [smul_sub,smul_smul,hs.ne']
      rw [mem_closedBall,dist_eq_norm,←he,norm_smul,Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left hdist hs.le
    change fderiv ℝ (dilateInput s g) x (coneVec e i0 j)=_
    rw [fderiv_dilate hs.ne',ContinuousLinearMap.smul_apply,smul_eq_mul,hdecomp j (s • x) hx',
      mul_add,mul_sum]
    rfl
  have H := hscale F g' hg' hgS' hLip' J' hJ' hJn' hJsub' e i0 a'
      σ' β' E' hσn' hσI' hdecomp'
  have hG' : generalFiniteBand F g' J'=dilateInput s (generalFiniteBand F g J):=by
    funext x
    exact generalFiniteBand_dilate F hρ.le hg.continuous hs hJ hJn x
  rw [hG',reverseGradient_integral_dilate hs] at H
  have hEcost (j:ConeIndex (n+1)) (i:ι):errorCost (E' j i)=
      (s*(s^(n+1))⁻¹)*errorCost (E j i):=
    normalizeDensityError_cost hs (E j i)
  simp_rw [hEcost,←mul_sum] at H
  have hfactor:0<s*(s^(n+1))⁻¹:=mul_pos hs (inv_pos.mpr (pow_pos hs _))
  apply (mul_le_mul_left hfactor).mp
  nlinarith only [H]

end
end R17
