import Caloric.ActualCanonicalSideLaw

/-! Genuine canonical side law comparisons of the actual compact
array and representative point array, whole time+label output.
All shifts proved from actual endpoints. The small ratio controls
the entire subprobability time-law loss (not mean exit time). -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function Real

variable {n:ℕ}{E:Type*}[MeasurableSpace E]

lemma actual_canonical_gap_ratio {a b ξ B:ℝ}(hB:0 < B)(hξ:0≤ξ)
    (hSmall:ξ≤B/2)(hGap:B≤b-a):
    ξ/(b-ξ-a)≤2*ξ/B:=by
  have hD:0 < b-ξ-a:=by linarith
  apply (div_le_div_iff₀ hD hB).2
  have hT:B≤2*(b-ξ-a):=by linarith
  nlinarith [mul_le_mul_of_nonneg_left hT hξ]

/-- Actual compact-to-point comparison on EACH common piece. The
right compact gap and left exterior ray use physical translation by
ξ before the genuine same-endpoint comparison. -/
theorem actual_canonical_side_common_tv
    (p:Fin (n+1) → ℝ)(e:Fin (n+1) → E){B ξ:ℝ}(hB:0 < B)(hξ:0≤ξ)(hSmall:ξ≤B/2)
    (hAdj:∀i:Fin n,B≤p i.succ-p i.castSucc)
    (x y:ℝ){h:ℝ≥0}(hh:0 < h)(side:Bool)(g:GapIndex n):
    signedMeasureTV (canonicalCompactSide p ξ e (gaussianReal x (2*h)) side g)
      (canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ side) side g)≤
      ENNReal.ofReal (2*ξ/B)*(gaussianReal x (2*h)) (canonicalCompactActive p ξ side g)+
      signedMeasureTV (releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (canonicalAlignmentDomain p ξ side g))
        (releaseGaussianPiece y h (canonicalAlignmentDomain p ξ side g)) := by
  let μ:=releaseGaussianPiece x h (canonicalCompactActive p ξ side g)
  let μ':=releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (canonicalAlignmentDomain p ξ side g)
  let ν:=releaseGaussianPiece y h (canonicalAlignmentDomain p ξ side g)
  have hMap:Measure.map (fun u:ℝ=>u+canonicalAlignmentShift ξ side g) μ=μ':=
    canonicalCompactActive_Gaussian_aligned p ξ hh x side g
  have hMass:μ' univ=(gaussianReal x (2*h)) (canonicalCompactActive p ξ side g):=
    canonicalAligned_Gaussian_mass_eq p ξ hh x side g
  have hSupp:∀ᵐu∂μ',u∈canonicalAlignmentDomain p ξ side g:=
    ae_restrict_mem (canonicalAlignmentDomain_measurable p ξ side g)
  have hSuppC:∀ᵐu∂μ,u∈canonicalCompactActive p ξ side g:=
    ae_restrict_mem (canonicalCompactActive_measurable p ξ side g)
  rw [←hMass]
  change _≤ENNReal.ofReal (2*ξ/B)*μ' univ+signedMeasureTV μ' ν
  cases g with
  | left=>
    cases side with
    | false=>
      have hTrans:leftMarkedGapLaw (p 0) (p 0+1) (e 0) μ'=
          leftMarkedGapLaw (p 0-ξ) (p 0-ξ+1) (e 0) μ:=by
        have ht:(p 0-ξ)+ξ=p 0:=by ring
        have hs:∀ᵐu∂μ,u < p 0-ξ:=hSuppC
        have hm:Measure.map (fun u:ℝ=>u+ξ) μ=μ':=hMap
        rw [←hm]
        simpa only [ht] using actual_leftMarkedRayLaw_translate (p 0-ξ) ξ (e 0) μ hs
      have hA:canonicalCompactSide p ξ e (gaussianReal x (2*h)) false .left=
        leftMarkedGapLaw (p 0-ξ) (p 0-ξ+1) (e 0) μ:=rfl
      have hB':canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ false) false .left=
        leftMarkedGapLaw (p 0) (p 0+1) (e 0) ν:=rfl
      rw [signedMeasureTV_congr (hA.trans hTrans.symm) hB']
      exact (actual_leftMarkedRayLaw_input_tv _ _ μ' ν).trans (le_add_left le_rfl)
    | true=>
      simp only [canonicalCompactSide,canonicalPointSide,ite_false,Bool.true_eq_false]
      have he:signedMeasureTV (0:Measure (ℝ×E)) 0=0:=by simpa using (actual_ordered_submeasure_tv (μ:=(0:Measure (ℝ×E))) (ν:=0) le_rfl)
      rw [he]
      exact zero_le
  | right=>
    cases side with
    | false=>
      simp only [canonicalCompactSide,canonicalPointSide,ite_false,Bool.false_eq_true]
      have he:signedMeasureTV (0:Measure (ℝ×E)) 0=0:=by simpa using (actual_ordered_submeasure_tv (μ:=(0:Measure (ℝ×E))) (ν:=0) le_rfl)
      rw [he];exact zero_le
    | true=>
      have hE:μ=μ':=by
        have hm:Measure.map (fun u:ℝ=>u+0) μ=μ':=hMap
        simpa using hm
      have hA:canonicalCompactSide p ξ e (gaussianReal x (2*h)) true .right=
        rightMarkedGapLaw (p (Fin.last n)-1) (p (Fin.last n)) (e (Fin.last n)) μ:=rfl
      have hB':canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ true) true .right=
        rightMarkedGapLaw (p (Fin.last n)-1) (p (Fin.last n)) (e (Fin.last n)) ν:=rfl
      rw [signedMeasureTV_congr (hA.trans (congrArg (rightMarkedGapLaw _ _ _) hE)) hB']
      exact (actual_rightMarkedRayLaw_input_tv _ _ μ' ν).trans (le_add_left le_rfl)
  | interior i=>
    let a:=p i.castSucc
    let b:=p i.succ
    have hGap:B≤b-a:=hAdj i
    have hShort:a < b-ξ:=by linarith
    have hRatio:=actual_canonical_gap_ratio (a:=a) (b:=b) hB hξ hSmall hGap
    cases side with
    | false=>
      have hE:μ=μ':=by
        have hm:Measure.map (fun u:ℝ=>u+0) μ=μ':=hMap
        simpa using hm
      have hS:∀ᵐu∂μ',u∈Ioo a (b-ξ):=hSupp
      have hA:canonicalCompactSide p ξ e (gaussianReal x (2*h)) false (.interior i)=
        leftMarkedGapLaw a (b-ξ) (e i.castSucc) μ:=rfl
      have hB':canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ false) false (.interior i)=
        leftMarkedGapLaw a b (e i.castSucc) ν:=rfl
      rw [signedMeasureTV_congr (hA.trans (congrArg (leftMarkedGapLaw _ _ _) hE)) hB']
      apply (actual_leftMarkedGapLaw_change hShort (sub_le_self _ hξ) _ μ' ν hS).trans
      apply add_le_add _ le_rfl
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      convert hRatio using 1 <;> ring
    | true=>
      have hTrans:rightMarkedGapLaw (a+ξ) b (e i.succ) μ'=
          rightMarkedGapLaw a (b-ξ) (e i.succ) μ:=by
        have he:b-ξ+ξ=b:=by ring
        have hs:∀ᵐu∂μ,u∈Ioo a (b-ξ):=hSuppC
        have hm:Measure.map (fun u:ℝ=>u+ξ) μ=μ':=hMap
        rw [←hm]
        simpa only [he] using actual_rightMarkedGapLaw_translate ξ (e i.succ) μ hs
      have hA:canonicalCompactSide p ξ e (gaussianReal x (2*h)) true (.interior i)=
        rightMarkedGapLaw a (b-ξ) (e i.succ) μ:=rfl
      have hB':canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ true) true (.interior i)=
        rightMarkedGapLaw a b (e i.succ) ν:=rfl
      have hS:∀ᵐu∂μ',u∈Ioo (a+ξ) b:=hSupp
      rw [signedMeasureTV_congr (hA.trans hTrans.symm) hB']
      apply (actual_rightMarkedGapLaw_change (show a+ξ < b by linarith) (by linarith) _ μ' ν hS).trans
      apply add_le_add _ le_rfl
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      convert hRatio using 1 <;> ring

/-- Actual entire finite side-family cost on its common regions. The
nested-law contribution is bounded by the actual total placement
mass, while shifted Gaussian errors use the derivative envelope on
the disjoint aligned regions. -/
theorem actual_canonical_side_common_sum
    (p:Fin (n+1) → ℝ)(e:Fin (n+1) → E){B ξ:ℝ}(hB:0 < B)(hξ:0≤ξ)(hSmall:ξ≤B/2)
    (hAdj:∀i:Fin n,B≤p i.succ-p i.castSucc)
    {x y:ℝ}(hMeans:x≤y∧y-ξ≤x){h:ℝ≥0}(hh:0 < h)(side:Bool):
    (∑g:GapIndex n,signedMeasureTV (canonicalCompactSide p ξ e (gaussianReal x (2*h)) side g)
      (canonicalPointSide p e (gaussianReal y (2*h)) (canonicalAlignmentDomain p ξ side) side g))≤
      ENNReal.ofReal (2*ξ/B)+ENNReal.ofReal (2*ξ/√(π*(h:ℝ))) := by
  classical
  let D:=canonicalAlignmentDomain p ξ side
  let s (g:GapIndex n):ℝ:=y-x-canonicalAlignmentShift ξ side g
  have hs:∀g,|s g|≤ξ:=by
    intro g
    obtain ⟨h₀,h₁⟩:=canonicalAlignmentShift_bound hξ side g
    exact abs_le.2 ⟨by unfold s;linarith [hMeans.1],by unfold s;linarith [hMeans.2]⟩
  have hp:∀i:Fin n,p i.castSucc < p i.succ:=fun i=>by linarith [hAdj i]
  have hc:∀i:Fin n,p i.castSucc < p i.succ-ξ:=fun i=>by linarith [hAdj i]
  have hMass:=canonicalCompactActive_mass_sum p hξ hc side (gaussianReal x (2*h))
  have hG:=actual_batch_Gaussian_alignment_error hh hξ D (canonicalAlignmentDomain_measurable p ξ side)
    (canonicalAlignmentDomain_disjoint p hξ hp side) s hs y
  calc
    _≤∑g:GapIndex n,(ENNReal.ofReal (2*ξ/B)*(gaussianReal x (2*h)) (canonicalCompactActive p ξ side g)+
      signedMeasureTV (releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (D g))
         (releaseGaussianPiece y h (D g))) :=Finset.sum_le_sum fun g _=>
      actual_canonical_side_common_tv p e hB hξ hSmall hAdj x y hh side g
    _=ENNReal.ofReal (2*ξ/B)*(∑g:GapIndex n,(gaussianReal x (2*h)) (canonicalCompactActive p ξ side g))+
      ∑g:GapIndex n,signedMeasureTV (releaseGaussianPiece (x+canonicalAlignmentShift ξ side g) h (D g))
        (releaseGaussianPiece y h (D g)):=by rw [Finset.sum_add_distrib,Finset.mul_sum]
    _≤_:=by
      apply add_le_add
      · simpa only [measure_univ,mul_one] using mul_le_mul_right hMass (ENNReal.ofReal (2*ξ/B))
      · apply le_trans _ hG
        apply Finset.sum_le_sum
        intro g hg
        rw [releaseGaussianPiece_tv _ _ hh (canonicalAlignmentDomain_measurable p ξ side g)]
        apply lintegral_mono
        intro u
        have he:u-(x+canonicalAlignmentShift ξ side g)=u-y+s g:=by unfold s;ring
        dsimp only
        rw [he]

end Caloric.Actual
