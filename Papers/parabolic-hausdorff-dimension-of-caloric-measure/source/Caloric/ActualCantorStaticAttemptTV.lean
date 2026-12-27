import Caloric.ActualCanonicalFullComparison

/-! Literal single-attempt comparison of the manuscript's genuine
normalized compact Cantor set and its full finite rightmost
representative point array. The actual time and original prefix
label are both retained. The Gaussian law and Wiener path are real
physical inputs, and the source constant 256 is proved by the
preceding exact gap/submeasure decomposition. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function Real

def actualCanonicalPoint (ρ:ℝ){k:ℕ}(e:Fin k → Bool):Spatial 1:=
  (lineSpaceTime (rescaledCantorPoint ((1/2:ℝ)^18) ρ e)).1

def actualCanonicalPointArray (ρ:ℝ)(k:ℕ):Set (Spatial 1):=
  Set.range (actualCanonicalPoint ρ (k:=k))

lemma actualCanonicalPointArray_closed (ρ:ℝ)(k:ℕ):
    IsClosed (actualCanonicalPointArray ρ k):=(Set.finite_range _).isClosed

lemma actualCanonicalPoint_coord (ρ:ℝ){k:ℕ}(e:Fin k → Bool):
    actualCanonicalPoint ρ e 0=rescaledCantorPoint ((1/2:ℝ)^18) ρ e:=rfl

lemma actualCanonicalPoint_mem {ρ:ℝ}(hρ:0 < ρ)(hρ1:ρ < 1){k:ℕ}(e:Fin k → Bool):
    actualCanonicalPoint ρ e∈actualSpatialGroup ρ e:=
  (actualSpatialGroup_coordinate e).2 (actual_rescaled_prefix_right_mem hρ hρ1 e)

lemma actual_ordered_pointCarrier_eq {k n:ℕ}{ρ:ℝ}(O:ActualOrderedCantor k ρ n):
    O.pointCarrier=actualCanonicalPointArray ρ k:=by
  ext x
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨O.labels i,hi⟩
  · rintro ⟨e,he⟩
    refine ⟨O.labels.symm e,?_⟩
    change actualCanonicalPoint ρ (O.labels (O.labels.symm e))=x
    rwa [O.labels.apply_symm_apply]

lemma actual_canonical_band_mass {k n:ℕ}{ρ:ℝ}(O:ActualOrderedCantor k ρ n)
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)(hk:0 < k)
    {ξ:ℝ}(hξ:0≤ξ)(z:ℝ){h:ℝ≥0}(hh:0 < h)(hh1:h≤1):
    (gaussianReal z (2*h)) (canonicalAlignmentBands O.p ξ)≤ENNReal.ofReal (8*ξ/√(h:ℝ)):=by
  let S:=canonicalAlignmentBands O.p ξ
  have hS:MeasurableSet S:=MeasurableSet.iUnion fun i=>measurableSet_Icc
  have hEq:S=⋃e:Fin k → Bool,Icc (rescaledCantorPoint ((1/2:ℝ)^18) ρ e-ξ)
    (rescaledCantorPoint ((1/2:ℝ)^18) ρ e+ξ):=by
    ext u
    constructor
    · rintro hu
      obtain ⟨i,hi⟩:=mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨O.labels i,hi⟩
    · rintro hu
      obtain ⟨e,he⟩:=mem_iUnion.mp hu
      refine mem_iUnion.mpr ⟨O.labels.symm e,?_⟩
      unfold ActualOrderedCantor.p
      rwa [O.labels.apply_symm_apply]
  rw [←Measure.restrict_apply_univ (μ:=gaussianReal z (2*h)) (s:=S)]
  change releaseGaussianPiece z h S univ≤_
  rw [releaseGaussianPiece_mass z hh hS,hEq]
  exact actual_cantor_Gaussian_bands hρ hρ3 hSep hk (rescaledCantorPoint ((1/2:ℝ)^18) ρ)
    (actual_rescaled_prefix_right_mem hρ (by linarith)) z hh hh1 hξ

/-- Actual compact-vs-all-points static return, for every incoming
compact point in a true prefix group and its canonical representative.
The whole returned elapsed-time and group mark are compared. -/
theorem actual_cantor_static_attempt_tv {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)
    {s:Spatial 1}{e:Fin k → Bool}(hs:s∈actualSpatialGroup ρ e){h:ℝ≥0}(hh:0 < h)(hh1:h≤1):
    signedMeasureTV (actualClosureMarkedLaw (actualRescaledCantor ρ k) (actualSpatialLabel (k:=k) ρ) (s 0) h)
      (actualClosureMarkedLaw (actualCanonicalPointArray ρ k) (actualSpatialLabel (k:=k) ρ)
        (actualCanonicalPoint ρ e 0) h)≤
      ENNReal.ofReal (256*groupHullWidth ((1/2:ℝ)^18) ρ*((h:ℝ)^(-1/2:ℝ)+1/((1/2:ℝ)^18))) := by
  let B:ℝ:=(1/2:ℝ)^18
  let ξ:=groupHullWidth B ρ
  have hρ1:ρ < 1:=by linarith
  have hB:0 < B:=by unfold B;positivity
  have hξ:0≤ξ:=by unfold ξ groupHullWidth;positivity
  have hSmall:ξ≤B/2:=by unfold ξ groupHullWidth;apply (div_le_iff₀ (by linarith :0 < 1-ρ)).2;nlinarith
  obtain ⟨n,⟨O⟩⟩:=actual_ordered_cantor_exists hk hρ hρ3 hSep
  let A:=actualOrderedCompactArray O hρ hρ3 hk
  let P:=actualOrderedPointArray O hρ hρ3 hk
  have hA:∀i,A.l i=A.r i-ξ:=fun _=>rfl
  have hBound:=rescaled_piece_box hB.le hρ hρ1 hk e ((actualSpatialGroup_coordinate e).mp hs)
  have hm:s 0≤actualCanonicalPoint ρ e 0∧actualCanonicalPoint ρ e 0-ξ≤s 0:=⟨hBound.2,hBound.1⟩
  have hBand:∀z:ℝ,(gaussianReal z (2*h)) (canonicalAlignmentBands A.r ξ)≤ENNReal.ofReal (8*ξ/√(h:ℝ)):=
    fun z=>actual_canonical_band_mass O hρ hρ3 hSep hk hξ z hh hh1
  have hMain:=actual_canonical_full_tv A P rfl rfl rfl hB hξ hSmall hA O.separated hm hh hBand
  have hC:A.C=actualRescaledCantor ρ k:=rfl
  have hP:P.C=actualCanonicalPointArray ρ k:=actual_ordered_pointCarrier_eq O
  have h1:actualClosureMarkedLaw A.C A.label (s 0) h=
    actualClosureMarkedLaw (actualRescaledCantor ρ k) (actualSpatialLabel (k:=k) ρ) (s 0) h:=rfl
  have h2:actualClosureMarkedLaw P.C P.label (actualCanonicalPoint ρ e 0) h=
    actualClosureMarkedLaw (actualCanonicalPointArray ρ k) (actualSpatialLabel (k:=k) ρ) (actualCanonicalPoint ρ e 0) h:=by
    unfold P actualOrderedPointArray
    change actualClosureMarkedLaw O.pointCarrier (actualSpatialLabel (k:=k) ρ) (actualCanonicalPoint ρ e 0) h=_
    rw [actual_ordered_pointCarrier_eq O]
  rw [signedMeasureTV_congr h1 h2] at hMain
  exact hMain.trans (actual_canonical_full_constant hB hξ (show 0 < (h:ℝ) from hh))

end Caloric.Actual
