import Directional.TransportThickening
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
namespace Directional
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {X V:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][FiniteDimensional ℝ X]
  [MeasurableSpace X][BorelSpace X]
  [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
  [MeasurableSpace V][BorelSpace V]

lemma compact_thickening_volume (μ:Measure X)[μ.IsAddHaarMeasure]
    {K:Set X}(hK:IsCompact K)(hKp:0 < μ.real K){γ:ℝ}(hγ:0 < γ):
    ∃ ρ > 0, μ.real (thickening ρ K) ≤ (1+γ)*μ.real K:=by
  have hKf:(μ K)≠⊤:=hK.measure_lt_top.ne
  have hTarget:μ K < ENNReal.ofReal ((1+γ)*μ.real K):=by
    rw [←ENNReal.ofReal_toReal hKf]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    change μ.real K < (1+γ)*μ.real K
    nlinarith [mul_pos hγ hKp]
  have hEv:∀ᶠ ρ:ℝ in 𝓝 0,μ (cthickening ρ K) < ENNReal.ofReal ((1+γ)*μ.real K):=
    (tendsto_measure_cthickening_of_isCompact hK).eventually (eventually_lt_nhds hTarget)
  obtain ⟨r,hr,hEv⟩:=Metric.eventually_nhds_iff.mp hEv
  have hρ:0 < r/2:=half_pos hr
  have hR:dist (r/2) 0 < r:=by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hρ];linarith
  have hM:=hEv hR
  have hMf:μ (cthickening (r/2) K)≠⊤:=(hM.trans_le le_top).ne
  have hT:μ (thickening (r/2) K) ≤ μ (cthickening (r/2) K):=measure_mono (thickening_subset_cthickening _ _)
  refine ⟨r/2,hρ,?_⟩
  have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hT.trans hM.le)
  rw [ENNReal.toReal_ofReal (show 0 ≤ (1+γ)*μ.real K by positivity)] at H
  exact H

/-- Compact-set version of the true circular-cylinder receiver, useful
for a closed full segment union and a closed last-half union. Actual
open thickening approximates the original volume; translation of
centers transfers the full segment relation exactly. -/
theorem actual_compact_segment_transport {I:Type*}[Fintype I]
    (μ:Measure X)(ν:Measure V)[μ.IsAddHaarMeasure][ν.IsAddHaarMeasure]
    (J:X≃ₗ[ℝ]V)(v:I→X)(hv:∀i,v i≠0)
    {H G:Set X}(hH:IsCompact H)(hG:IsCompact G)(hHp:0 < μ.real H)(hGp:0 < μ.real G)
    {A δ γ:ℝ}(hA:1 ≤ A)(hδ:0 < δ)(hγ:0 < γ)(hγ1:γ < 1)
    (hSeg:∀ z∈G,∃i c,centeredSegment c (v i)⊆H ∧
      ∃t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ b:ℝ,0 < b∧∃ S:Finset (ActualTube V),S.Nonempty∧
      (∀P∈S,P.admissible δ∧∃i,P.displacement=b•J (v i))∧
      0 < ν.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real G/μ.real H) ≤ ν.real (tubeUnion S A)/ν.real (tubeUnion S 1):=by
  obtain ⟨ρ,hρ,hρvol⟩:=compact_thickening_volume μ hH hHp (show 0 < γ/2 by positivity)
  let E:=thickening ρ H
  let F:=thickening ρ G
  have hEo:IsOpen E:=isOpen_thickening
  have hFo:IsOpen F:=isOpen_thickening
  have hEb:Bornology.IsBounded E:=hH.isBounded.thickening
  have hFb:Bornology.IsBounded F:=hG.isBounded.thickening
  have hEv:μ.real H ≤ μ.real E:=measureReal_mono (self_subset_thickening hρ H) (hEb.measure_lt_top.ne)
  have hFv:μ.real G ≤ μ.real F:=measureReal_mono (self_subset_thickening hρ G) (hFb.measure_lt_top.ne)
  have hEp:=hHp.trans_le hEv
  have hFp:=hGp.trans_le hFv
  have hSeg':∀ y∈F,∃i c,centeredSegment c (v i)⊆E ∧∃ t:ℝ,|t|<A/2∧y=c+t•v i:=by
    intro y hy
    obtain ⟨z,hz,hDist⟩:=mem_thickening_iff.mp hy
    obtain ⟨i,c,hc,t,ht,heq⟩:=hSeg z hz
    let w:=y-z
    refine ⟨i,c+w,?_ ,t,ht,?_⟩
    · intro x hx
      obtain ⟨s,hs,rfl⟩:=hx
      have hOld:c+s•v i∈H:=hc ⟨s,hs,rfl⟩
      exact mem_thickening_iff.mpr ⟨c+s•v i,hOld,by
        rw [dist_eq_norm,show c+w+s•v i-(c+s•v i)=w by abel]
        simpa only [dist_eq_norm,w] using hDist⟩
    · dsimp [w]
      rw [heq]
      abel
  obtain ⟨b,hb,S,hne,hAdm,hPos,hGain⟩:=actual_thickening_transport μ ν J v hv hEo hFo hEb hFb hEp hFp hA hδ
    (show 0 < γ/2 by positivity) (by linarith:γ/2 < 1) hSeg'
  refine ⟨b,hb,S,hne,hAdm,hPos,?_⟩
  have hRatio:μ.real G/((1+γ/2)*μ.real H) ≤ μ.real F/μ.real E:=by
    calc
      _ ≤ μ.real F/((1+γ/2)*μ.real H):=div_le_div_of_nonneg_right hFv (by positivity)
      _ ≤ _:=div_le_div_of_nonneg_left hFp.le hEp hρvol
  refine le_trans ?_ hGain
  calc
    _ ≤ (1-γ/2)*(μ.real G/((1+γ/2)*μ.real H)):=by
      have hh:(1-γ) ≤ (1-γ/2)/(1+γ/2):=by
        apply (le_div_iff₀ (by positivity:0 < 1+γ/2)).mpr
        nlinarith
      calc
        _ ≤ ((1-γ/2)/(1+γ/2))*(μ.real G/μ.real H):=mul_le_mul_of_nonneg_right hh (div_nonneg hGp.le hHp.le)
        _=_:=by field_simp [show 1+γ/2≠0 by positivity,hHp.ne'] <;> ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hRatio (by linarith)
end
end Directional
