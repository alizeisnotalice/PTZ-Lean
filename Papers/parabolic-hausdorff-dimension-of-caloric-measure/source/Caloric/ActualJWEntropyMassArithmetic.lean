import Caloric.ActualJWStageRobustScalars

/-! Jones--Wolff signed entropy arithmetic. The lower bound on the
full contour entropy is supplied by the actual Green/Stokes theorem;
the upper bounds are supplied by the actual nonboundary or
boundary contour flux. This file eliminates signs and fixed
gradient constants and derives the precise Type-II mass budget.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators Classical
namespace Caloric.Actual
open Filter Real Finset
set_option maxHeartbeats 1400000

theorem jw_entropy_bad_mass {I:Type*}[DecidableEq I]
    (A V:Finset I)(hVA:V⊆A)(m E P:I→ℝ)
    {e L H:ℝ}(he:0<e)(hL:0<L)
    (hPos:∀i∈A,0≤P i)(hUpper:∀i∈A,E i≤P i)
    (hBad:∀i∈V,E i≤-(e/4)*L*m i)
    (hLower:-(Real.log 2)≤∑i∈A,E i)
    (hTot:∑i∈A,P i≤H):
    ∑i∈V,m i≤4*(H+Real.log 2)/(e*L):=by
  have hRest:∑i∈A\V,E i≤H:=
    (Finset.sum_le_sum (fun i hi=>hUpper i (Finset.mem_sdiff.mp hi).1)).trans
       ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) (fun j hj _=>hPos j hj)).trans hTot)
  have hV:∑i∈V,E i≤(-(e/4)*L)*(∑i∈V,m i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hBad
  have hSplit:(∑i∈A\V,E i)+(∑i∈V,E i)=∑i∈A,E i:=
    Finset.sum_sdiff hVA
  apply (le_div_iff₀ (mul_pos he hL)).2
  nlinarith only [hRest,hV,hSplit,hLower]

/-- Absorb the leading constant in the Type-II gradient by making
the true dyadic mesh sufficiently small. This is uniform in all
disks in the bad finite subcollection. -/
theorem jw_entropy_bad_mass_eventually {e C₀ C:ℝ}
    (he:0<e)(hC₀:0≤C₀)(hC:1≤C):
    ∀ᶠN:ℕ in atTop,∀{I:Type*}[DecidableEq I]
      (A V:Finset I)(hVA:V⊆A)(m E P g:I→ℝ)(M:ℝ),
      0<M→M^2≤Real.log (1/jwMesh N)→
      (∀i∈A,0≤m i)→
      (∀i∈A,0≤P i)→(∀i∈A,E i≤P i)→
      (∀i∈V,0<g i∧g i≤C₀*(jwMesh N)^(e/2)∧E i≤m i*Real.log (g i))→
      (-(Real.log 2)≤∑i∈A,E i)→
      (∑i∈A,P i≤Real.log (C*M^2*Real.log (1/jwMesh N)))→
      ∑i∈V,m i≤
        (4*(Real.log C+2+Real.log 2))*
          (Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e:=by
  filter_upwards [jw_typeII_log_with_factor he hC₀,
    jwLogMesh_tendsto.eventually_ge_atTop (Real.exp 1)] with N hGrad hBig
  intro I inst A V hVA m E P g M hM hM2 hm hP hU hg hL hH
  let L:=Real.log (1/jwMesh N)
  have hLpos:0<L:=(Real.exp_pos 1).trans_le hBig
  have hLog:1≤Real.log L:=by
    have h:=Real.log_le_log (Real.exp_pos 1) hBig
    rwa [Real.log_exp] at h
  have hBad:∀i∈V,E i≤-(e/4)*L*m i:=by
    intro i hi
    obtain ⟨hgi,hgiB,hEi⟩:=hg i hi
    have hc:=hGrad (g i) hgi hgiB
    change e/4*L≤Real.log (1/g i) at hc
    rw [show Real.log (1/g i)= -Real.log (g i) by rw [one_div,Real.log_inv]] at hc
    have hLog':Real.log (g i)≤-(e/4)*L:=by linarith
    exact hEi.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hLog' (hm i (hVA hi)))
  have hPosUpper:=jw_stage_log_gradient_bound hM hBig hC hM2
  have h:=jw_entropy_bad_mass A V hVA m E P he hLpos hP hU hBad hL (hH.trans hPosUpper)
  have h2:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have hB:((Real.log C+2)*Real.log L)+Real.log 2≤
      (Real.log C+2+Real.log 2)*Real.log L:=by
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr hLog)]
  calc
    _≤4*(((Real.log C+2)*Real.log L)+Real.log 2)/(e*L):=h
    _≤4*((Real.log C+2+Real.log 2)*Real.log L)/(e*L):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num))
        (mul_nonneg he.le hLpos.le)
    _=_:=by
      change 4*((Real.log C+2+Real.log 2)*Real.log L)/(e*L)=
        (4*(Real.log C+2+Real.log 2))*(Real.log L/L)/e
      field_simp [he.ne',hLpos.ne'] <;> ring

end Caloric.Actual
