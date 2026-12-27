import Caloric.ActualJWContourCircleCut
import Caloric.ActualJWFiniteCriticalStokes
import Caloric.ActualJWGreenWeightedCritical

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex
set_option maxHeartbeats 2000000

theorem jw_actual_global_contour_residue_budget {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)
    (hConn:IsPreconnected Kᶜ)(γ:ℝ)(hRad:∀z∈K,‖z‖≤1/2)
    (A:ι→Set ℂ)(c:ι→ℂ)(B:ι→ℝ)(Q:∀i,JWPhysicalLevelContour μ K (A i) (c i) γ (B i))
    (root:ι)(hCover:K⊆⋃i,A i)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (Q i).outer) (ball (c j) (Q j).outer)))
    (hUnit:∀i,ball (c i) (Q i).outer⊆ball 0 1)
    (hNonneg:∀z∉K,0≤jwExteriorPotential μ K z+γ):
    γ≤(∑i,jwNormalizedContourEntropy μ K
      (jwRadialGraph (c i) ((Q i).radius∘jwAngleDirection)))+(Q root).level:=by
  classical
  let P(i:ι):=jwStarRegion (c i) (Q i).radius
  let O(i:ι):=ball (c i) (Q i).outer
  let H(i:ι):=(Q i).level
  let r(i:ι):=(Q i).cutRadius
  let E(i:ι):=jwNormalizedContourEntropy μ K (jwRadialGraph (c i) ((Q i).radius∘jwAngleDirection))
  have hSub(i:ι):P i⊆O i:=(Q i).plateau_inside
  have hIn(i:ι):closedBall (c i) (Q i).inner⊆P i:=
    jwStarRegion_closedBall_subset (c i) (Q i).radius (Q i).inner_pos (fun e=>((Q i).radius_bounds e).1.le)
  have hC:K⊆⋃i,interior (P i):=hCover.trans (iUnion_mono fun i=>(Q i).physical_interior)
  have hCut:K⊆⋃i,ball (c i) (r i):=hCover.trans (iUnion_mono fun i=>
    (Q i).physical_inner.trans (closedBall_subset_ball (Q i).cut_mem.1))
  obtain ⟨Z,m,hZ,hOrd,hBudget⟩:=jw_actual_Green_weighted_critical μ hK hMass hConn γ P O H c root
    (fun i=>(Q i).plateau_compact) (fun i=>(Q i).plateau_connected)
    (fun i=>jwStarRegion_center (c i) (Q i).radius)
    (fun i j hij=>(hDisj hij).mono (hSub i) (hSub j)) hC
    (fun i=>(Q i).height_nonneg) (fun i=>(Q i).frontier_level)
    (fun _=>isOpen_ball) hSub (fun i j hij=>(hDisj hij).mono_right (hSub j))
    (fun i=>(Q i).collar_strict) hNonneg
  have hZoff:∀ξ∈Z,ξ∉K:=fun ξ hξ hKξ=>
    ((hZ ξ).mp hξ).1 (iUnion_mono (fun _=>interior_subset) (hC hKξ))
  have hZsep:∀ξ∈Z,∀i,r i<dist ξ (c i):=by
    intro ξ hξ i
    by_contra! hlu
    rw [dist_eq_norm] at hlu
    have hOut:ξ∉P i:=fun hi=>((hZ ξ).mp hξ).1 (mem_iUnion.mpr ⟨i,hi⟩)
    have hLo:(Q i).inner<‖ξ-c i‖:=by
      by_contra! hLe
      exact hOut (hIn i (by simpa only [mem_closedBall,dist_eq_norm] using hLe))
    exact ((Q i).radial_safe ξ hLo (hlu.trans_lt (Q i).cut_mem.2)).2 ((hZ ξ).mp hξ).2
  have hExh:∀z,z∉(⋃i,ball (c i) (r i))→jwCauchy μ K z=0→z∈Z:=by
    intro z hz hZero
    apply (hZ z).mpr
    refine ⟨?_,hZero⟩
    intro hPr
    obtain ⟨i,hi⟩:=mem_iUnion.mp hPr
    have hN:r i≤‖z-c i‖:=le_of_not_gt (fun hh=>hz (mem_iUnion.mpr ⟨i,by simpa only [mem_ball,dist_eq_norm] using hh⟩))
    have hUpper:‖z-c i‖<(Q i).outer:=by
      have hh:=hSub i hi
      change z∈ball (c i) (Q i).outer at hh
      simpa only [mem_ball,dist_eq_norm] using hh
    exact ((Q i).radial_safe z ((Q i).cut_mem.1.trans_le hN) hUpper).2 hZero
  have hSt:=jw_actual_finite_critical_Stokes μ hK hMass hConn γ (by norm_num:0≤(1/2:ℝ)) hRad
    c r (fun i=>(Q i).inner_pos.trans (Q i).cut_mem.1)
    (fun i j hij=>(hDisj hij).mono (ball_subset_ball (Q i).cut_mem.2.le) (ball_subset_ball (Q j).cut_mem.2.le))
    hCut Z m hZoff hZsep (fun ξ hξ=>((hZ ξ).mp hξ).2) (fun ξ hξ=>(hOrd ξ hξ).2) hExh
  have hSum:(∑i,(E i+H i))=γ+∑ξ∈Z,(m ξ:ℝ)*(jwExteriorPotential μ K ξ+γ):=by
    have he(i:ι):jwNormalizedCircleGreen μ K γ (c i) (r i)=E i+H i:=(Q i).cut_green hK
    simpa only [he] using hSt
  rw [Finset.sum_add_distrib] at hSum
  change γ≤(∑i,E i)+H root
  linarith only [hSum,hBudget]
end Caloric.Actual
