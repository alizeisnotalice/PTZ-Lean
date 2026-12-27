import Caloric.ActualBGMollifiedPDE
import Caloric.ActualBGAnalyticClosure
import Caloric.ActualInteriorExitContinuity

/-! Local-uniform smooth homogeneous approximants of the true
bounded exit payoff on any bounded-time open domain, with no
assumed analytic PDE solution. Compactness and the already-proved
interior stochastic continuity yield one common positive radius. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1800000

theorem bgExitValue_continuousAt_inside {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b){z:SpaceTime n}(hz:z∈Ω)
    (f:SpaceTime n→ᵇℝ):ContinuousAt (bgExitValue Ω f) z:=by
  unfold ContinuousAt
  apply tendsto_nhds_iff_seq_tendsto.2
  intro zj hConv
  let yj (j:ℕ):SpaceTime n:=if zj j∈Ω then zj j else z
  have hInside(j:ℕ):yj j∈Ω:=by unfold yj;split_ifs <;> assumption
  have hEv:∀ᶠj in atTop,zj j∈Ω:=hConv.eventually (hΩ.mem_nhds hz)
  have he:yj=ᶠ[atTop]zj:=hEv.mono fun j hj=>if_pos hj
  have hY:Tendsto yj atTop (𝓝 z):=(tendsto_congr' he).2 hConv
  have hT:=actual_backward_interior_exit_test hΩ hC hab hTime z hz yj hInside hY f
  have hEq:(fun j=>∫w,f w∂caloricMeasure (wienerMeasure n) .backward Ω (yj j))=
    (fun j=>bgExitValue Ω f (yj j)):=funext fun j=>(bgExitValue_eq_caloric hΩ hab hTime (hInside j) f).symm
  rw [hEq,←bgExitValue_eq_caloric hΩ hab hTime hz f] at hT
  exact (tendsto_congr' (he.mono fun j hj=>congrArg (bgExitValue Ω f) hj)).1 hT

theorem bgExitValue_continuousOn {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)(f:SpaceTime n→ᵇℝ):
    ContinuousOn (bgExitValue Ω f) Ω:=fun z hz=>
  (bgExitValue_continuousAt_inside hΩ hC hab hTime hz f).continuousWithinAt

theorem bgExitValue_uniform_near_compact {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)(f:SpaceTime n→ᵇℝ)
    {K:Set (SpaceTime n)}(hK:IsCompact K)(hSub:K⊆Ω){η:ℝ}(hη:0<η):
    ∃ d>0,∀q∈K,ball q d⊆Ω ∧
      ∀w∈ball q d,‖bgExitValue Ω f w-bgExitValue Ω f q‖<η:=by
  let u:=bgExitValue Ω f
  let V(q:K):Set (SpaceTime n):=
    interior (Ω∩{w|dist (u w) (u q.val)<η/2})
  have hV(q:K):q.val∈V q:=by
    apply mem_interior_iff_mem_nhds.2
    have hcont:=bgExitValue_continuousAt_inside hΩ hC hab hTime (hSub q.2) f
    exact inter_mem (hΩ.mem_nhds (hSub q.2))
      (hcont.tendsto (ball_mem_nhds _ (half_pos hη)))
  obtain ⟨d,hd,hLeb⟩:=lebesgue_number_lemma_of_metric hK (c:=V)
    (fun _=>isOpen_interior) (fun q hq=>mem_iUnion.2 ⟨⟨q,hq⟩,hV ⟨q,hq⟩⟩)
  refine ⟨d,hd,?_⟩
  intro q hq
  obtain ⟨v,hv⟩:=hLeb q hq
  refine ⟨fun w hw=>(interior_subset (hv hw)).1,?_⟩
  intro w hw
  have hW:dist (u w) (u v.val)<η/2:=(interior_subset (hv hw)).2
  have hQ:dist (u v.val) (u q)<η/2:=by rw [dist_comm];exact (interior_subset (hv (mem_ball_self hd))).2
  simpa [Real.dist_eq] using (dist_triangle (u w) (u v.val) (u q)).trans_lt (by linarith)

theorem bgExitValue_localCaloricApprox {n:ℕ}{Ω:Set (SpaceTime (n+1))}
    (hΩ:IsOpen Ω)(hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)
    (hTime:∀w∈Ω,timeValue w.2∈Ioo a b)(f:SpaceTime (n+1)→ᵇℝ):
    bgLocalCaloricApprox Ω (bgExitValue Ω f):=by
  intro K hK hSub η hη
  obtain ⟨d,hd,hNear⟩:=bgExitValue_uniform_near_compact hΩ hC hab hTime f
    (hK.image continuous_paraMake) hSub hη
  let δ:=d/4
  let ε:=d/8
  have hδ:0<δ:=by unfold δ;positivity
  have hε:0<ε:=by unfold ε;positivity
  have hεδ:ε<δ:=by unfold ε δ;linarith
  refine ⟨bgMollifiedExit Ω f ε,(bgMollifiedExit_contDiff hΩ f hε).of_le (by norm_num),?_ ,?_⟩
  · intro z hz
    have hB:ball (paraMake z) (2*δ)⊆Ω:=by
      intro w hw
      exact (hNear (paraMake z) ⟨z,hz,rfl⟩).1 ((ball_subset_ball (by unfold δ;linarith)) hw)
    exact bgMollifiedExit_classical hΩ hC hab hTime f hδ hε hεδ z hB
  · intro z hz
    apply bgMollifiedExit_localApprox hΩ f hε z (bgExitValue Ω f (paraMake z)) hη.le
    intro y hy
    exact ((hNear (paraMake z) ⟨z,hz,rfl⟩).2 (paraMake y)
      (hy.trans_le (by unfold ε;linarith))).le

end Caloric.Actual
