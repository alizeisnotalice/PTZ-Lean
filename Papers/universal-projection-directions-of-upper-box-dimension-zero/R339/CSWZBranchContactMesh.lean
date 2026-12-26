import R339.CSWZBranchLinear
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchGoodMesh (f:ℝ→ℝ)(s eps:ℝ)(L:Finset (ℝ×ℝ))(n:ℕ):Finset (ℝ×ℝ):=
  (branchGrid n).filter fun p=>branchAlmostLinear f s eps p.1 p.2∧Disjoint (Icc p.1 p.2) (gapClosedUnion L)

lemma branchGoodMesh_ae_eventually {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){s eps:ℝ}(he:0 < eps)
    (L:Finset (ℝ×ℝ))(hL:∀p∈L,branchGap (fun x=>f x-s*x) p.1 p.2):
    ∀ᵐ x:ℝ ∂volume,x∈branchContact (fun y=>f y-s*y) →
      ∀ᶠ n in atTop,x∈gapClosedUnion (branchGoodMesh f s eps L n):=by
  let C:=branchContact (fun y=>f y-s*y)
  have hAE1:∀ᵐ x:ℝ ∂volume,x∉(C∩gapClosedUnion L):=
    ae_iff.mpr (by simpa only [not_not] using branchGap_contact_inter_closed_null L hL)
  have hAE2:∀ᵐ x:ℝ ∂volume,x≠1:=ae_iff.mpr (by simpa using measure_singleton (μ:=volume) (1:ℝ))
  filter_upwards [hf.ae_differentiableAt_real,hAE1,hAE2] with x hd hxL hx1 hxC
  have hx1':x < 1:=lt_of_le_of_ne hxC.1.2 hx1
  have hxO:x∉gapClosedUnion L:=fun H=>hxL ⟨hxC,H⟩
  obtain ⟨r,hr,hrL⟩:=branchContact_uniform_local_linear hxC hx1' hd.hasDerivAt he
  obtain ⟨R,hR,hRO⟩:=Metric.isOpen_iff.mp (gapClosedUnion_closed L).isOpen_compl x hxO
  have hLim:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hSmall:∀ᶠ (n:ℕ) in atTop,1/((n:ℝ)+1) < min r R:=
    hLim.eventually (gt_mem_nhds (lt_min hr hR))
  filter_upwards [hSmall] with n hn
  obtain ⟨p,hp,hxp⟩:=branchGrid_covers n ⟨hxC.1.1,hx1'⟩
  have hW:p.2-p.1=1/((n:ℝ)+1):=by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    exact branchGrid_width n i
  have hLin:=hrL p.1 p.2 (branchGrid_bounds hp).2.1 hxp (by rw [hW];exact hn.trans_le (min_le_left _ _))
  have hDisj:Disjoint (Icc p.1 p.2) (gapClosedUnion L):=by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have hDist:|y-x| ≤ p.2-p.1:=abs_le.mpr ⟨by linarith only [hy.1,hxp.2],by linarith only [hy.2,hxp.1]⟩
    have hyB:y∈Metric.ball x R:=by rw [Metric.mem_ball,Real.dist_eq];exact hDist.trans_lt (hW▸hn.trans_le (min_le_right _ _))
    exact hRO hyB hy'
  exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hLin,hDisj⟩,hxp⟩

/-- Finite-measure almost-everywhere eventual coverage yields a
single finite stage with arbitrarily small uncovered measure. -/
lemma eventual_coverage_measure {E: Set ℝ}(hE:MeasurableSet E)(hEf:volume E≠∞)
    (U:ℕ→Set ℝ)(hU:∀n,MeasurableSet (U n))
    (hAE:∀ᵐ x:ℝ ∂volume,x∈E→∀ᶠ n in atTop,x∈U n)(eps:ℝ≥0∞)(he:0 < eps):
    ∃n,volume (E\U n) < eps:=by
  let T:=fun n:ℕ=>⋃m≥n,E\U m
  have hTm:∀n,MeasurableSet (T n):=fun n=>MeasurableSet.iUnion fun m=>MeasurableSet.iUnion fun (_:n ≤ m)=>hE.diff (hU m)
  have hTE:∀n,T n⊆E:=by
    intro n x hx
    obtain ⟨m,hm,hx⟩:=Set.mem_iUnion₂.mp hx
    exact hx.1
  have hTanti:Antitone T:=by
    intro n m hnm x hx
    obtain ⟨i,hi,hiX⟩:=Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,hnm.trans hi,hiX⟩
  have hZero:volume (⋂n,T n)=0:=by
    have H:∀ᵐ x:ℝ ∂volume,x∉⋂n,T n:=by
      filter_upwards [hAE] with x hX hMem
      have hxE:=hTE 0 (Set.mem_iInter.mp hMem 0)
      obtain ⟨n,hn⟩:=eventually_atTop.mp (hX hxE)
      obtain ⟨m,hm,hx⟩:=Set.mem_iUnion₂.mp (Set.mem_iInter.mp hMem n)
      exact hx.2 (hn m hm)
    simpa only [ae_iff,not_not] using H
  have hTf:∃n,volume (T n)≠∞:=⟨0,ne_top_of_le_ne_top hEf (measure_mono (hTE 0))⟩
  have hLim:=tendsto_measure_iInter_atTop (μ:=volume) (fun n=>(hTm n).nullMeasurableSet) hTanti hTf
  rw [hZero] at hLim
  obtain ⟨n,hn⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds he))
  exact ⟨n,(measure_mono (fun x hx=>Set.mem_iUnion₂.mpr ⟨n,le_rfl,hx⟩)).trans_lt (hn n le_rfl)⟩

theorem branchGoodMesh_cover {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){s eps:ℝ}(he:0 < eps)
    (L:Finset (ℝ×ℝ))(hL:∀p∈L,branchGap (fun x=>f x-s*x) p.1 p.2)
    (ω:ℝ≥0∞)(hω:0 < ω):
    ∃n,volume (branchContact (fun y=>f y-s*y)\gapClosedUnion (branchGoodMesh f s eps L n)) < ω:=by
  let C:=branchContact (fun y=>f y-s*y)
  have hC:IsCompact C:=branchContact_compact (hf.continuous.sub (continuous_const.mul continuous_id))
  exact eventual_coverage_measure hC.measurableSet hC.measure_lt_top.ne
    (fun n=>gapClosedUnion (branchGoodMesh f s eps L n))
    (fun n=>(gapClosedUnion_closed _).measurableSet) (branchGoodMesh_ae_eventually hf he L hL) ω hω

end
end R339.CSWZ
