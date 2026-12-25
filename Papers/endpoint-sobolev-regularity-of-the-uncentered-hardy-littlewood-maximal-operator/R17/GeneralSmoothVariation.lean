import R17.GeneralDyadicBadBudget
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3500000
theorem general_smooth_dyadic_variation (n:ℕ) (hd:2≤n+1) {B0 ρ δ:ℝ}
    (hB0:0≤B0) (hρ:0<ρ) (hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ),
      ∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀s₀:ℝ,0<s₀→∀N:ℕ,∀sch:GeneralBandSchedule s₀ N 6,
      (∫x,‖gradient (blockMaximum (generalDyadicG F0 sch g) 0 N) x‖ ∂volume)≤C*(∫x,‖gradient g x‖ ∂volume):=by
  let d:=n+1
  let L:ℝ:=6
  let τ:ℝ:=1/40
  have hτ:0<τ:=by norm_num [τ]
  have hτmax:τ≤1/40:=le_rfl
  have hLp:0<L:=by unfold L;norm_num
  have hL:1≤L:=by unfold L;norm_num
  have hL':6≤L:=le_rfl
  have hd0:0<d:=by dsimp [d];omega
  obtain ⟨S,hS,hnet⟩:=finite_unit_net (d:=d) (δ:=τ/16) (by positivity)
  let I:=↥S
  letI:Fintype I:=inferInstance
  letI:DecidableEq I:=Classical.decEq I
  letI:Nonempty I:=hS.to_subtype
  let iref:I:=Classical.choice (inferInstance:Nonempty I)
  let lab:I→X d:=fun i=>i.1.1
  have hlab:∀i,‖lab i‖=1:=fun i=>by simpa [lab,mem_sphere,dist_zero_right] using i.1.property
  let i0:Fin d:=⟨0,hd0⟩
  choose e he using (fun i:I=>basis_with_unit_direction (lab i) (hlab i) i0)
  let e₀:=lab iref
  have he₀:‖e₀‖=1:=hlab iref
  obtain ⟨Cbad,hCbad,HB⟩:=generalDyadicBadBudget (I:=I) n hd hB0 hρ hδ hL hL' hτ hτmax
  let γ:=generalEta d
  have hγ:0<γ:=by unfold γ generalEta;positivity
  let Csp:=generalSpatialBudgetConstant d B0 τ
  have hCsp:0 ≤ Csp:=generalSpatialBudgetConstant_nonneg d B0 τ
  let C:= (Csp+(1+γ)*Cbad+1)/γ
  have hC:0<C:=div_pos (by linarith [mul_nonneg (show 0≤1+γ by linarith) hCbad]) hγ
  refine ⟨C,hC,?_⟩
  intro I0 _ _ _ F0 g hg hgc s₀ hs N sch
  obtain ⟨K,hLip⟩:=smooth_compact_lipschitz hg hgc
  obtain ⟨B,hBox⟩:=smooth_compact_coordinate_enclosure hgc hs
  obtain ⟨M,hM⟩:=exists_nat_gt ((B:ℝ)+30*(2:ℝ)^N)
  let z₀:LatticeIndex d M:=⟨fun _=>0,gridBox_mem.mpr (fun _=>by constructor <;> omega)⟩
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  have hΘ:∀k z,‖Θ k z‖=1:=by
    intro k z
    unfold Θ preferredDirection θ forwardDirection
    exact gridDirection_unit e₀ he₀ _ _ _
  choose ν hν' using (fun k z=>hnet (Θ k z) (hΘ k z))
  have hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16:=fun k z=>by rw [norm_sub_rev];exact hν' k z
  let u:Fin (N+1)×I→ℝ:=pointMass (timeTag N 0,iref)
  have hu:∀a,0 ≤ u a:=pointMass_nonneg _
  have hum:∑a,u a=1:=pointMass_sum _
  have hu0:∀a,0<a.1.val→u a=0:=by
    intro a ha
    unfold u pointMass
    have h:a≠(timeTag N 0,iref):=by
      intro hh
      have H:a.1.val=(timeTag N 0).val:=congrArg (fun a:Fin (N+1)×I=>a.1.val) hh
      rw [timeTag_val (Nat.zero_le N)] at H
      omega
    simp [h]
  let U:=labelProjection u
  have hU:∀i,0 ≤ U i:=fun i=>sum_nonneg fun j _=>hu (j,i)
  have hUm:∑i,U i=1:=(labelProjection_mass u).trans hum
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (forwardScale_pos hs N k) τ z₀ lab _ _ _ i j
  let G:=generalDyadicG F0 sch g
  let H:=dyadicH s₀ N g
  let W:=generalDyadicW F0 sch g
  let v:=finerDiameter G H W N
  have hGL:∀k,LipschitzWith K (G k):=fun k=>generalFiniteBand_lipschitz F0 hρ.le hLip (sch.compact k) (sch.nonempty k)
  have hHL:∀k,LipschitzWith K (H k):=fun k=>bumpAverage_lipschitz _ hLip hgc
  have hWL:∀k,LipschitzWith K (W k):=fun k=>generalFiniteBand_lipschitz F0 hρ.le hLip isCompact_singleton (Set.singleton_nonempty _)
  have hGC:∀k,HasCompactSupport (G k):=fun k=>generalFiniteBand_compactSupport F0 hρ.le
    (Rmax:=2*dyadicRadius s₀ N L k) hg.continuous hgc (sch.compact k) (sch.nonempty k)
    (by linarith [dyadicRadius_pos hs hLp N k])
    (fun r hr=>⟨sch.positive hs hLp k hr,sch.upper k hr⟩)
  have hHC:∀k,HasCompactSupport (H k):=fun k=>bumpAverage_compact _ hgc
  have hWC:∀k,HasCompactSupport (W k):=by
    intro k
    exact generalFiniteBand_compactSupport F0 hρ.le (Rmax:=2*dyadicRadius s₀ N L k)
      hg.continuous hgc isCompact_singleton (Set.singleton_nonempty _)
      (by linarith [dyadicRadius_pos hs hLp N k]) (by
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨sch.positive hs hLp k (sch.current k),sch.upper k (sch.current k)⟩)
  have hvI:∀k,Integrable (v k) volume:=fun k=>finerDiameter_integrable G H W N k
    (fun l=>(hGL l).continuous.measurable) (fun l=>(hHL l).continuous.measurable) (fun l=>(hWL l).continuous.measurable)
    (fun l=>(hGL l).continuous.integrable_of_hasCompactSupport (hGC l))
    (fun l=>(hHL l).continuous.integrable_of_hasCompactSupport (hHC l))
    (fun l=>(hWL l).continuous.integrable_of_hasCompactSupport (hWC l))
  have hv0:∀k x,0 ≤ v k x:=finerDiameter_nonneg G H W N
  have hv:∀i k,i≤k→k≤N→∀x,|blockIncrement G H i k x|≤v k x:=by
    intro i k hik hk x
    have HH:=finerDiameter_bound_current G H W N k hk x
    unfold blockIncrement
    by_cases he:k=i
    · rw [if_pos he,he,blockMaximum_self]
      simpa [v,he] using HH.1
    · rw [if_neg he]
      have hlt:i≤k-1:=by omega
      have hk0:0<k:=by omega
      have HB:=blockMaximum_succ G hlt x
      rw [show k-1+1=k by omega] at HB
      rw [HB]
      have H1:=max_increment_shared ((generalDyadicW_previous F0 hρ.le sch hg.continuous hk0 hk x).trans
        (blockMaximum_ge G hlt le_rfl x)) (generalDyadicW_current F0 hρ.le sch hg.continuous k x)
        ((le_abs_self _).trans HH.2)
      rw [abs_of_nonneg H1.1]
      exact H1.2
  let V:=∫x,‖gradient g x‖ ∂volume
  have hV:0 ≤ V:=integral_nonneg fun _=>norm_nonneg _
  have Hsp:=generalDyadicSpatialBudget F0 sch hB0 hs hLp hL' hρ.le hd0 hg hgc hLip B hBox hM e₀ he₀ hτ hτmax z₀ lab U hU hUm ν hν
  have Hbad:=HB F0 hg hgc hLip hs M N B sch hBox hM e₀ he₀ z₀ lab U hU hUm ν hν e i0 he
  have Hsp':(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν U k x*
      (‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ENNReal.ofReal (Csp*V):=Hsp
  have H1:=gridHistory_spatial_integrals_bound N s (forwardScale_pos hs N) (forwardScale_half s₀ N)
    hτ z₀ lab Θ ν hν u hu hu0 hum H v hv0 (mul_nonneg hCsp hV) Hsp'
  have H2:=gridHistory_bad_integrals_bound N s hτ z₀ lab Θ ν u hu hum G γ (mul_nonneg hCbad hV) Hbad
  have Htotal:=finite_history_variation N P u hu hu0 hum hP hPL G H hGL hHL hGC hHC lab hlab v hvI hv0 hv hγ.le
  have H3:γ*(∫x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤(Csp+(1+γ)*Cbad)*V:=by
    refine Htotal.trans ?_
    have HH:=add_le_add H1 (mul_le_mul_of_nonneg_left H2 (show 0≤1+γ by linarith))
    exact HH.trans_eq (by ring)
  change _≤C*V
  apply (mul_le_mul_left hγ).mp
  refine H3.trans ?_
  have heq:γ*(C*V)=(Csp+(1+γ)*Cbad+1)*V:=by unfold C;field_simp [hγ.ne']
  rw [heq]
  linarith [hV]


end
end R17
