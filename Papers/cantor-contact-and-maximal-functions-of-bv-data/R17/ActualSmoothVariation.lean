import R17.ActualDyadicBadBudget
import R17.ActualHistoryCombine
import R17.FiniteDirectionNet

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3500000

lemma smooth_compact_lipschitz {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g):
    ∃K:ℝ≥0,LipschitzWith K g:=by
  obtain ⟨B,hB,hBd⟩:=contDiff_derivative_bounded hg hgc
  refine ⟨⟨B,hB⟩,lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by norm_num)) ?_⟩
  intro x
  exact_mod_cast hBd x

lemma smooth_compact_coordinate_enclosure {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hgc:HasCompactSupport g) {s₀:ℝ} (hs:0<s₀):
    ∃B:ℕ,Function.support g⊆coordinateBox d (s₀*(B:ℝ)):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hgc.isBounded
  obtain ⟨B,hB⟩:=exists_nat_gt (max 1 (R/s₀))
  refine ⟨B,?_⟩
  intro x hx i
  have HH:‖x‖≤R:=by simpa using hR (subset_tsupport _ hx)
  exact (PiLp.norm_apply_le x i).trans (HH.trans
    (((div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hB)).le.trans_eq (mul_comm _ _)))

/-- Actual complete finite-smooth variation theorem for every full
dyadic band collection, uniform in all mesh scales, input support,
number of levels, and all apertures in the prescribed compact range.
The finite net is chosen before the function, and all actual gradient
densities, Markov probabilities, receiver measures, integration by parts
and signed maxima are constructed without analytic bridge assumptions. -/
theorem actual_smooth_dyadic_variation (n:ℕ) (hd:2≤n+1) {amin A:ℝ}
    (hamin:0<amin) (hA:amin≤A):
    let L:=2*A+4
    ∃C:ℝ,0<C ∧ ∀α:ℝ,amin≤α→α≤A→
      ∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀s₀:ℝ,0<s₀→∀N:ℕ,
      (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ N L N)
        (2*dyadicRadius s₀ N L 0)) α g) x‖ ∂volume)≤C*(∫x,‖gradient g x‖ ∂volume):=by
  let d:=n+1
  let L:ℝ:=2*A+4
  let τ:ℝ:=1/40
  have hτ:0<τ:=by norm_num [τ]
  have hτmax:τ≤1/40:=le_rfl
  have hLp:0<L:=by unfold L;linarith
  have hL:1≤L:=by unfold L;linarith
  have hL':2*A+4≤L:=le_rfl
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
  obtain ⟨Cbad,hCbad,HB⟩:=actualDyadicBadBudget (I:=I) n hd hamin hA hL hL' hτ hτmax
  let γ:=apertureConeGamma d
  have hγ:0<γ:=by unfold γ apertureConeGamma apertureConeEps;positivity
  let Csp:=spatialBudgetConstant d A τ
  have hCsp:0 ≤ Csp:=spatialBudgetConstant_nonneg d A τ
  let C:= (Csp+(1+γ)*Cbad+1)/γ
  have hC:0<C:=div_pos (by linarith [mul_nonneg (show 0≤1+γ by linarith) hCbad]) hγ
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc s₀ hs N
  have hα:0≤α:=hamin.le.trans hαmin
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
  let G:=dyadicG s₀ N L α g
  let H:=dyadicH s₀ N g
  let W:=dyadicW s₀ N L α g
  let v:=finerDiameter G H W N
  have hGL:∀k,LipschitzWith K (G k):=fun k=>signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hHL:∀k,LipschitzWith K (H k):=fun k=>bumpAverage_lipschitz _ hLip hgc
  have hWL:∀k,LipschitzWith K (W k):=fun k=>signedBand_lipschitz hLip isCompact_singleton (Set.singleton_nonempty _) hα
  have hGC:∀k,HasCompactSupport (G k):=fun k=>signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k)
    hg.continuous hgc (dyadicBand_nonempty hs hLp N k) hα (by linarith [dyadicRadius_pos hs hLp N k])
    (fun r hr=>⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  have hHC:∀k,HasCompactSupport (H k):=fun k=>bumpAverage_compact _ hgc
  have hWC:∀k,HasCompactSupport (W k):=by
    intro k
    exact signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hg.continuous hgc (Set.singleton_nonempty _) hα
      (by linarith [dyadicRadius_pos hs hLp N k]) (by
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨by linarith [dyadicRadius_pos hs hLp N k],le_rfl⟩)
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
      have H1:=max_increment_shared ((dyadicW_previous hα hg.continuous N k x hk0 hs hLp).trans
        (blockMaximum_ge G hlt le_rfl x)) (dyadicW_current hs hLp hα hg.continuous N k x)
        ((le_abs_self _).trans HH.2)
      rw [abs_of_nonneg H1.1]
      exact H1.2
  let V:=∫x,‖gradient g x‖ ∂volume
  have hV:0 ≤ V:=integral_nonneg fun _=>norm_nonneg _
  have Hsp:=actualDyadicSpatialBudget hs hLp hL' hα hαA hd0 hg hgc hLip N B hBox hM e₀ he₀ hτ hτmax z₀ lab U hU hUm ν hν
  have Hbad:=HB α hαmin hαA hg hgc hLip hs M N B hBox hM e₀ he₀ z₀ lab U hU hUm ν hν e i0 he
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
  rw [dyadicG_fullBand hs hLp hα hg.continuous N] at H3
  change _≤C*V
  apply (mul_le_mul_left hγ).mp
  refine H3.trans ?_
  have heq:γ*(C*V)=(Csp+(1+γ)*Cbad+1)*V:=by unfold C;field_simp [hγ.ne']
  rw [heq]
  linarith [hV]

/-- Symmetric dyadic exhaustion [2^-N,2^(N+1)], the exact compact
intervals used by the all-radius BV limit receiver. -/
theorem actual_smooth_symmetric_variation (n:ℕ) (hd:2≤n+1) {amin A:ℝ}
    (hamin:0<amin) (hA:amin≤A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,amin≤α→α≤A→∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀N:ℕ,(∫x,‖gradient (signedBand (Set.Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))) α g) x‖ ∂volume)≤
        C*(∫x,‖gradient g x‖ ∂volume):=by
  obtain ⟨C,hC,H⟩:=actual_smooth_dyadic_variation n hd hamin hA
  refine ⟨C,hC,?_⟩
  intro α ha hαA g hg hgc N
  let L:ℝ:=2*A+4
  have hL:0<L:=by unfold L;linarith
  let s₀:=L*((2:ℝ)^N)⁻¹
  have hs:0<s₀:=mul_pos hL (inv_pos.mpr (by positivity))
  have H1:=H α ha hαA g hg hgc s₀ hs (2*N)
  have hlo:dyadicRadius s₀ (2*N) L (2*N)=((2:ℝ)^N)⁻¹:=by
    unfold dyadicRadius forwardScale s₀
    field_simp [hL.ne'] <;> ring
  have hup:2*dyadicRadius s₀ (2*N) L 0=(2:ℝ)^(N+1):=by
    unfold dyadicRadius forwardScale s₀
    rw [pow_zero,div_one,show 2*N=N+N by omega,pow_add,pow_succ]
    field_simp [hL.ne'] <;> ring
  change (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ (2*N) L (2*N))
    (2*dyadicRadius s₀ (2*N) L 0)) α g) x‖ ∂volume)≤_ at H1
  rw [hlo,hup] at H1
  exact H1

end
end R17
