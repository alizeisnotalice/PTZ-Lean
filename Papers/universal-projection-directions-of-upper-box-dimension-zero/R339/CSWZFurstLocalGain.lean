import R339.CSWZFurstPathState
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual local gain paid by consecutive direction cardinalities,
with common direction hypothesis discharged by the preceding
uniform coarse shadings. -/
theorem regular_step_local_gain {k m j n l M N:ℕ}(hln:l≤n)(he:j-n=l)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{t γ C:ℝ}(hC:1≤C)
    (R:FurstRegularStep k m j n l M N P S t γ C)(q:Param (k+m))(hq:q∈R.split.Q)
    (b u κ:ℝ)(hb:0<b)(hu:0≤u)(hκ:0≤κ)(hκu:u≤b*κ)
    (hReady:regularStepLoss (k+m) N t*C^2≤(dyScale l)^(-b))
    (hCommon:RegularCommonAt k m l t γ u b)
    (gNext:Lattice (k*m))(Hnext Mnext:ℕ)(hHnext:0<Hnext)(hMnext:0<Mnext)
    (hNext:Hnext≤((R.split.T q).filter fun v=>directionParent n l v=gNext).card)
    (hNextSize:R.split.Mc≤stickyDirectionLoss N*Hnext*Mnext):
    let Fz:ℝ:=(affineGridFamily (j-n) (zoomPoints n q (R.split.W q)) (zoomShadings n q (R.split.Z q))).card
    (dyScale l)^(-u)*((R.split.Mz q:ℝ)/(Mnext:ℝ))^κ ≤
      2*(stickyDirectionLoss N:ℝ)^κ*(Fz/(R.split.Mz q:ℝ)):=by
  let D:=R.split
  let U:=(D.T q).image (directionParent n l)
  let Pz:=zoomPoints n q (D.W q)
  let Sz:=zoomShadings n q (D.Z q)
  let Fz:ℝ:=(affineGridFamily l Pz Sz).card
  have hMz:=D.Mz_pos q hq
  have hDa:∀p∈D.W q,D.Z q p⊆U:=by
    intro p hp v hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hv)
    change directionParent j (j-n) w∈U
    rw [he,←directionParent_nested hln]
    exact Finset.mem_image_of_mem _ (D.fine_parent q hq p hp w hw)
  have hDcnt:U.card*D.L=D.Mc:=by
    have H:=(direction_uniform_parent_count (D.T q) D.L (D.T_uniform q hq)).symm.trans (D.T_card q hq)
    exact (Nat.mul_comm _ _).trans H
  have hDN:U.card≤stickyDirectionLoss N*Mnext:=by
    have hHL:Hnext≤D.L:=by
      have hg:gNext∈U:=by
        have Hpos:0<((D.T q).filter fun v=>directionParent n l v=gNext).card:=hHnext.trans_le hNext
        obtain ⟨v,hv⟩:=Finset.card_pos.mp Hpos
        exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
      exact hNext.trans_eq (D.T_uniform q hq gNext hg)
    apply Nat.le_of_mul_le_mul_right _ D.L_pos
    rw [hDcnt]
    exact hNextSize.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHL)).trans_eq (by ring))
  have hSz:∀v∈Pz,Sz v⊆U∧(Sz v).card=D.Mz q:=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    change D.Z q (q+dyScale n•zoomMap n q p)⊆U∧(D.Z q (q+dyScale n•zoomMap n q p)).card=D.Mz q
    rw [zoomMap_inv]
    exact ⟨hDa p hp,D.Z_card q hq p hp⟩
  have hPzReg:RegularGridSupport l Pz t ((dyScale l)^(-b)):=by
    have H:=R.zoom_regular q hq
    rw [he] at H
    exact regularGridSupport_mono hReady H
  obtain ⟨v,hv⟩:=hPzReg.1
  have hMzU:D.Mz q≤U.card:=by
    rw [←(hSz v hv).2]
    exact Finset.card_le_card (hSz v hv).1
  have hU:U.Nonempty:=Finset.card_pos.mp (hMz.trans_le hMzU)
  have hUdir:∀v∈U,∀i,|gridCenter (dyScale l) v i|≤1:=by
    intro v hv i
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    have H:=snap_unit (dyScale_pos l) (R.coarse_dir q hq w hw) i
    change |snap (dyScale l) (gridCenter (dyScale n) w) i|≤1
    exact abs_le.mpr ⟨by linarith [H.1],H.2⟩
  have hUSp:=direction_uniform_parent_spread hln (D.T q) D.L D.L_pos γ ((furstLoss N:ℝ)*C)
    (mul_nonneg (by positivity) (by linarith)) (D.T_uniform q hq) (D.T_spread q hq)
  have hUSp':directionGridSpread l U γ ((dyScale l)^(-b)):=by
    have hKA: (furstLoss N:ℝ)≤regularStepLoss (k+m) N t:=(regularStepLoss_bounds (k+m) N t).2.2.2.2.2.1
    have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hC)]
    exact directionGridSpread_mono_constant ((mul_le_mul hKA hCsq (by linarith) (by linarith)).trans hReady) hUSp
  have hGood: (dyScale l)^b*(U.card:ℝ)≤D.Mz q→(D.Mz q:ℝ)*(dyScale l)^(-u)/2≤Fz:=
    fun hFrac=>hCommon Pz hPzReg U hU hUdir hUSp' (D.Mz q) hMz hFrac Sz hSz
  have hTrivN:D.Mz q≤(affineGridFamily l Pz Sz).card:=by
    rw [←(hSz v hv).2]
    exact affineGridFamily_shading_lower hv
  have hTriv:(D.Mz q:ℝ)≤Fz:=by unfold Fz;exact_mod_cast hTrivN
  have hGain:=telescoping_projection_gain (δ:=dyScale l) (b:=b) (u:=u) (κ:=κ) (M:=(D.Mz q:ℝ)) (Mnext:=(Mnext:ℝ))
    (K:=(stickyDirectionLoss N:ℝ)) (D:=(U.card:ℝ)) (F:=Fz)
    (dyScale_pos l) (dyScale_le_one l) hb hu hκ hκu (by exact_mod_cast hMz) (by exact_mod_cast hMnext)
    (by unfold stickyDirectionLoss furstLoss;positivity) (by exact_mod_cast hMzU) (by exact_mod_cast hDN) hTriv hGood
  dsimp only
  rw [he]
  exact hGain

end
end R339.CSWZ
