import R339.CSWZStickySlabBudget
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def WeightedABCAt (k m l:ℕ)(α β γ χ:ℝ):Prop:=
  ∀ (A:Finset (Param k)),A.Nonempty → GridPoints (dyScale l) A →
  (∀x∈A,∀i,|x i| ≤ 1) → (A.card:ℝ) ≤ (dyScale l)^(-α) →
  ∀ (Y:Finset (Param m)),Y.Nonempty → GridPoints (dyScale l) Y →
  (∀x∈Y,∀i,|x i| ≤ 1) → DiscreteFrostman Y (dyScale l) β ((dyScale l)^(-χ)) →
  ∀ {I:Type} [DecidableEq I] (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
  F.Nonempty → ∀w:I→ℝ,(∀i∈F,0 ≤ w i) → (∑i∈F,w i=1) → (∀i∈F,∀a,|center i a| ≤ 1) →
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale l) →
  WeightedIndexedLiteralSpread l cells F w γ ((dyScale l)^(-χ)) →
  ∃i∈F,∀G⊆A×ˢY,(dyScale l)^χ*(A.card:ℝ)*Y.card ≤ G.card →
    (dyScale l)^(-χ)*(A.card:ℝ) ≤ (projectionCoverCount (dyScale l) (G.image (fun p=> p.1+slopeApply (center i) p.2)):ℝ)

theorem weighted_ABC_at_exists {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E]
    [BorelSpace E][SecondCountableTopology E][CompleteSpace E][FiniteDimensional ℝ E]
    {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,WeightedABCAt k m j α β γ χ:=
  actual_weighted_indexed_ABC hd hk hm frame α β γ hα hαk hβ hβm hγ hγ1

/-- Actual heavy-rectangle to arbitrary-G contradiction.
The hypotheses here are the explicit scalar packing budgets:
all are supplied in the actual sticky self-improvement proof.
Every set, weight, graph, grid, normalization, and selection is
constructed from the original finite supports. -/
theorem sticky_ABC_from_budgets {I:Type}{k m j n:ℕ}(hn:n ≤ j)
    (P0:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(hμ:∀p∈P0,0 ≤ μ p)(hBox:∀p∈P0,p∈unitCube (k+m))
    (F:Finset I)(w:I→ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)(Q:I→Finset (Param (k+m)))
    (θ0:Param (k*m))(center:I→Param (k*m))(cells:I→Set (Param (k*m)))
    (hCenter:∀i∈F,∀a,|relativeDirection (dyScale n) θ0 (center i) a| ≤ 1)
    (hCell:∀i∈F,∀θ∈cells i,dist θ (relativeDirection (dyScale n) θ0 (center i)) ≤ dyScale (j-n))
    (α β γ χ D c N U Bmicro Bcoarse Amax Ymax Ynum:ℝ)
    (hc:0 < c)(hN:0 < N)(hU:0 < U)(hBm:0 < Bmicro)(hBc:0 < Bcoarse)(hYm:0 < Ymax)(hD:0 ≤ D)
    (hSpread:WeightedIndexedLiteralSpread (j-n) cells F w γ D)
    (hABC:WeightedABCAt k m (j-n) α β γ χ)
    (hInter:∀i∈F,c ≤ finiteMass (P0∩Q i) μ)
    (hRectN:((P0.image (rectCode θ0 (dyScale n) (dyScale (j-n)))).card:ℝ) ≤ N)
    (hGlobal:(projectionCoverCount (dyScale j) (P0.image (coordinateProjection θ0)):ℝ) ≤ U)
    (hMicro:∀v,finiteMass (rectCell P0 θ0 (dyScale j) (dyScale (j-n)) v) μ ≤ Bmicro)
    (hCoarse:∀v,finiteMass (rectCell P0 θ0 (dyScale n) (dyScale (j-n)) v) μ ≤ Bcoarse)
    (hAmax:∀u,(projectionCoverCount (dyScale j) ((referenceSlab P0 θ0 (dyScale n) u).image (coordinateProjection θ0)):ℝ) ≤ Amax)
    (hDirAmax:∀i∈F,∀u,(projectionCoverCount (dyScale j) ((referenceSlab (Q i) θ0 (dyScale n) u).image (coordinateProjection (center i))):ℝ) ≤ Amax)
    (hYmax:∀u,∀H⊆P0.image (rectCode θ0 (dyScale n) (dyScale (j-n))),(stickyYSet H (dyScale (j-n)) u).card ≤ Ymax)
    (hYnum:∀u,∀H⊆P0.image (rectCode θ0 (dyScale n) (dyScale (j-n))),∀x r,dyScale (j-n) ≤ r →
      (((stickyYSet H (dyScale (j-n)) u).filter fun y=> y∈ball x r).card:ℝ) ≤ Ynum*r^β)
    (hAsize:Amax ≤ (dyScale (j-n))^(-α))
    (hYfrost:Ynum ≤ (dyScale (j-n))^(-χ)*(c^2/(4*N*U*Bmicro)/(2*Bcoarse)))
    (hDir:D*(2*Ymax*Bcoarse)/(c^2/(4*N*U*Bmicro)) ≤ (dyScale (j-n))^(-χ))
    (hGsize:(dyScale (j-n))^χ*Amax*Ymax ≤ c^2/(4*N*U*Bmicro)/(2*Bmicro))
    (hGproj:((2*m+7:ℕ):ℝ)^k*Amax < (dyScale (j-n))^(-χ)*(c^2/(4*N*U*Bmicro)/(2*Bmicro)/Ymax)):
    False:=by
  classical
  let δ:=dyScale j
  let Δ:=dyScale n
  let s:=dyScale (j-n)
  let h:=c/(2*N)
  let g:=c^2/(4*N*U*Bmicro)
  let H:=stickyHeavyRects F w μ P0 Q θ0 Δ s h
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hg:0 < g:=by unfold g;positivity
  have hh:0 < h:=by unfold h;positivity
  have hδE:Δ⁻¹*δ=s:=by
    change (dyScale n)⁻¹*dyScale j=_
    conv_lhs=> rw [show j=n+(j-n) by omega,dyScale_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (dyScale_pos n).ne',one_mul]
  have hHsub:H⊆P0.image (rectCode θ0 Δ s):=Finset.filter_subset _ _
  have hInterAvg:c ≤ ∑i∈F,w i*finiteMass (P0∩Q i) μ:=by
    calc
      _=(∑i∈F,w i)*c:=by rw [hMass,one_mul]
      _=∑i∈F,w i*c:=Finset.sum_mul _ _ _
      _ ≤ _:=Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (hInter i hi) (hW i hi)
  have hLight:((P0.image (rectCode θ0 Δ s)).card:ℝ)*h ≤ c/2:=by
    refine (mul_le_mul_of_nonneg_right hRectN hh.le).trans_eq ?_
    unfold h
    field_simp [hN.ne']  <;>  ring
  have hHeavy:c/2 ≤ ∑v∈H,stickyRectAvg F w μ P0 Q θ0 Δ s v:=
    sticky_heavy_rect_mass F w μ P0 Q θ0 Δ s h c hInterAvg hLight hh.le
  have hLower:∀v∈H,h/Bmicro ≤ (projectionCoverCount δ ((rectCell P0 θ0 Δ s v).image (coordinateProjection θ0)):ℝ):=by
    intro v hv
    have H1:=heavy_rect_mass_reference F w hW hMass μ P0 Q hμ θ0 Δ s h v hv
    have H2:=rect_mass_le_micro_code P0 μ θ0 δ Δ s v Bmicro hμ hMicro
    apply (div_le_iff₀ hBm).mpr
    exact (H1.le.trans H2)
  have hSlabs:=sticky_heavy_slab_count P0 θ0 j n hn s H (h/Bmicro) hLower
  have hSlabBound:((H.image Prod.fst).card:ℝ) ≤ U*Bmicro/h:=by
    apply (le_div_iff₀ hh).mpr
    calc
      _=(h/Bmicro*((H.image Prod.fst).card:ℝ))*Bmicro:=by field_simp [hBm.ne'];ring
      _≤_:=mul_le_mul_of_nonneg_right (hSlabs.trans hGlobal) hBm.le
  obtain ⟨u,hu,hSlab0⟩:=sticky_select_heavy_slab F w μ P0 Q θ0 Δ s H (c/2) (U*Bmicro/h) (by linarith) (by positivity) hHeavy hSlabBound
  have hSlab:g ≤ ∑i∈F,w i*finiteMass (selectedHeavySlab P0 (Q i) θ0 Δ s H u) μ:=by
    convert hSlab0 using 1
    unfold g h
    field_simp [hN.ne',hU.ne',hBm.ne',hc.ne']  <;>  ring
  let A:=stickyXSet P0 θ0 δ Δ u
  let Y:=stickyYSet H s u
  let f:=fun i=> finiteMass (selectedHeavySlab P0 (Q i) θ0 Δ s H u) μ
  have hYcard:(Y.card:ℝ) ≤ Ymax:=hYmax u H hHsub
  have hAcard:(A.card:ℝ) ≤ Amax:=by unfold A;rw [stickyX_card P0 θ0 hδ hΔ u];exact hAmax u
  have hf:∀i∈F,f i ≤ Ymax*Bcoarse:=by
    intro i hi
    have H1:=heavy_slab_mass_bound P0 (Q i) μ hμ θ0 Δ s hs H u Bcoarse hCoarse
    exact H1.trans ((mul_le_mul_of_nonneg_left hYcard hBc.le).trans_eq (mul_comm _ _))
  let T:=F.filter fun i=> g/2 ≤ f i
  have hTM:g/(2*(Ymax*Bcoarse)) ≤ finiteMass T w:=
    weighted_popular_threshold F w f hW hMass g (Ymax*Bcoarse) hg (mul_pos hYm hBc) hSlab hf
  have hMassT:0 < finiteMass T w:=(by positivity:0 < g/(2*(Ymax*Bcoarse))).trans_le hTM
  have hTN:T.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    unfold finiteMass at hMassT
    rw [he,Finset.sum_empty] at hMassT
    exact hMassT.false
  have hTF:T⊆F:=Finset.filter_subset _ _
  let w1:=fun i=> w i/finiteMass T w
  have hw1:∀i∈T,0 ≤ w1 i:=fun i hi=> div_nonneg (hW i (hTF hi)) hMassT.le
  have hw1M:∑i∈T,w1 i=1:=by unfold w1;rw [←Finset.sum_div];exact div_self hMassT.ne'
  have hS1:D/finiteMass T w ≤ s^(-χ):=by
    calc
      _ ≤ D/(g/(2*(Ymax*Bcoarse))):=div_le_div_of_nonneg_left hD (by positivity) hTM
      _=D*(2*Ymax*Bcoarse)/g:=by rw [div_div_eq_mul_div];ring
      _ ≤ _:=hDir
  have hSp1:WeightedIndexedLiteralSpread (j-n) cells T w1 γ (s^(-χ)):=
    weightedIndexedSpread_mono_constant hS1 (weighted_indexed_restrict cells F T w γ D hTF hMassT hSpread)
  have hGsub:∀i∈T,stickyGraph P0 (Q i) θ0 δ Δ s H u⊆A×ˢY:=fun i hi=> graph_subset_product _ _ _ _ _ _ _ _
  have hGL:∀i∈T,g/(2*Bmicro) ≤ ((stickyGraph P0 (Q i) θ0 δ Δ s H u).card:ℝ):=by
    intro i hi
    have H1:=graph_mass_lower P0 (Q i) μ θ0 hδ hΔ hs H u Bmicro hμ hMicro
    apply (div_le_iff₀ (by positivity:0 < 2*Bmicro)).mpr
    have H2:g/2 ≤ f i:=(Finset.mem_filter.mp hi).2
    change f i ≤ _ at H1
    linarith only [H1,H2]
  have hYlower:g/(2*Bcoarse) ≤ (Y.card:ℝ):=by
    obtain ⟨i,hi⟩:=hTN
    have H1:=heavy_slab_mass_bound P0 (Q i) μ hμ θ0 Δ s hs H u Bcoarse hCoarse
    have H2:g/2 ≤ f i:=(Finset.mem_filter.mp hi).2
    change f i ≤ Bcoarse*Y.card at H1
    apply (div_le_iff₀ (by positivity:0 < 2*Bcoarse)).mpr
    linarith only [H1,H2]
  have hAlower:g/(2*Bmicro)/Ymax ≤ (A.card:ℝ):=by
    obtain ⟨i,hi⟩:=hTN
    have H1:((stickyGraph P0 (Q i) θ0 δ Δ s H u).card:ℝ) ≤ (A.card:ℝ)*(Y.card:ℝ):=by
      exact_mod_cast (Finset.card_le_card (hGsub i hi)).trans_eq (Finset.card_product _ _)
    apply (div_le_iff₀ hYm).mpr
    exact (hGL i hi).trans (H1.trans (mul_le_mul_of_nonneg_left hYcard (Nat.cast_nonneg _)))
  have hAN:A.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0 < g/(2*Bmicro)/Ymax by positivity).trans_le hAlower)
  have hYN:Y.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0 < g/(2*Bcoarse) by positivity).trans_le hYlower)
  have hYF:DiscreteFrostman Y s β (s^(-χ)):=by
    intro x r hr
    exact (hYnum u H hHsub x r hr).trans ((mul_le_mul_of_nonneg_right hYfrost (Real.rpow_nonneg (hs.trans_le hr).le _)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYlower (Real.rpow_nonneg hs.le _)) (Real.rpow_nonneg (hs.trans_le hr).le _)).trans_eq (by ring)))
  have hAb:∀x∈A,∀i,|x i| ≤ 1:=fun x hx i=> abs_le.mpr ⟨by linarith [(stickyX_box hn P0 θ0 u x hx i).1],(stickyX_box hn P0 θ0 u x hx i).2⟩
  have hYb:∀x∈Y,∀i,|x i| ≤ 1:=fun x hx i=> abs_le.mpr ⟨by linarith [(stickyY_box P0 hBox θ0 Δ s hs u H hHsub x hx i).1],(stickyY_box P0 hBox θ0 Δ s hs u H hHsub x hx i).2⟩
  obtain ⟨i,hi,hABCi⟩:=hABC A hAN (stickyX_grid hn P0 θ0 u) hAb (hAcard.trans hAsize) Y hYN (stickyY_grid H s u) hYb hYF (I:=I)
    (fun i=> relativeDirection Δ θ0 (center i)) cells T hTN w1 hw1 hw1M
    (fun i hi=> hCenter i (hTF hi)) (fun i hi=> hCell i (hTF hi)) hSp1
  let G:=stickyGraph P0 (Q i) θ0 δ Δ s H u
  have hGlarge:s^χ*(A.card:ℝ)*Y.card ≤ G.card:=
    (mul_le_mul (mul_le_mul_of_nonneg_left hAcard (Real.rpow_nonneg hs.le _)) hYcard (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hs.le _) ((Nat.cast_nonneg (α:=ℝ) A.card).trans hAcard))).trans
      (hGsize.trans (hGL i hi))
  have hLo:=hABCi G (hGsub i hi) hGlarge
  have hUp:=sticky_graph_projection_count P0 (Q i) θ0 (center i) hδ hΔ hs hδE (hCenter i (hTF hi)) H u
  have hUp0:(projectionCoverCount s (G.image (fun z=> z.1+slopeApply (relativeDirection Δ θ0 (center i)) z.2)):ℝ) ≤
    ((2*m+7:ℕ):ℝ)^k*(projectionCoverCount δ ((referenceSlab (Q i) θ0 Δ u).image (coordinateProjection (center i))):ℝ):=by exact_mod_cast hUp
  have hUp':=(hUp0.trans (mul_le_mul_of_nonneg_left (hDirAmax i (hTF hi) u) (by positivity)))
  exact (hGproj.trans_le ((mul_le_mul_of_nonneg_left hAlower (Real.rpow_nonneg hs.le _)).trans hLo)).not_le hUp'

end
end R339.CSWZ
