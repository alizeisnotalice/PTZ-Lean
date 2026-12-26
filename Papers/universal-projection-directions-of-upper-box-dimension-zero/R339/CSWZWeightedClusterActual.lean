import R339.CSWZWeightedCluster
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def latticeColor8 {d:ℕ}(u:Lattice d):Fin d→Fin 8:=fun i=> ⟨(u i%8).toNat,by
  have hLo:0 ≤ u i%8:=Int.emod_nonneg _ (by norm_num)
  have hHi:u i%8 < 8:=Int.emod_lt_of_pos _ (by norm_num)
  omega⟩

lemma mem_clusterFiber {I J:Type*}{F:Finset I}{label:I→J}{v:J}{i:I}:i∈clusterFiber F label v↔i∈F∧label i=v:=Finset.mem_filter

lemma latticeColor8_eq_of_near {d:ℕ}{u v:Lattice d}(hColor:latticeColor8 u=latticeColor8 v)
    (hNear:∀i,|u i-v i| ≤ 4):u=v:=by
  ext i
  have hM:=congrArg (fun f:Fin d→Fin 8=> (f i).val) hColor
  change (u i%8).toNat=(v i%8).toNat at hM
  have H1:0 ≤ u i%8:=Int.emod_nonneg _ (by norm_num)
  have H2:0 ≤ v i%8:=Int.emod_nonneg _ (by norm_num)
  have hE:u i%8=v i%8:=by omega
  have hD:=abs_le.mp (hNear i)
  omega

lemma coarse_cluster_separated {I:Type*}{d j n:ℕ}(hn:n ≤ j)(center:I→Param d)(cells:I→Set (Param d))
    (i i':I)(x:Param d)(hxCell:x∈cells i)(y:Param d)(hyCell:y∈cells i')
    (hx:dist x (center i) ≤ dyScale j)(hy:dist y (center i') ≤ dyScale j)
    (hC:latticeColor8 (gridIndex (dyScale n) (center i))=latticeColor8 (gridIndex (dyScale n) (center i')))
    (hNE:gridIndex (dyScale n) (center i)≠gridIndex (dyScale n) (center i')):
    dyScale n ≤ dist x y:=by
  by_contra! hD
  have H1:=dist_triangle (center i) x (center i')
  have H2:=dist_triangle x y (center i')
  rw [dist_comm (center i) x] at H1
  have hScale:=dyScale_le _ _ hn
  have H:dist (center i) (center i') ≤ (3:ℕ)*dyScale n:=by
    push_cast
    linarith only [H1,H2,hx,hy,hD,hScale]
  exact hNE (latticeColor8_eq_of_near hC (fun a=> by simpa using gridIndex_near (dyScale_pos n) (center i) (center i') 3 H a))

/-- Actual coarse direction-cell localization. The exceptional mass
is at most a fixed dimensional coloring count times the number of
dyadic-scale count bins, not the inverse coarse-cell frequency. -/
theorem weighted_bad_coarse_mass {I:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)
    (hW:∀i∈F,0 ≤ w i)(hCells:∀i∈F,(cells i).Nonempty)
    (hCell:∀i∈F,∀x∈cells i,dist x (center i) ≤ dyScale j)
    (γ C C':ℝ)(hC:0 ≤ C)(hC':0 < C')
    (hSpread:WeightedIndexedLiteralSpread j cells F w γ C):
    let label:=fun i=> gridIndex (dyScale n) (center i)
    let bad:=(F.image label).filter fun v=> ¬RestrictedSpreadAt j n cells F label w v γ C'
    ∑v∈bad,clusterMass F label w v ≤ (8:ℝ)^(k*m)*(j+2)*(C/C'):=by
  classical
  let label:=fun i=> gridIndex (dyScale n) (center i)
  let bad:=(F.image label).filter fun v=> ¬RestrictedSpreadAt j n cells F label w v γ C'
  let J:ℕ:=j+2
  have hB:∀v∈bad,∃T:Finset I,∃l:ℕ,T⊆clusterFiber F label v∧
      (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)∧
      C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v < ∑i∈T,w i:=by
    intro v hv
    have h:= (Finset.mem_filter.mp hv).2
    unfold RestrictedSpreadAt at h
    push_neg at h
    obtain ⟨T,hT,l,h⟩:=h
    exact ⟨T,l,hT,h⟩
  have hAll:∀v:Lattice (k*m),∃T:Finset I,∃l:ℕ,v∈bad→
      T⊆clusterFiber F label v∧
      (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)∧
      C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v < ∑i∈T,w i:=by
    intro v
    by_cases hv:v∈bad
    · obtain ⟨T,l,h⟩:=hB v hv
      exact ⟨T,l,fun _=> h⟩
    · exact ⟨∅,0,fun h=> (hv h).elim⟩
  choose σ l hσ using hAll
  have hL:∀v∈bad,l v < J:=by
    intro v hv
    have hT:(σ v).Nonempty:=by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro He
      have HB:=(hσ v hv).2.2
      rw [He,Finset.sum_empty] at HB
      exact (not_lt_of_ge (mul_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg (by norm_num) _)) (cluster_mass_nonneg F label w hW v))) HB
    obtain ⟨i,hi⟩:=hT
    obtain ⟨x,hx⟩:=hCells i (mem_clusterFiber.mp ((hσ v hv).1 hi)).1
    have hxV:x∈indexedCellUnion cells (σ v):=Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
    have hCount:(l v) ≤ ((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card:=(hσ v hv).2.1 x hxV
    have hU:((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card ≤ j+1:=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    unfold J
    omega
  let code:=fun v:Lattice (k*m)=> (latticeColor8 v,l v)
  let B:Finset ((Fin (k*m)→Fin 8)×ℕ):=Finset.univ×ˢFinset.range J
  have hMap:∀v∈bad,code v∈B:=fun v hv=> Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (hL v hv)⟩
  have hBound:∀z∈B,∑v∈bad.filter (fun v=> code v=z),clusterMass F label w v ≤ C/C':=by
    intro z hz
    let V:=bad.filter fun v=> code v=z
    have hVB:V⊆bad:=Finset.filter_subset _ _
    have hCod:∀v∈V,latticeColor8 v=z.1∧l v=z.2:=by
      intro v hv
      have H:code v=z:=(Finset.mem_filter.mp hv).2
      exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
    refine bad_cluster_fixed_count (j:=j) (n:=n) (l:=z.2) cells F label w V σ γ C C' hC' ?_ ?_ ?_ ?_ hSpread
    · exact fun v hv=> (hσ v (hVB hv)).1
    · intro v hv v' hv' hne i hi i' hi' x hx y hy
      have hiF:=mem_clusterFiber.mp ((hσ v (hVB hv)).1 hi)
      have hiF':=mem_clusterFiber.mp ((hσ v' (hVB hv')).1 hi')
      apply coarse_cluster_separated hn center cells i i' x hx y hy (hCell i hiF.1 x hx) (hCell i' hiF'.1 y hy)
      · change latticeColor8 (label i)=latticeColor8 (label i')
        rw [hiF.2,hiF'.2,(hCod v hv).1,(hCod v' hv').1]
      · change label i≠label i'
        rw [hiF.2,hiF'.2]
        exact hne
    · intro v hv x hx
      rw [←(hCod v hv).2]
      exact (hσ v (hVB hv)).2.1 x hx
    · intro v hv
      rw [←(hCod v hv).2]
      exact (hσ v (hVB hv)).2.2.le
  change ∑v∈bad,clusterMass F label w v ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _ ≤ ∑_z∈B,C/C':=Finset.sum_le_sum hBound
    _=_:=by simp [B,J,Finset.card_product,Fintype.card_pi]

end
end R339.CSWZ
