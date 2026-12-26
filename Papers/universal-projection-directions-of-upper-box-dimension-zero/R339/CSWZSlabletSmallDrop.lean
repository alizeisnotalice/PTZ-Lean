import R339.CSWZSlabletLocalShadings
import R339.CSWZBoundedLocalGains
import R339.CSWZSlabletGainProduct
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

lemma directionParent_same {d:ℕ}(j:ℕ)(g:Lattice d):directionParent j j g=g:=
  R339.Frostman.gridIndex_center (dyScale_pos j) g

lemma affineCodeParent_same {k m:ℕ}(j:ℕ)(c:AffineGridCode k m):affineCodeParent j j c=c:=by
  exact Prod.ext (directionParent_same j c.1) (directionParent_same j c.2)

lemma actualSlabletDirectionsAt_end {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    actualSlabletDirectionsAt j n (j-n) I p F=localSlabDirections j n I p F:=by
  unfold actualSlabletDirectionsAt
  ext g
  constructor
  · intro hg
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hg
    rw [directionParent_same] at he
    exact he ▸ hv
  · intro hg
    exact Finset.mem_image.mpr ⟨g,hg,directionParent_same _ _⟩

def fineAffineOnPair {k m:ℕ}(j:ℕ)(z:ActualIncidence k m):AffineGridCode k m:=affinePairCode j z.1 z.2

/-- Actual full fine-depth gain for every occupied coarse affine slab
in the small-critical-drop regime. The actual local Frostman predicate
is subsequently supplied by the verified sparse physical point profile.
The affine-cell loss is fixed dimensional, not an extra power of depth. -/
theorem actual_slablet_critical_local_count {k m:ℕ}{s η:ℝ}
    (hCrit:PositiveCriticalFurst 1 k m s η){ρ:ℝ}(hρ:0<ρ):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j n:ℕ,n≤j→J≤j-n→
      ∀I:Finset (ActualIncidence k m),I.Nonempty→
      (∀z∈I,z.1∈unitCube (k+m))→
      ∀M:ℕ,0<M→∀C K:ℝ,0≤C→0≤K→K*C≤(dyScale (j-n))^(-ε)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→
        M≤(localSlabDirections j n I p F).card∧((localSlabDirections j n I p F).card:ℝ)≤K*M)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n I p F) s C)→
      (∀F∈I.image (coarseAffineForPair j n),
        LiteralGridFrostman (dyScale (j-n)) (k:ℝ) ((dyScale (j-n))^(-ε)) (j-n) (actualSlabletPoints j n (j-n) I F))→
      ∀F∈I.image (coarseAffineForPair j n),
        dyScale (j-n)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*
          (actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card:=by
  obtain ⟨ε,hε,J,H⟩:=actual_bounded_critical_gain hCrit (m+2) hρ
  refine ⟨ε,hε,J,?_⟩
  intro j n hn hj I hI hP M hM C K hC hK hKC hCard hSp hPF F hF
  obtain ⟨S,hS,hSd,hSs,hCount⟩:=actual_local_slablet_shadings hn (le_refl (j-n)) I hP F M hM hC hK
    (fun p hp=>by rw [actualSlabletDirectionsAt_end];exact hCard p F hp)
    (fun p hp=>by rw [actualSlabletDirectionsAt_end];exact hSp p F hp)
  let P:=actualSlabletPoints j n (j-n) I F
  have hPN:P.Nonempty:=by
    obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
    exact (show (fiberSet I (coarseAffineForPair j n) F).Nonempty from ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩⟩).image _
  have hPG:GridPoints (dyScale (j-n)) P:=actualSlabletPoints_grid I F
  have hBox:=actualSlabletPoints_box (h:=j-n) hn I hP F
  have H0:=H (j-n) hj P hPN hPG hBox (hPF F hF) M hM S hS hSd
    (fun p hp=>directionGridSpread_mono_constant hKC (hSs p hp))
  have hPard:n+(j-n)=j:=by omega
  rw [hPard] at hCount
  simp_rw [affineCodeParent_same] at hCount
  exact H0.trans (by
    change ((affineGridFamily (j-n) P S).card:ℝ) ≤ _
    have HF:(fiberSet I (coarseAffineForPair j n) F).image (fineAffineOnPair j)=actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F:=by
      ext c
      constructor
      · intro hc
        obtain ⟨z,hz,hval⟩:=mem_image_actual.mp hc
        exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,hval⟩
      · intro hc
        obtain ⟨z,hz,he,hval⟩:=actualFiberImage_mem.mp hc
        exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,he⟩,hval⟩
    change (affineGridFamily (j-n) P S).card ≤ (4*m+5)^k*((fiberSet I (coarseAffineForPair j n) F).image (fineAffineOnPair j)).card at hCount
    rw [HF] at hCount
    exact_mod_cast hCount)

lemma actual_point_direction_mass_upper {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    {Mc Mf K L:ℝ}(hK:0≤K)(hL:0≤L)(hMc:0≤Mc)(hMf:0≤Mf)
    (hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j n I p).card:ℝ)≤K*Mc)
    (hFibers:∀p F,(p,F)∈I.image (pointSlabLabel j n)→((localSlabDirections j n I p F).card:ℝ)≤L*Mf):
    ∀p∈I.image Prod.fst,((incidencePointDirections I p).card:ℝ)≤K*L*Mc*Mf:=by
  intro p hp
  rw [pointSlabLabels_card_sum,Nat.cast_sum]
  calc
    _≤∑_F∈pointSlabLabels j n I p,L*Mf:=Finset.sum_le_sum fun F hF=>hFibers p F (pointSlabLabels_mem.mp hF)
    _=((pointSlabLabels j n I p).card:ℝ)*(L*Mf):=by simp [nsmul_eq_mul]
    _≤K*Mc*(L*Mf):=mul_le_mul_of_nonneg_right (hSlabs p hp) (mul_nonneg hL hMf)
    _=_:=by ring

/-- Actual small-critical-drop output: multiply coarse and fine gain
without counting any affine cell twice. The original per-point mass
is compared with the actual retained fibers. -/
theorem actual_slablet_small_drop_product {k m j n:ℕ}(I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    {G H Mc Mf M K L C Kc Kf:ℝ}
    (hG:0≤G)(hH:0≤H)(hMc:0≤Mc)(hMf:0≤Mf)(hK:0≤K)(hL:0≤L)(hC:0≤C)(hKc:0≤Kc)(hKf:0≤Kf)
    (hMass:∀p∈I.image Prod.fst,M≤C*(incidencePointDirections I p).card)
    (hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j n I p).card:ℝ)≤K*Mc)
    (hFibers:∀p F,(p,F)∈I.image (pointSlabLabel j n)→((localSlabDirections j n I p F).card:ℝ)≤L*Mf)
    (hCoarse:G*Mc≤Kc*(I.image (coarseAffineForPair j n)).card)
    (hFine:∀F∈I.image (coarseAffineForPair j n),H*Mf ≤ Kf*(actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card):
    G*H*M≤(C*K*L)*Kc*Kf*(I.image (fineAffineOnPair j)).card:=by
  obtain ⟨p,hp⟩:=hI.image Prod.fst
  have hM:=hMass p hp
  have hMp:=actual_point_direction_mass_upper I hK hL hMc hMf hSlabs hFibers p hp
  exact actual_nested_two_gain I (fineAffineOnPair j) (affineCodeParent j n)
    hG hH hMc hMf hKc hKf (mul_nonneg (mul_nonneg hC hK) hL)
    hCoarse hFine (hM.trans ((mul_le_mul_of_nonneg_left hMp hC).trans_eq (by ring)))
end
end R339.CSWZ
