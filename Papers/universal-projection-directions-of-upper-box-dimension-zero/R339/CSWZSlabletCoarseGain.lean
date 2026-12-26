import R339.CSWZSlabletCoarseDirections
import R339.CSWZFurstIntervalGain
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual uniform reference: every occupied coarse parent has the
same fine descendant count, hence density can only improve under
taking the actual occupied parent set. -/
lemma actual_uniform_parent_density {d B j n:ℕ}(hn:n ≤ j)
    {U P:Finset (Param d)}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hPU:P⊆U){C:ℝ}(hC:0 ≤ C)(hDen:(U.card:ℝ) ≤ C*P.card):
    ((cubeParent B n U).card:ℝ) ≤ C*(cubeParent B n P).card:=by
  obtain ⟨V,hV,hVF,hVC⟩:=descendants_uniform hUg hU hn le_rfl
  rw [cubeParent_id hUg] at hVC
  let Q:=cubeParent B n P
  have hQsub:Q⊆cubeParent B n U:=Finset.image_subset_image hPU
  have hPup:P.card ≤ Q.card*V:=by
    rw [←pointFiber_card_sum (n:=B*n) P]
    calc
      _ ≤ ∑q∈Q,V:=Finset.sum_le_sum fun q hq=>by
        have H:=hVF q (hQsub hq)
        unfold descendants at H
        rw [cubeParent_id hUg] at H
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hPU)).trans_eq H
      _=_:=by simp
  have hVpos:0 < (V:ℝ):=by exact_mod_cast hV
  apply (mul_le_mul_right hVpos).mp
  have hVE:(U.card:ℝ)=((cubeParent B n U).card:ℝ)*(V:ℝ):=by exact_mod_cast hVC
  rw [←hVE]
  exact hDen.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hPup : (P.card:ℝ) ≤ (Q.card:ℝ)*(V:ℝ)) hC).trans_eq (by ring))

/-- The genuine coarse affine gain from the high-size uniform point
branching theorem. Actual point/slab fiber comparison supplies one
common shading cardinal, and every selected coarse affine cell
has an original incident fine pair. -/
theorem actual_coarse_slablet_gain {B k m j n:ℕ}(hn:n ≤ j)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    (hPU:∀z∈I,z.1∈U)(hDU:∀z∈I,StrictGridDirection (B*j) z.2)
    (HU:UniqueSlabPerSlope (B*j) (B*n) I)
    {γ CP L K C Cbar a:ℝ}(hCP:0 ≤ CP)(hL:0 < L)(hK:0 ≤ K)(hC:0 ≤ C)
    (hPD:(U.card:ℝ) ≤ C*(I.image Prod.fst).card)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread (B*j) (incidencePointDirections I p) γ CP)
    (hPC:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((incidencePointDirections I p).card:ℝ) ≤ K*(incidencePointDirections I q).card)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel (B*j) (B*n))→∀q G,(q,G)∈I.image (pointSlabLabel (B*j) (B*n))→
        ((localSlabDirections (B*j) (B*n) I p F).card:ℝ) ≤ L*(localSlabDirections (B*j) (B*n) I q G).card)
    (hCbar:C ≤ Cbar)(hSbar:K*L*(L*CP) ≤ Cbar)
    (hGain:DenseFurstGain B k m n (cubeParent B n U) γ Cbar a):
    let A:=I.image (coarseAffineForPair (B*j) (B*n))
    ∃M:ℕ,0 < M∧Real.exp (macroLog B*a)*(M:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*A.card∧
      (∀p∈I.image Prod.fst,M ≤ ((incidencePointDirections I p).image (directionParent (B*j) (B*n))).card)∧
      ∀p∈I.image Prod.fst,(((incidencePointDirections I p).image (directionParent (B*j) (B*n))).card:ℝ) ≤ K*L*M:=by
  let A:=I.image (coarseAffineForPair (B*j) (B*n))
  let P:=I.image Prod.fst
  let Q:=cubeParent B n P
  let S0:=fun p=>(incidencePointDirections I p).image (directionParent (B*j) (B*n))
  have hnB:B*n ≤ B*j:=Nat.mul_le_mul_left B hn
  have hPP:P⊆U:=by intro p hp;obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp;exact hPU z hz
  have hQsub:Q⊆cubeParent B n U:=Finset.image_subset_image hPP
  have hQN:Q.Nonempty:=(hI.image _).image _
  have hQden:=actual_uniform_parent_density hn hUg hU hPP hC hPD
  have hS0:∀p∈P,directionGridSpread (B*n) (S0 p) γ (L*CP):=actual_slablet_coarse_spread hnB I HU hCP hL hSp hFC
  have hVcomp:∀p∈P,∀q∈P,((S0 p).card:ℝ) ≤ K*L*(S0 q).card:=by
    intro p hp q hq
    unfold S0
    rw [←pointSlabLabels_card_direction I HU p,←pointSlabLabels_card_direction I HU q]
    exact pointSlabLabels_comparable I hK hL.le hPC hFC p hp q hq
  obtain ⟨pstar,hpstar,hMin⟩:=Finset.exists_min_image P (fun p=>(S0 p).card) (hI.image _)
  let M:=(S0 pstar).card
  have hM:0 < M:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hpstar
    exact Finset.card_pos.mpr (⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (mem_fiberSet_actual.mpr ⟨hz,rfl⟩))⟩)
  have hRep:∀q:Param (k+m),∃p,q∈Q→p∈P∧snap (dyScale (B*n)) p=q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      exact ⟨p,fun _=>⟨hp,he⟩⟩
    · exact ⟨0,fun H=>(hq H).elim⟩
  choose p0 hRep using hRep
  have hChoose:∀q:Param (k+m),∃V:Finset (Lattice (k*m)),q∈Q→V⊆S0 (p0 q)∧V.card=M:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (hMin _ (hRep q hq).1)
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun H=>(hq H).elim⟩
  choose V hV using hChoose
  have hVsub:∀q∈Q,V q⊆S0 (p0 q):=fun q hq=>(hV q hq).1
  have hVc:∀q∈Q,(V q).card=M:=fun q hq=>(hV q hq).2
  have hDir:∀q∈Q,∀g∈V q,StrictGridDirection (B*n) g:=by
    intro q hq g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hVsub q hq hg)
    obtain ⟨z,hz,hzv⟩:=Finset.mem_image.mp hv
    rw [←hzv]
    exact strictGridDirection_parent z.2 (hDU z (mem_fiberSet_actual.mp hz).1)
  have hVsp:∀q∈Q,directionGridSpread (B*n) (V q) γ Cbar:=by
    intro q hq
    apply directionGridSpread_mono_constant hSbar
    apply directionGridSpread_restrict (mul_nonneg hL.le hCP) (hVsub q hq) (K*L) (mul_nonneg hK hL.le) _ (hS0 _ (hRep q hq).1)
    rw [hVc q hq]
    exact hVcomp _ (hRep q hq).1 _ hpstar
  have hLow:=hGain Q hQN hQsub (hQden.trans (mul_le_mul_of_nonneg_right hCbar (Nat.cast_nonneg _))) M hM V hVc hDir hVsp
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) c
  have hSub:affineGridFamily (B*n) Q V⊆A.biUnion N:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hVsub q hq hg)
    obtain ⟨z,hz,hzv⟩:=Finset.mem_image.mp hv
    have hzp:z.1=p0 q:=(mem_fiberSet_actual.mp hz).2
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    let c:=coarseAffineForPair (B*j) (B*n) z
    have hc:c∈A:=Finset.mem_image_of_mem _ hzI
    have H:=affine_parent_near hnB z.1 (hBox _ (hPU z hzI)) z.2 (fun i=>by
      have H0:=hDU z hzI i
      exact abs_le.mpr ⟨by linarith only [H0.1],H0.2.le⟩)
    rw [hzp,(hRep q hq).2,hzv] at H
    have HC:c=affineCodeParent (B*j) (B*n) (affinePairCode (B*j) (p0 q) v):=by unfold c coarseAffineForPair;rw [hzp,hzv]
    rw [←HC] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hNc:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  have hUp:(affineGridFamily (B*n) Q V).card ≤ (4*m+5)^k*A.card:=by
    calc
      _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
      _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hNc
      _=_:=by simp;ring
  exact ⟨M,hM,hLow.trans (by exact_mod_cast hUp),hMin,fun p hp=>hVcomp p hp pstar hpstar⟩
end
end R339.CSWZ
