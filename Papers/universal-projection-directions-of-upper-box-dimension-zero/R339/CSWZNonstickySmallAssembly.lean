import R339.CSWZNonstickyPrep
import R339.CSWZSlabletSmallDrop
import R339.CSWZSlabletCoarseGain
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma fineAffineOnPair_subset {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}
    {I:Finset (ActualIncidence k m)}(hI:I⊆actualIncidences P S):
    I.image (fineAffineOnPair j)⊆affineGridFamily j P S:=by
  intro c hc
  obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hc
  obtain ⟨hp,hg⟩:=actualIncidences_mem.mp (hI hz)
  exact affineGridFamily_mem.mpr ⟨z.1,hp,z.2,hg,rfl⟩

/-- Actual small-critical-drop branch, with all coarse and fine
shadings produced from the same prepared incidence subset. The only
projection inputs are the verified actual high local theorem and
the previous critical exponent on a bounded chart. -/
theorem actual_nonsticky_small_assembly {k m B j n J M:ℕ}
    (hB:0<B)(hn:n≤j)(hJ:0<J)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))
    {S:Param (k+m)→Finset (Lattice (k*m))}{s C L E Cbar c η ρ e D:ℝ}
    (hC:0<C)(hL:1≤L)
    (hDir:∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)
    (R:PreparedNonsticky k m (B*j) (B*n) J M U S s C L E)
    (hHigh:DenseFurstGain B k m n (cubeParent B n U) s Cbar c)
    (hCbar:L≤Cbar)(hSpbar:L*L*(L*(L*C))≤Cbar)
    {Jfine:ℕ}(hFineDepth:Jfine≤B*j-B*n)
    (hCrit:∀j n:ℕ,n≤j→Jfine≤j-n→∀I:Finset (ActualIncidence k m),I.Nonempty→
      (∀z∈I,z.1∈unitCube (k+m))→∀Mf:ℕ,0<Mf→∀C K:ℝ,0≤C→0≤K→K*C≤dyScale (j-n)^(-e)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→Mf≤(localSlabDirections j n I p F).card∧((localSlabDirections j n I p F).card:ℝ)≤K*Mf)→
      (∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s C)→
      (∀F∈I.image (coarseAffineForPair j n),LiteralGridFrostman (dyScale (j-n)) (k:ℝ) (dyScale (j-n)^(-e)) (j-n) (actualSlabletPoints j n (j-n) I F))→
      ∀F∈I.image (coarseAffineForPair j n),
        dyScale (j-n)^(η+ρ-(k:ℝ))*(Mf:ℝ)≤((4*m+5:ℕ)^k:ℝ)*(actualFiberImage I (coarseAffineForPair j n) (fineAffineOnPair j) F).card)
    (hDrop:∀a≤J,(k:ℝ)*(sparseScale (B*j-B*n) J a:ℝ)-D≤R.gx a)
    (hFrostmanConst:(2:ℝ)^(D+2*E+(k:ℝ)*(( (B*j-B*n)/J+1:ℕ):ℝ))≤dyScale (B*j-B*n)^(-e))
    (hFineSp:L*(L*C)≤dyScale (B*j-B*n)^(-e)):
    Real.exp (macroLog B*c)*dyScale (B*j-B*n)^(η+ρ-(k:ℝ))*(M:ℝ)≤
      L^4*(((4*m+5:ℕ)^k:ℝ)^2)*(affineGridFamily (B*j) U S).card:=by
  let I:=R.I
  let j0:=B*j
  let n0:=B*n
  let h:=j0-n0
  have hn0:n0≤j0:=Nat.mul_le_mul_left B hn
  have hL0:0<L:=by linarith only [hL]
  have hIP:∀z∈I,z.1∈U:=fun z hz=>(actualIncidences_mem.mp (R.sub hz)).1
  have hID:∀z∈I,StrictGridDirection j0 z.2:=fun z hz=>hDir _ (hIP z hz) _ (actualIncidences_mem.mp (R.sub hz)).2
  have hIB:∀z∈I,z.1∈unitCube (k+m):=fun z hz=>hBox _ (hIP z hz)
  obtain ⟨Mc,hMc,hCoarse,hCoarseMin,hCoarseMax⟩:=actual_coarse_slablet_gain hn hUg hU hBox I R.nonempty hIP hID R.unique
    (mul_nonneg hL0.le hC.le) hL0 hL0.le hL0.le R.density R.pointSpread R.pointComparable R.slabComparable hCbar hSpbar hHigh
  let V:=I.image (pointSlabLabel j0 n0)
  obtain ⟨w,hw,hMin⟩:=Finset.exists_min_image V (fun w=>(localSlabDirections j0 n0 I w.1 w.2).card) (R.nonempty.image _)
  let Mf:ℕ:=(localSlabDirections j0 n0 I w.1 w.2).card
  have hMf:0<Mf:=by
    unfold Mf
    rw [localSlabDirections_card]
    exact fiberSet_pos I (pointSlabLabel j0 n0) (mem_image_actual.mpr (mem_image_actual.mp (show w∈V from hw)))
  have hCard:∀p F,(p,F)∈V→Mf≤(localSlabDirections j0 n0 I p F).card∧
      ((localSlabDirections j0 n0 I p F).card:ℝ)≤L*Mf:=fun p F hp=>⟨hMin _ hp,R.slabComparable p F hp w.1 w.2 (by simpa only [Prod.eta] using hw)⟩
  have hFr:∀F∈I.image (coarseAffineForPair j0 n0),LiteralGridFrostman (dyScale h) (k:ℝ) (dyScale h^(-e)) h (actualSlabletPoints j0 n0 h I F):=by
    intro F hF
    have HH:=sparseGridPoints_frostman I h J J hJ hJ le_rfl (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0)
      R.gx R.gx0 E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) (Nat.cast_nonneg (α:=ℝ) k) hDrop (mem_image_actual.mpr (mem_image_actual.mp hF))
    rw [sparseScale_end h J hJ] at HH
    have HE:actualSlabletPoints j0 n0 h I F=sparseGridPoints I h J J (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) F:=by
      unfold actualSlabletPoints sparseGridPoints
      rw [sparseScale_end h J hJ]
    rw [HE]
    intro i hi v
    exact (HH i hi v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFrostmanConst (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _))
  have hFine:=hCrit j0 n0 hn0 hFineDepth I R.nonempty hIB Mf hMf (L*C) L (mul_nonneg hL0.le hC.le) hL0.le hFineSp hCard R.slabSpread hFr
  have hSlabs:∀p∈I.image Prod.fst,((pointSlabLabels j0 n0 I p).card:ℝ)≤(L*L)*(Mc:ℝ):=by
    intro p hp
    rw [pointSlabLabels_card_direction I R.unique p]
    exact hCoarseMax p hp
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  have H:=actual_slablet_small_drop_product I R.nonempty (Real.exp_nonneg _) (Real.rpow_nonneg (dyScale_pos h).le _)
    (Nat.cast_nonneg (α:=ℝ) Mc) (Nat.cast_nonneg (α:=ℝ) Mf) (mul_nonneg hL0.le hL0.le) hL0.le hL0.le
    (show 0≤Kf by unfold Kf;positivity) (show 0≤Kf by unfold Kf;positivity)
    R.mass hSlabs (fun p F hp=>(hCard p F hp).2) hCoarse hFine
  have hSub:=fineAffineOnPair_subset (j:=j0) R.sub
  change Real.exp (macroLog B*c)*dyScale h^(η+ρ-(k:ℝ))*(M:ℝ)≤ L^4*Kf^2*(affineGridFamily j0 U S).card
  exact H.trans (calc
    _≤(L*(L*L)*L)*Kf*Kf*((affineGridFamily j0 U S).card:ℝ):=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hSub) (by unfold Kf;positivity)
    _=_:=by unfold Kf;ring)
end
end R339.CSWZ
