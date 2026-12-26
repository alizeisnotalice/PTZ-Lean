import R339.CSWZSlabletInitialRefine
import R339.CSWZActualSparseCellProfile
import R339.CSWZJointHeterogeneousTrees
import R339.CSWZFurstRecursiveScalar
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def slabPointTree {k m:ℕ}(j n J:ℕ):
    ℕ→ActualIncidence k m→AffineGridCode k m×Lattice (k+m):=
  sparseCellTree (j-n) J (coarseAffineForPair j n) (slabletLocalPoint j n)

def slabDirectionTree {k m:ℕ}(j n J:ℕ)(h:ℕ)(z:ActualIncidence k m):
    (Param (k+m)×AffineGridCode k m)×Lattice (k*m):=
  (pointSlabLabel j n z,directionParent j (n+sparseScale (j-n) J h) z.2)

lemma slabPointTree_nested {k m:ℕ}(j n J:ℕ):
    NestedMaps (slabPointTree (k:=k) (m:=m) j n J):=
  sparseCellTree_nested _ _ _ _

lemma slabDirectionTree_nested {k m:ℕ}(j n J:ℕ):
    NestedMaps (slabDirectionTree (k:=k) (m:=m) j n J):=by
  intro a b ha x y he
  have hL:pointSlabLabel j n x=pointSlabLabel j n y:=congrArg (fun z:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>z.1) he
  apply Prod.ext hL
  have hD:directionParent j (n+sparseScale (j-n) J b) x.2=
      directionParent j (n+sparseScale (j-n) J b) y.2:=congrArg (fun z:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>z.2) he
  have hN:n+sparseScale (j-n) J a ≤ n+sparseScale (j-n) J b:=Nat.add_le_add_left (sparseScale_mono _ _ ha) _
  change directionParent j (n+sparseScale (j-n) J a) x.2=directionParent j (n+sparseScale (j-n) J a) y.2
  rw [←directionParent_nested hN x.2,←directionParent_nested hN y.2,hD]

def slabRootEmbed {k m:ℕ}(z:Param (k+m)×AffineGridCode k m):
    (Param (k+m)×AffineGridCode k m)×Lattice (k*m):=(z,z.2.1)

lemma slabRootEmbed_injective {k m:ℕ}:Function.Injective (slabRootEmbed (k:=k) (m:=m)):=
  fun _ _ h=>congrArg Prod.fst h

lemma slabDirectionTree_zero {k m:ℕ}(j n J:ℕ):
    slabDirectionTree (k:=k) (m:=m) j n J 0=slabRootEmbed∘pointSlabLabel j n:=by
  funext z
  unfold slabDirectionTree
  rw [sparseScale_zero,Nat.add_zero]
  rfl

def incidencePointDirections {k m:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):Finset (Lattice (k*m)):=
  (fiberSet I Prod.fst p).image Prod.snd

lemma incidencePointDirections_card {k m:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (incidencePointDirections I p).card=(fiberSet I Prod.fst p).card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((mem_fiberSet_actual.mp hx).2.trans (mem_fiberSet_actual.mp hy).2.symm) he

lemma incidencePointDirections_mono {k m:ℕ}{I T:Finset (ActualIncidence k m)}(h:I⊆T)(p:Param (k+m)):
    incidencePointDirections I p⊆incidencePointDirections T p:=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hg
  exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨h (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩,rfl⟩

lemma incidencePointDirections_initial {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (p:Param (k+m))(hp:p∈P):incidencePointDirections (actualIncidences P S) p=S p:=by
  ext g
  constructor
  · intro hg
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hg
    exact (mem_fiberSet_actual.mp hz).2 ▸ (actualIncidences_mem.mp (mem_fiberSet_actual.mp hz).1).2
  · intro hg
    exact mem_image_actual.mpr ⟨(p,g),mem_fiberSet_actual.mpr ⟨actualIncidences_mem.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩

/-- Protection on a point/slab fiber survives exactly as a density
lower bound on the normalized direction labels; these are not
incidence multiplicities. -/
theorem protected_localSlab_spread {k m j n:ℕ}{I T:Finset (ActualIncidence k m)}
    (hT:T⊆I){κ γ C:ℝ}(hκ:0 < κ)(hC:0 ≤ C)
    (hP:Protected I T (pointSlabLabel j n) κ)
    (H:∀p F,(p,F)∈I.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n I p F) γ C):
    ∀p F,(p,F)∈T.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n T p F) γ (κ⁻¹*C):=by
  intro p F hp
  have hCount:=hP (p,F) (mem_image_actual.mpr (mem_image_actual.mp hp))
  have hCard:((localSlabDirections j n I p F).card:ℝ) ≤ κ⁻¹*(localSlabDirections j n T p F).card:=by
    rw [localSlabDirections_card,localSlabDirections_card]
    calc
      _≤(fiberSet T (pointSlabLabel j n) (p,F)).card / κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hCount)
      _=_:=by rw [div_eq_mul_inv,mul_comm]
  exact directionGridSpread_restrict hC (localSlabDirections_mono hT p F) κ⁻¹ (inv_nonneg.mpr hκ.le) hCard
    (H p F (Finset.image_subset_image hT hp))

theorem protected_pointDirections_spread {k m j:ℕ}{I T:Finset (ActualIncidence k m)}
    (hT:T⊆I){κ γ C:ℝ}(hκ:0 < κ)(hC:0 ≤ C)
    (hP:Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ)
    (H:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ C):
    ∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) γ (κ⁻¹*C):=by
  intro p hp
  have hCount:=hP p (mem_image_actual.mpr (mem_image_actual.mp hp))
  have hCard:((incidencePointDirections I p).card:ℝ) ≤ κ⁻¹*(incidencePointDirections T p).card:=by
    rw [incidencePointDirections_card,incidencePointDirections_card]
    calc
      _≤(fiberSet T (Prod.fst:ActualIncidence k m→Param (k+m)) p).card / κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hCount)
      _=_:=by rw [div_eq_mul_inv,mul_comm]
  exact directionGridSpread_restrict hC (incidencePointDirections_mono hT p) κ⁻¹ (inv_nonneg.mpr hκ.le) hCard
    (H p (Finset.image_subset_image hT hp))

/-- The normalized actual fine-direction descendants in each
point/slab fiber are in exact bijection with the values of the
direction tree. The shift at every physical scale is an integer
translation, and is injective. -/
theorem localSlabDirections_desc_card {k m j n J a:ℕ}(hn:n ≤ j)(hJ:0 < J)(ha:a ≤ J)
    (I:Finset (ActualIncidence k m))(p:Param (k+m))(F:AffineGridCode k m):
    ((localSlabDirections j n I p F).image (directionParent (j-n) (sparseScale (j-n) J a))).card=
      (descSet I (slabDirectionTree j n J) 0 a (slabRootEmbed (p,F))).card:=by
  let h:=sparseScale (j-n) J a
  let Z:=slabDirectionTree (k:=k) (m:=m) j n J
  let W:=fiberSet I (pointSlabLabel j n) (p,F)
  let V:=descSet I Z 0 a (slabRootEmbed (p,F))
  let e:=fun v:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>slabletGridShift (n+h) n v.2 F.1
  have Hroot:fiberSet I (Z 0) (slabRootEmbed (p,F))=W:=by
    unfold Z W
    rw [slabDirectionTree_zero]
    exact fiberSet_comp_inj I _ _ slabRootEmbed_injective _
  have HE:V.image e=(localSlabDirections j n I p F).image (directionParent (j-n) h):=by
    have eZ:∀z:ActualIncidence k m,e (Z a z)=directionParent (j-n) h (slabletGridShift j n z.2 F.1):=by
      intro z
      change slabletGridShift (n+h) n (directionParent j (n+h) z.2) F.1=_
      exact (slabletShift_parent hn (sparseScale_le hJ ha) _ _).symm
    ext g
    constructor
    · intro hg
      obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hg
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hzW:z∈W:=Hroot ▸ hz
      exact mem_image_actual.mpr ⟨slabletGridShift j n z.2 F.1,mem_image_actual.mpr ⟨z,hzW,rfl⟩,(eZ z).symm⟩
    · intro hg
      obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hg
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      exact mem_image_actual.mpr ⟨Z a z,mem_image_actual.mpr ⟨z,Hroot.symm ▸ hz,rfl⟩,eZ z⟩
  have hInj:Set.InjOn e ↑V:=by
    intro x hx y hy he
    unfold V descSet at hx hy
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hx
    obtain ⟨z',hz',rfl⟩:=mem_image_actual.mp hy
    have hz0:z∈W:=Hroot ▸ hz
    have hz'0:z'∈W:=Hroot ▸ hz'
    apply Prod.ext
    · exact ((mem_fiberSet_actual.mp hz0).2).trans ((mem_fiberSet_actual.mp hz'0).2).symm
    · exact slabletGridShift_inj (n+h) n F.1 he
  rw [←HE,Finset.card_image_of_injOn hInj]
end
end R339.CSWZ
