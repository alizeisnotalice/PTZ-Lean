import R339.CSWZSlabletPrepared
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- A genuine nonuniform parent-direction transfer: comparable
nonzero child counts suffice; no exact uniformity assumption. -/
theorem actual_parent_spread_comparable {k m j n:ℕ}(hn:n ≤ j)
    (S:Finset (Lattice (k*m)))(hS:S.Nonempty){γ C K:ℝ}(hC:0 ≤ C)(hK:0 < K)
    (H:directionGridSpread j S γ C)
    (hComp:∀u∈S.image (directionParent j n),∀v∈S.image (directionParent j n),
      (((S.filter fun g=>directionParent j n g=u).card):ℝ) ≤ K*(S.filter fun g=>directionParent j n g=v).card):
    directionGridSpread n (S.image (directionParent j n)) γ (K*C):=by
  let A:=S.image (directionParent j n)
  let f:=fun u=>(S.filter fun g=>directionParent j n g=u).card
  obtain ⟨u,hu,hMin⟩:=Finset.exists_min_image A f (hS.image _)
  let h:=f u
  have hh:0 < h:=by
    obtain ⟨g,hg,he⟩:=Finset.mem_image.mp hu
    exact Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,he⟩⟩
  have hAll:∀v∈A,h ≤ f v:=hMin
  have hCard:(S.card:ℝ) ≤ K*(h:ℝ)*A.card:=by
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>Finset.mem_image_of_mem (directionParent j n) hg),Nat.cast_sum]
    calc
      _ ≤ ∑_v∈A,K*(h:ℝ):=Finset.sum_le_sum (fun v hv=>hComp v hv u hu)
      _=_:=by simp [nsmul_eq_mul];ring
  let P:Finset Unit:={()}
  have hMass:K⁻¹*(∑p∈P,S.card:ℝ) ≤ (h:ℝ)*A.card:=by
    simp only [P,Finset.sum_singleton]
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hK).mpr (hCard.trans_eq (by ring))
  have H0:=direction_almost_cover_spread hn P (fun _=>S) A h hh γ C K⁻¹
    (inv_pos.mpr hK) hC (fun _ _=>H)
    (fun v hv=>by simpa only [P,Finset.sum_singleton] using hAll v hv) hMass
  simpa only [div_inv_eq_mul,mul_comm] using H0

/-- Uniqueness of a retained coarse affine slab over each physical
point and slope cell. This property is inherited by arbitrary
subsets of the explicitly selected initial incidences. -/
def UniqueSlabPerSlope {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m)):Prop:=
  ∀x∈I,∀y∈I,x.1=y.1→directionParent j n x.2=directionParent j n y.2→
    coarseAffineForPair j n x=coarseAffineForPair j n y

lemma UniqueSlabPerSlope_mono {k m j n:ℕ}{I T:Finset (ActualIncidence k m)}(h:T⊆I)
    (H:UniqueSlabPerSlope j n I):UniqueSlabPerSlope j n T:=
  fun x hx y hy=>H x (h hx) y (h hy)

lemma pointSlabLabels_directions {k m j n:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (pointSlabLabels j n I p).image Prod.fst=(incidencePointDirections I p).image (directionParent j n):=by
  unfold pointSlabLabels incidencePointDirections
  rw [Finset.image_image,Finset.image_image]
  rfl

lemma pointSlabLabels_card_direction {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (H:UniqueSlabPerSlope j n I)(p:Param (k+m)):
    (pointSlabLabels j n I p).card=((incidencePointDirections I p).image (directionParent j n)).card:=by
  rw [←pointSlabLabels_directions]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨z,hz,hzx⟩:=Finset.mem_image.mp hx
  obtain ⟨z',hz',hzy⟩:=Finset.mem_image.mp hy
  rw [←hzx,←hzy] at he ⊢
  exact H z (mem_fiberSet_actual.mp hz).1 z' (mem_fiberSet_actual.mp hz').1
    ((mem_fiberSet_actual.mp hz).2.trans (mem_fiberSet_actual.mp hz').2.symm) he

/-- Actual point/slab direction cardinal equals the fine-child
count in that point's unique corresponding coarse slope cell. -/
theorem localSlabDirections_coarse_fiber_card {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (H:UniqueSlabPerSlope j n I)(p:Param (k+m))(F:AffineGridCode k m)
    (hF:F∈pointSlabLabels j n I p):
    ((incidencePointDirections I p).filter fun g=>directionParent j n g=F.1).card=
      (localSlabDirections j n I p F).card:=by
  obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
  have hzp:z.1=p:=(mem_fiberSet_actual.mp hz).2
  have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
  let W:=fiberSet I (pointSlabLabel j n) (p,F)
  have HE:(incidencePointDirections I p).filter (fun g=>directionParent j n g=F.1)=W.image Prod.snd:=by
    ext g
    constructor
    · intro hg
      obtain ⟨hgP,hgF⟩:=Finset.mem_filter.mp hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hgP
      have hxp:x.1=p:=(mem_fiberSet_actual.mp hx).2
      have hxF:coarseAffineForPair j n x=F:=by
        rw [←hzF]
        exact H x (mem_fiberSet_actual.mp hx).1 z hzI (hxp.trans hzp.symm) (hgF.trans (congrArg Prod.fst hzF).symm)
      exact Finset.mem_image.mpr ⟨x,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hx).1,Prod.ext hxp hxF⟩,rfl⟩
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      have hxp:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
      have hxF:coarseAffineForPair j n x=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hx).1,hxp⟩,rfl⟩,congrArg Prod.fst hxF⟩
  rw [HE,localSlabDirections_card]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hxp:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
  have hyp:y.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hy).2
  exact Prod.ext (hxp.trans hyp.symm) he

theorem actual_slablet_coarse_spread {k m j n:ℕ}(hn:n ≤ j)(I:Finset (ActualIncidence k m))
    (HU:UniqueSlabPerSlope j n I){γ C L:ℝ}(hC:0 ≤ C)(hL:0 < L)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ C)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
        ((localSlabDirections j n I p F).card:ℝ) ≤ L*(localSlabDirections j n I q G).card):
    ∀p∈I.image Prod.fst,directionGridSpread n ((incidencePointDirections I p).image (directionParent j n)) γ (L*C):=by
  intro p hp
  have hS:(incidencePointDirections I p).Nonempty:=Finset.card_pos.mp (by
    rw [incidencePointDirections_card]
    exact fiberSet_pos I (Prod.fst:ActualIncidence k m→Param (k+m)) (mem_image_actual.mpr (mem_image_actual.mp hp)))
  apply actual_parent_spread_comparable hn _ hS hC hL (hSp p hp)
  intro u hu v hv
  rw [←pointSlabLabels_directions] at hu hv
  obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨G,hG,rfl⟩:=Finset.mem_image.mp hv
  rw [localSlabDirections_coarse_fiber_card I HU p F hF,localSlabDirections_coarse_fiber_card I HU p G hG]
  exact hFC p F (pointSlabLabels_mem.mp hF) p G (pointSlabLabels_mem.mp hG)
end
end R339.CSWZ
