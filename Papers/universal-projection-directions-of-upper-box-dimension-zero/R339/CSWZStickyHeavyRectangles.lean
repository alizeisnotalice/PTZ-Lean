import R339.CSWZStickyRectangles
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def stickyRectAvg {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s:ℝ)(u:Actual.Lattice k×Actual.Lattice m):ℝ:=
  ∑i∈F,w i*finiteMass (rectCell (Q0∩Q i) θ r s u) μ

def stickyHeavyRects {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s h:ℝ):Finset (Actual.Lattice k×Actual.Lattice m):=
  (Q0.image (rectCode θ r s)).filter fun u=> h < stickyRectAvg F w μ Q0 Q θ r s u

lemma sticky_rect_partition {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))
    (θ:Param (k*m))(r s:ℝ):
    ∑u∈Q0.image (rectCode θ r s),stickyRectAvg F w μ Q0 Q θ r s u=
    ∑i∈F,w i*finiteMass (Q0∩Q i) μ:=by
  unfold stickyRectAvg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.mul_sum]
  congr 1
  unfold finiteMass rectCell
  exact Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ (Finset.mem_inter.mp hp).1) μ

theorem sticky_heavy_rect_mass {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)
    (Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(θ:Param (k*m))(r s h c:ℝ)
    (hGlobal:c ≤ ∑i∈F,w i*finiteMass (Q0∩Q i) μ)
    (hLight:((Q0.image (rectCode θ r s)).card:ℝ)*h ≤ c/2)(hh:0 ≤ h):
    c/2 ≤ ∑u∈stickyHeavyRects F w μ Q0 Q θ r s h,stickyRectAvg F w μ Q0 Q θ r s u:=by
  let U:=Q0.image (rectCode θ r s)
  let a:=stickyRectAvg F w μ Q0 Q θ r s
  let H:=stickyHeavyRects F w μ Q0 Q θ r s h
  let L:=U.filter fun u=> ¬h < a u
  have Hsplit:(∑u∈H,a u)+(∑u∈L,a u)=∑u∈U,a u:=Finset.sum_filter_add_sum_filter_not _ _ _
  have hL:∑u∈L,a u ≤ (U.card:ℝ)*h:=by
    calc
      _ ≤ ∑_u∈L,h:=Finset.sum_le_sum fun u hu=> le_of_not_gt (Finset.mem_filter.mp hu).2
      _=(L.card:ℝ)*h:=by simp
      _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hh
  have hTot:=sticky_rect_partition F w μ Q0 Q θ r s
  change ∑u∈U,a u=∑i∈F,w i*finiteMass (Q0∩Q i) μ at hTot
  change (U.card:ℝ)*h ≤ c/2 at hLight
  change c/2 ≤ ∑u∈H,a u
  linarith only [Hsplit,hL,hTot,hLight,hGlobal]

lemma heavy_rect_mass_reference {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(hW:∀i∈F,0 ≤ w i)(hMass:∑i∈F,w i=1)
    (μ:Param (k+m) → ℝ)(Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(hμ:∀p∈Q0,0 ≤ μ p)
    (θ:Param (k*m))(r s h:ℝ)(u:Actual.Lattice k×Actual.Lattice m)(hu:u∈stickyHeavyRects F w μ Q0 Q θ r s h):
    h < finiteMass (rectCell Q0 θ r s u) μ:=by
  have hH:= (Finset.mem_filter.mp hu).2
  refine hH.trans_le ?_
  unfold stickyRectAvg
  calc
    _ ≤ ∑i∈F,w i*finiteMass (rectCell Q0 θ r s u) μ:=by
      apply Finset.sum_le_sum
      intro i hi
      have hSub:rectCell (Q0∩Q i) θ r s u⊆rectCell Q0 θ r s u:=
        fun p hp=> rectCell_mem.mpr ⟨(Finset.mem_inter.mp (rectCell_mem.mp hp).1).1,(rectCell_mem.mp hp).2⟩
      exact mul_le_mul_of_nonneg_left (finiteMass_mono hSub (fun p hp=> hμ p (rectCell_mem.mp hp).1)) (hW i hi)
    _=_:=by rw [←Finset.sum_mul,hMass,one_mul]

/-- Each heavy reference rectangle pays for its own many fine
projection cells. Exact dyadic projection code nesting makes these
accounts disjoint across DIFFERENT coarse slabs. -/
theorem sticky_heavy_slab_count {k m:ℕ}(Q0:Finset (Param (k+m)))(θ:Param (k*m))(j n:ℕ)(hn:n ≤ j)(s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(L:ℝ)
    (hH:∀u∈H,L ≤ (projectionCoverCount (dyScale j) ((rectCell Q0 θ (dyScale n) s u).image (coordinateProjection θ)):ℝ)):
    L*((H.image Prod.fst).card:ℝ) ≤ projectionCoverCount (dyScale j) (Q0.image (coordinateProjection θ)):=by
  let A:=H.image Prod.fst
  let U:=Q0.image (fun p=> gridIndex (dyScale j) (coordinateProjection θ p))
  let S:=fun u:Actual.Lattice k=> (Q0.filter fun p=> gridIndex (dyScale n) (coordinateProjection θ p)=u).image (fun p=> gridIndex (dyScale j) (coordinateProjection θ p))
  have hSub:A.biUnion S⊆U:=by
    intro v hv
    obtain ⟨u,hu,hv⟩:=Finset.mem_biUnion.mp hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  have hDisj:∀u∈A,∀u'∈A,u≠u' → Disjoint (S u) (S u'):=by
    intro u hu u' hu' hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨p,hp,hvp⟩:=Finset.mem_image.mp hv
    obtain ⟨q,hq,hvq⟩:=Finset.mem_image.mp hv'
    have hf:gridIndex (dyScale j) (coordinateProjection θ p)=gridIndex (dyScale j) (coordinateProjection θ q):=hvp.trans hvq.symm
    have hSnap:snap (dyScale j) (coordinateProjection θ p)=snap (dyScale j) (coordinateProjection θ q):=congrArg (gridCenter (dyScale j)) hf
    have hCoarse:=congrArg (snap (dyScale n)) hSnap
    rw [snap_nested hn,snap_nested hn] at hCoarse
    have hCode:=gridCenter_injective (dyScale_pos n) hCoarse
    exact hne (((Finset.mem_filter.mp hp).2).symm.trans (hCode.trans (Finset.mem_filter.mp hq).2))
  have hLower:∀u∈A,L ≤ ((S u).card:ℝ):=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    have H1:=hH v hv
    rw [projection_cover_code] at H1
    have hS:(rectCell Q0 θ (dyScale n) s v).image (fun p=>gridIndex (dyScale j) (coordinateProjection θ p))⊆S v.1:=by
      apply Finset.image_subset_image
      intro p hp
      obtain ⟨hp,hCode⟩:=rectCell_mem.mp hp
      exact Finset.mem_filter.mpr ⟨hp,congrArg Prod.fst hCode⟩
    exact H1.trans (by exact_mod_cast Finset.card_le_card hS)
  have hCard:(A.biUnion S).card=∑u∈A,(S u).card:=by
    rw [Finset.card_biUnion]
    intro u hu v hv h
    exact hDisj u hu v hv h
  rw [projection_cover_code]
  calc
    _=∑_u∈A,L:=by simp;ring
    _ ≤ ∑u∈A,((S u).card:ℝ):=Finset.sum_le_sum hLower
    _=((A.biUnion S).card:ℝ):=by rw [hCard,Nat.cast_sum]
    _ ≤ _:=by exact_mod_cast Finset.card_le_card hSub

def selectedHeavySlab {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):Finset (Param (k+m)):=
  (Q0∩Q).filter fun p=> rectCode θ r s p∈H∧gridIndex r (coordinateProjection θ p)=u

lemma selectedHeavySlab_mem {k m:ℕ}{Q0 Q:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}
    {H:Finset (Actual.Lattice k×Actual.Lattice m)}{u:Actual.Lattice k}{p:Param (k+m)}:
    p∈selectedHeavySlab Q0 Q θ r s H u↔p∈Q0∩Q∧rectCode θ r s p∈H∧gridIndex r (coordinateProjection θ p)=u:=Finset.mem_filter

lemma selectedHeavySlab_mass_partition {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(θ:Param (k*m))(r s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    finiteMass (selectedHeavySlab Q0 Q θ r s H u) μ=
    ∑v∈H.filter (fun v=> v.1=u),finiteMass (rectCell (Q0∩Q) θ r s v) μ:=by
  let W:=selectedHeavySlab Q0 Q θ r s H u
  let B:=H.filter fun v=> v.1=u
  have hMap:∀p∈W,rectCode θ r s p∈B:=by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(selectedHeavySlab_mem.mp hp).2.1,(selectedHeavySlab_mem.mp hp).2.2⟩
  unfold finiteMass
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  apply Finset.sum_congr rfl
  intro v hv
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
    exact rectCell_mem.mpr ⟨(selectedHeavySlab_mem.mp hp).1,hcode⟩
  · intro hp
    obtain ⟨hp,hcode⟩:=rectCell_mem.mp hp
    refine Finset.mem_filter.mpr ⟨selectedHeavySlab_mem.mpr ⟨hp,?_,?_⟩,hcode⟩
    · rw [hcode]
      exact (Finset.mem_filter.mp hv).1
    · have H:=congrArg Prod.fst hcode
      exact H.trans (Finset.mem_filter.mp hv).2

theorem sticky_select_heavy_slab {I:Type*}{k m:ℕ}(F:Finset I)(w:I → ℝ)(μ:Param (k+m) → ℝ)
    (Q0:Finset (Param (k+m)))(Q:I → Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)(H:Finset (Actual.Lattice k×Actual.Lattice m))
    (c B:ℝ)(hc:0 < c)(hB:0 < B)(hH:c ≤ ∑v∈H,stickyRectAvg F w μ Q0 Q θ r s v)
    (hA:((H.image Prod.fst).card:ℝ) ≤ B):
    ∃u∈H.image Prod.fst,c/B ≤ ∑i∈F,w i*finiteMass (selectedHeavySlab Q0 (Q i) θ r s H u) μ:=by
  let A:=H.image Prod.fst
  let f:=fun u=> ∑i∈F,w i*finiteMass (selectedHeavySlab Q0 (Q i) θ r s H u) μ
  have hEq:∑u∈A,f u=∑v∈H,stickyRectAvg F w μ Q0 Q θ r s v:=by
    unfold f
    simp_rw [selectedHeavySlab_mass_partition,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _=∑i∈F,∑v∈H,w i*finiteMass (rectCell (Q0∩Q i) θ r s v) μ:=by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_fiberwise_of_maps_to (s:=H) (t:=A) (fun v hv=>Finset.mem_image_of_mem Prod.fst hv) _
      _=_:=by unfold stickyRectAvg;exact Finset.sum_comm
  have hAN:A.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he,Finset.sum_empty] at hEq
    linarith only [hEq,hH,hc]
  obtain ⟨u,hu,hmax⟩:=Finset.exists_max_image A f hAN
  have hL:c ≤ (A.card:ℝ)*f u:=by
    calc
      _ ≤ ∑v∈A,f v:=hEq.symm ▸ hH
      _ ≤ ∑_v∈A,f u:=Finset.sum_le_sum hmax
      _=_:=by simp
  have hFpos:0 < f u:=by
    by_cases h:f u ≤ 0
    · exact False.elim (hc.not_le (hL.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)))
    · exact lt_of_not_ge h
  refine ⟨u,hu,(div_le_iff₀ hB).mpr ?_⟩
  exact hL.trans ((mul_le_mul_of_nonneg_right hA hFpos.le).trans_eq (mul_comm _ _))

end
end R339.CSWZ
