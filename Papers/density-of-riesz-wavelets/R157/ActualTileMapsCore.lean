import R157.ActualGeomPrereqs
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

structure TileData (D:DilationData d) where
  p : ℕ
  r : ℕ
  hp : 0 < p
  hr : 0 < r
  k : ZVec (d+1)
  lowDiameter : ∀ (x : X (d+1)), x ∈ ((fun z : X (d+1) => (D.B⁻¹ ^ (r:ℕ)) z) '' shell D) → ∀ (y : X (d+1)), y ∈ ((fun z : X (d+1) => (D.B⁻¹ ^ (r:ℕ)) z) '' shell D) → dist x y < 1
  farPlacement : ∀ (q : X (d+1)), q ∈ goodCube D.B → farRep k q ∈ ((fun z : X (d+1) => (D.B ^ (p:ℕ)) z) '' goodShell D)

abbrev GoodH (D:DilationData d):= ↥(goodShell D)
abbrev GoodQ (D:DilationData d):= ↥(goodCube D.B)
def hVolume (D:DilationData d):Measure (GoodH D):=volume.comap Subtype.val
def qVolume (D:DilationData d):Measure (GoodQ D):=volume.comap Subtype.val
lemma hVolume_apply (D:DilationData d)(S:Set (GoodH D)):
    hVolume D S=volume (Subtype.val '' S):=
  (MeasurableEmbedding.subtype_coe (goodShell_measurable D)).comap_apply _ _
lemma qVolume_apply (D:DilationData d)(S:Set (GoodQ D)):
    qVolume D S=volume (Subtype.val '' S):=
  (MeasurableEmbedding.subtype_coe (goodCube_measurable D.B)).comap_apply _ _

variable {D:DilationData d}
lemma low_map_good (T:TileData D)(h:GoodH D):residue ((D.B⁻¹^T.r) h.1)∈goodCube D.B:=by
  have hG:=goodFreq_zpow D.B h.2.1 (-(T.r:ℤ))
  rw [zpow_neg,zpow_natCast,←inv_pow] at hG
  exact goodFreq_residue D.B hG
def lowMap (T:TileData D):GoodH D↪GoodQ D where
  toFun h:=⟨residue ((D.B⁻¹^T.r) h.1),low_map_good T h⟩
  inj' := by
    intro h g hg
    apply Subtype.ext
    apply (D.B⁻¹^T.r).injective
    apply residue_injOn_small (T.lowDiameter) (Set.mem_image_of_mem _ h.2.2) (Set.mem_image_of_mem _ g.2.2)
    exact congrArg Subtype.val hg

lemma high_map_good (T:TileData D)(q:GoodQ D):(D.B⁻¹^T.p) (farRep T.k q.1)∈goodShell D:=by
  obtain ⟨x,hx,he⟩:=T.farPlacement q.1 q.2
  rw [←he,←aut_mul_apply,inv_pow,inv_mul_cancel]
  exact hx
def highMap (T:TileData D):GoodQ D↪GoodH D where
  toFun q:=⟨(D.B⁻¹^T.p) (farRep T.k q.1),high_map_good T q⟩
  inj' := by
    intro q s h
    apply Subtype.ext
    apply farRep_injOn T.k q.2.2 s.2.2
    exact (D.B⁻¹^T.p).injective (congrArg Subtype.val h)

end
end R157
