import R339.CSWZGridDirectionStrict
import R339.CSWZSnapGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

def natDirection {d:ℕ}(g:Lattice d):Fin d→ℕ:=fun i=>Int.toNat (g i)
def intDirection {d:ℕ}(g:Fin d→ℕ):Lattice d:=fun i=>(g i:ℤ)

lemma natDirection_intDirection {d:ℕ}(g:Fin d→ℕ):natDirection (intDirection g)=g:=by
  funext i;simp [natDirection,intDirection]
lemma intDirection_injective {d:ℕ}:Function.Injective (intDirection (d:=d)):=fun x y h=>by
  simpa only [natDirection_intDirection] using congrArg natDirection h

lemma intDirection_natDirection {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    intDirection (natDirection g)=g:=by
  funext i
  have H:0≤(g i:ℝ):=nonneg_of_mul_nonneg_left (h i).1 (dyScale_pos j)
  exact Int.toNat_of_nonneg (by exact_mod_cast H)

lemma natDirection_injOn {d j:ℕ}{S:Finset (Lattice d)}(h:∀g∈S,StrictGridDirection j g):
    Set.InjOn natDirection (S:Set (Lattice d)):=by
  intro x hx y hy he
  rw [←intDirection_natDirection (h x hx),←intDirection_natDirection (h y hy),he]

lemma gridCenter_intDirection {d B j:ℕ}(g:Fin d→ℕ):
    gridCenter (dyScale (B*j)) (intDirection g)=directionCenter B j g:=by
  funext i
  unfold gridCenter intDirection directionCenter baseScale
  push_cast;rfl

lemma baseCell_intDirection {d B j:ℕ}(g:Fin d→ℕ):
    baseCell (2^B) j g=gridCell (dyScale (B*j)) (intDirection g):=by
  ext x
  unfold baseCell gridCell
  rw [←dyScale_eq_base B j]
  unfold intDirection
  simp only [Int.cast_natCast]

lemma natDirection_cellUnion {d B j:ℕ}(S:Finset (Lattice d))
    (hS:∀g∈S,StrictGridDirection (B*j) g):
    cellUnion (2^B) j (S.image natDirection)=indexedCellUnion (gridCell (dyScale (B*j))) S:=by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,hxU⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hu
    rw [baseCell_intDirection,intDirection_natDirection (hS g hg)] at hxU
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hxU⟩
  · intro hx
    obtain ⟨g,hg,hxG⟩:=Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨natDirection g,Finset.mem_image_of_mem _ hg,?_⟩
    rwa [baseCell_intDirection,intDirection_natDirection (hS g hg)]

lemma strictGrid_cell_upper {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    gridCell (dyScale j) g⊆unitCube d:=by
  intro x hx i
  have hδ:=dyScale_pos j
  have hE:(2:ℝ)^j*dyScale j=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  have hG:(g i:ℝ)<(2:ℝ)^j:=(mul_lt_mul_right hδ).mp ((h i).2.trans_eq hE.symm)
  have hGi:g i<(2:ℤ)^j:=by exact_mod_cast hG
  have hG1:((g i:ℝ)+1)≤(2:ℝ)^j:=by exact_mod_cast (show g i+1≤(2:ℤ)^j by omega)
  have H:=mul_le_mul_of_nonneg_right hG1 hδ.le
  rw [hE] at H
  exact ⟨(h i).1.trans (hx i).1,((hx i).2.trans_le H).le⟩

theorem natDirection_unitCells {d B j:ℕ}(S:Finset (Lattice d))
    (hS:∀g∈S,StrictGridDirection (B*j) g):
    cellUnion (2^B) j (S.image natDirection)⊆unitCube d:=by
  rw [natDirection_cellUnion S hS]
  intro x hx
  obtain ⟨g,hg,hxG⟩:=Set.mem_iUnion₂.mp hx
  exact strictGrid_cell_upper (hS g hg) hxG

lemma literalDirection_strict {d B j:ℕ}{F:Finset (Fin d→ℕ)}(hF:cellUnion (2^B) j F⊆unitCube d)
    {g:Fin d→ℕ}(hg:g∈F):StrictGridDirection (B*j) (intDirection g):=by
  have hδ:=baseScale_pos B j
  let x:Param d:=fun i=>directionCenter B j g i+baseScale B j/2
  have hx:x∈baseCell (2^B) j g:=by
    intro i
    change (g i:ℝ)*(baseInv (2^B))^j≤x i∧x i<((g i:ℝ)+1)*(baseInv (2^B))^j
    rw [←dyScale_eq_base B j]
    unfold x directionCenter baseScale at *
    constructor <;> nlinarith only [hδ]
  have hX:=hF (Set.mem_iUnion₂.mpr ⟨g,hg,hx⟩)
  intro i
  rw [gridCenter_intDirection]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le,by have H:=(hX i).2;unfold x at H;linarith only [H,hδ]⟩

/-- Literal rank-one spread tests on actual natural chart labels
are identical to their integer grid counterparts on positive cells. -/
theorem natDirection_literalSpread {B j k m:ℕ}{S:Finset (Lattice (k*m))}{γ C:ℝ}
    (hS:∀g∈S,StrictGridDirection (B*j) g)(h:directionGridSpread (B*j) S γ C):
    LiteralSpread B j (S.image natDirection) γ C:=by
  intro T hT l hSing
  let V:=T.image intDirection
  have hV:V⊆S:=by
    intro g hg
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hg
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp (hT ha)
    rw [←he,intDirection_natDirection (hS b hb)]
    exact hb
  have hVnat:V.image natDirection=T:=by unfold V;rw [Finset.image_image];simpa only [Function.comp_def,natDirection_intDirection,Finset.image_id']
  have hCell:indexedCellUnion (gridCell (dyScale (B*j))) V=cellUnion (2^B) j T:=by
    rw [←natDirection_cellUnion V (fun g hg=>hS g (hV hg)),hVnat]
  have H:=h V hV l (fun x hx=>by rw [hCell] at hx ⊢;exact hSing x hx)
  rw [show V.card=T.card from Finset.card_image_of_injective _ intDirection_injective,
    ←Finset.card_image_of_injOn (natDirection_injOn hS)] at H
  exact H

end
end R339.CSWZ
