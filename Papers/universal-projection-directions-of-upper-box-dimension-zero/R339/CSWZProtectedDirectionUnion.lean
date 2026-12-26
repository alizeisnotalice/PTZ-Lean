import R339.CSWZFurstAlmostCover
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual protected weighted union of direction families. The original
fine weights are exact summed child cardinalities. Retained weights may
come from ANY subset of those incidences, provided mass at the slablet
is protected and the retained child multiplicities are comparable.
This absorbs the direction-weight dyadic selection in CSWZ II
Lemma 3.17(ii) without a spurious uniform union assumption. -/
theorem actual_protected_direction_union {I:Type*}{k m j n:ℕ}(hn:n≤j)
    (P:Finset I)(S:I→Finset (Lattice (k*m)))(T:Finset (Lattice (k*m)))(hT:T.Nonempty)
    (w:Lattice (k*m)→ℕ){s C L κ:ℝ}(hC:0≤C)(hL:0<L)(hκ:0<κ)
    (hS:∀p∈P,directionGridSpread j (S p) s C)
    (hW:∀g∈T,0<w g∧w g≤∑p∈P,((S p).filter fun u=>directionParent j n u=g).card)
    (hComp:∀u∈T,∀v∈T,(w u:ℝ)≤L*(w v:ℝ))
    (hRet:κ*(∑p∈P,(S p).card:ℝ)≤∑g∈T,(w g:ℝ)):
    directionGridSpread n T s (C*L/κ):=by
  obtain ⟨g,hg,hMin⟩:=Finset.exists_min_image T w hT
  let H:=w g
  have hH:0<H:=(hW g hg).1
  have hLower:∀v∈T,H≤∑p∈P,((S p).filter fun u=>directionParent j n u=v).card:=
    fun v hv=>(hMin v hv).trans (hW v hv).2
  have hTotal:κ*(∑p∈P,(S p).card:ℝ)≤L*(H:ℝ)*T.card:=hRet.trans (calc
    _≤∑_v∈T,L*(H:ℝ):=Finset.sum_le_sum fun v hv=>hComp v hv g hg
    _=_:=by simp [nsmul_eq_mul];ring)
  have hRatio:κ/L*(∑p∈P,(S p).card:ℝ)≤(H:ℝ)*T.card:=by
    apply (mul_le_mul_right hL).mp
    calc
      _=κ*(∑p∈P,(S p).card:ℝ):=by field_simp <;> ring
      _≤_:=hTotal.trans_eq (by ring)
  have E:=direction_almost_cover_spread hn P S T H hH s C (κ/L) (div_pos hκ hL) hC hS hLower hRatio
  convert E using 1
  field_simp
end
end R339.CSWZ
