import R366.PaperMainActual
namespace R366
open Set Complex MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 500000

lemma planeMatrix_injective_of_det_ne_zero {a b c d:ℝ}(h:a*d-b*c≠0):
    Function.Injective (planeMatrix a b c d):=by
  intro x y hxy
  have h1:=congrArg Prod.fst hxy
  have h2:=congrArg Prod.snd hxy
  dsimp[planeMatrix] at h1 h2
  apply Prod.ext
  · apply (mul_left_cancel₀ h)
    linear_combination d*h1-b*h2
  · apply (mul_left_cancel₀ h)
    linear_combination a*h2-c*h1

lemma latticeIndex_injective:Function.Injective latticeIndex:=by
  intro k l h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  dsimp[latticeIndex] at h1 h2
  have h1':(-k.2:ℤ)=-l.2:=by exact_mod_cast h1
  exact Prod.ext (by exact_mod_cast h2) (neg_inj.mp h1')

def actualPlanarLattice (a b c d:ℝ):Set Plane:=range (planeMatrix a b c d ∘ latticeIndex)
def actualPlanarLatticeEquiv {a b c d:ℝ}(h:a*d-b*c≠0):
    Z2≃actualPlanarLattice a b c d:=
    Equiv.ofInjective _ ((planeMatrix_injective_of_det_ne_zero h).comp latticeIndex_injective)

def planarGaborSamples (C:ℂ)(a b c d:ℝ)(f:SignalL2)(z:actualPlanarLattice a b c d):ℂ:=
  inner ℂ (realGaborAtom C one_gamma_positive z.1.1 z.1.2) f

lemma planarGaborSamples_reindex {a b c d:ℝ}(h:a*d-b*c≠0)(C:ℂ):
    latticeSamples C one_gamma_positive (planeMatrix a b c d)=
      fun f k=>planarGaborSamples C a b c d f (actualPlanarLatticeEquiv h k):=rfl

/-- Literal statement using the actual lattice-point subtype (not only
an enumeration): every full-rank planar lattice is the integer span of
an invertible real basis; the point-indexing equivalence is proved.
The covolume is the absolute determinant, and the dominance sum ranges
over every actual lattice point other than the selected one. -/
theorem paper_main_lattice_points {a b c d:ℝ}(hdet:a*d-b*c≠0):
    let v:=|a*d-b*c|
    let S:=planarGaborSamples (((2:ℝ)^(1/4:ℝ):ℝ):ℂ) a b c d
    let U:=uniquenessSet S
    (v<1→Dense U ∧ IsGδ U ∧ Dense Uᶜ ∧ IsMeagre Uᶜ) ∧
    (v=1→IsClosed U ∧ IsNowhereDense U ∧ (0:SignalL2)∈U ∧
        (∃f:SignalL2,f≠0 ∧ f∈U) ∧ ∀f,f∈U↔∃k,DominantAt (S f) k) ∧
    (1<v→U=∅) :=by
  let C:ℂ:=((2:ℝ)^(1/4:ℝ):ℝ)
  let S:=planarGaborSamples C a b c d
  let e:=actualPlanarLatticeEquiv hdet
  have h:=paper_main_theorem hdet
  change (_→_) ∧ (_→_) ∧ (_→_) at h
  rw [planarGaborSamples_reindex hdet,uniqueness_reindex] at h
  refine ⟨h.1,?_,h.2.2⟩
  intro hv
  obtain ⟨hc,hn,h0,hnz,hD⟩:=h.2.1 hv
  refine ⟨hc,hn,h0,hnz,fun f=>?_⟩
  change f∈uniquenessSet S ↔ ∃k,DominantAt (S f) k
  rw [hD]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,(dominant_reindex (S f) e j).mp hj⟩
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩:=e.surjective j
    exact ⟨k,(dominant_reindex (S f) e k).mpr hj⟩

end
end R366
