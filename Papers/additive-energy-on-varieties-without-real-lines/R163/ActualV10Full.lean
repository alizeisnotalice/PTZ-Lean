import R163.ActualProjectiveFiniteSets
import R163.ActualProjectiveCrossingFull

/-! All source-numbered mathematical conclusions of R163 V10 in the
same actual complex-affine projective-degree convention. Sharp geometric
auxiliaries have independent proofs, while the original main theorem
also has a previously verified alternate proof absorbing polynomial
degree inflation into the source's existential constants. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem paper_R163_translation_intersection {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    complexDimension (V∩translated V (realEmbed t))+1≤((k+1:ℕ):WithBot ℕ∞) ∧
      ProjectiveVarietyBudget k (B^2) (V∩translated V (realEmbed t)) :=
  ⟨actual_projective_translation_dimension hV hp hl ht,actual_translation_intersection_degree_full hV hp hl ht⟩

end
end R163.Actual
