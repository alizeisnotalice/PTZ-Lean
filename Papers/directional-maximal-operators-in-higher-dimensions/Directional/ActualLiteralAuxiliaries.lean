import Directional.ActualTheoremB
import Directional.ActualSectionCharacterization
import Directional.ActualOrthogonalFinish
import Directional.ActualPlanarContinuity
import Directional.ClosurePrecision
namespace Directional
open Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Literal Lemma odd, with the true finite-dimensional equivariant
topological theorem supplied rather than a Borsuk--Ulam assumption. -/
theorem actual_simultaneous_selection {d k:ℕ}(hk:k<d)
    (h:Fin k→Form (EVec d)) (H:Set (Finset (EVec d)))
    (hH:∀ T∈H,T.Nonempty ∧ Submodule.span ℝ (↑T:Set (EVec d))=⊤)
    (hh:∀ i T,T∈H→∀ u∈T,h i u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
       (∀ u∈T0,|g u/h i u-0|≤η)→(∀ u∈T1,|g u/h i u-1|≤η)→False):
    ∃ g:Form (EVec d),g≠0∧∀ i T,T∈H→∀ a:ℝ,a≠0→avoidBand (h i) g η a T:=
  simultaneous_selection_of_oddZero h H hH hh hη hNo (Borsuk.actual_oddSphereZero hk)
theorem actual_rank_reduction {d k:ℕ}(hk:k<d)
    (h:Fin k→Form (EVec d)) {η:ℝ}(hη:0<η)
    (S:Set (EVec d))(hSpan:Submodule.span ℝ S=⊤)(hSn:S.Nonempty)
    (hhn:∀ i u,u∈S→h i u≠0)(hfin:∀ i,treeWeight (h i) η S≠⊤):
    ∃ g:Form (EVec d),g≠0∧∀ i (r:ℝ),0<r→
      ∃ F:Fin (selectionCells η+selectionCells η)→Set (EVec d),
        ratioAnnulus (h i) g r S⊆⋃ j,F j ∧∀ j,F j⊆S∧rankSmall h η S (F j):=
  rank_reduction_of_oddZero h hη S hSpan hSn hhn hfin (Borsuk.actual_oddSphereZero hk)

/-- Literal upper-bound lemma: no analytic localization hypothesis,
uniformly for finite subfamilies and actual countable direction sets. -/
theorem actual_complexity_upper (D b:ℕ){p:ℝ}(hp:1<p):
    ∃ C>0,∀ S:Set (EVec D),Complexity D b S→
      UniformStrongLine volume S p C ∧
      (S.Countable→StrongEnergy (lineMax S) volume p C):=by
  let K:=dimensionLocalizationC D p
  let C:=complexityStrongC p K b
  have hK:2≤K:=dimensionLocalizationC_ge_two D p
  have hC:1≤C:=complexityStrongC_ge_one hp (by linarith) b
  refine ⟨C,by linarith,?_⟩
  intro S hs
  have hStrong:∀U:Set (EVec D),U.Countable→U⊆S→StrongEnergy (lineMax U) volume p C:=
    fun U hu hUs=>actual_complexity_strong_of_localization hp hK
      (dimensionLocalization_actual D hp) le_rfl hu (complexity_hereditary hs hUs)
  exact ⟨fun W hW=>hStrong (↑W:Set (EVec D)) W.finite_toSet.countable hW,fun hc=>hStrong S hc Subset.rfl⟩

theorem actual_fixed_observation_sections {D q K:ℕ}{S:Set (EVec D)}
    (h:FixedObservationCover S q K):UniformSectionCover S (1/2) q K:=by
  intro ν e X₀ hν he hO hX U hU hC
  exact gapCover_literal (h _ _ _ (actual_section_coordinate S ν e X₀ U hU) (sectionObservation_bounded e X₀ U hC))

/-- The source counterexample also satisfies the literal arbitrary-sign
complete-gap convention on every compact section. This is the
precise failure of the boundedness equivalence formerly conjectured. -/
theorem actual_fixed_section_counterexample {D:ℕ}(hD:3≤D):
    ∃ S:Set (EVec D),S.Countable∧(∀ u∈S,‖u‖=1)∧
      (∃ K:ℕ,UniformSectionCover S (1/2) 2 K)∧
      HasKakeyaType volume S∧¬SomeUniformWeak S:=by
  obtain ⟨S,a,K,hc,hS,hacc,hO,hGeom,hKak,hWeak⟩:=actual_theorem_A hD
  refine ⟨S,hc,hS,⟨K,actual_fixed_observation_sections hO⟩,hKak,?_⟩
  rintro ⟨p,C,hp,hC,hW|hW⟩
  · exact (hWeak p C hp hC).1 hW
  · exact (hWeak p C hp hC).2 hW

def SectionTest {D:ℕ}(S:Set (EVec D)):Prop:=
  ∃ lam q K,0<lam∧lam<1∧UniformSectionCover S lam q K
theorem actual_forward_implications {D:ℕ}(hD:2≤D){η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec D))(hS:∀u∈S,‖u‖=1):
    (AllUniformStrong S→SectionTest S)∧
    (AllUniformStrong S↔¬HasKakeyaType volume S)∧
    (¬SectionTest S→HasKakeyaType volume S):=by
  have hB:=actual_theorem_B hD S hS hη hη1
  refine ⟨fun hStrong=>?_ ,hB.2.1.symm.trans hB.2.2,?_⟩
  · have hR:=hB.2.1.mpr hStrong
    have hF:fixedWeight η S≠⊤:=fun htop=>hR (top_unique (htop ▸ fixedWeight_le_adaptive η S))
    exact (actual_section_cover_iff_fixed hη hη1 S).mpr hF
  · exact actual_section_failure_hasKakeya hD hη hη1 S
theorem actual_forward_equivalence_two {η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec 2))(hS:∀u∈S,‖u‖=1):
    (SectionTest S↔AllUniformStrong S)∧(SectionTest S↔¬HasKakeyaType volume S):=by
  have hB:=actual_theorem_B (D:=2) le_rfl S hS hη hη1
  exact ⟨(actual_section_characterization_two hη hη1 S).trans hB.2.1,
    (actual_section_characterization_two hη hη1 S).trans hB.2.2⟩

/-- The finite-rank class and all three equivalent boundedness/Kakeya
conditions are invariant under the actual topological closure of
a unit-sphere direction family. -/
theorem actual_closure_boundedness {D:ℕ}(hD:2≤D){η:ℝ}(hη:0<η)(hη1:η<1/2)
    (S:Set (EVec D))(hS:∀u∈S,‖u‖=1):
    (HasFiniteRank η S↔HasFiniteRank η (closure S))∧
    (AllUniformStrong S↔AllUniformStrong (closure S))∧
    (SomeUniformWeak S↔SomeUniformWeak (closure S))∧
    (HasKakeyaType volume S↔HasKakeyaType volume (closure S)):=by
  have hSc:∀u∈closure S,‖u‖=1:=closure_minimal hS (isClosed_eq continuous_norm continuous_const)
  let θ:ℝ:=(η+1/2)/2
  have hθ:0<θ:=by dsimp [θ];linarith
  have hθ1:θ<1/2:=by dsimp [θ];linarith
  have hηθ:η<θ:=by dsimp [θ];linarith
  have hRank:HasFiniteRank η S↔HasFiniteRank η (closure S):=by
    constructor
    · intro hs
      have ht:HasFiniteRank θ S:=(actual_finiteRank_tolerance_iff hD S hS hη hη1 hθ hθ1).mp hs
      intro hh
      exact ht (top_unique (hh ▸ (actual_rank_closure hηθ S).2))
    · intro hs hh
      exact hs (top_unique (hh ▸ (actual_rank_closure hηθ S).1))
  have B:=actual_theorem_B hD S hS hη hη1
  have Bc:=actual_theorem_B hD (closure S) hSc hη hη1
  refine ⟨hRank,B.2.1.symm.trans (hRank.trans Bc.2.1),B.1.symm.trans (hRank.trans Bc.1),?_⟩
  exact not_iff_not.mp (B.2.2.symm.trans (hRank.trans Bc.2.2))
end
end Directional
