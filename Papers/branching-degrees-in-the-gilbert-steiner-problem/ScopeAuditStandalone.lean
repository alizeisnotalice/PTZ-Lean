-- Reference statements checked directly by the ordinary Lean kernel.
import Gilbert.JointUpperRate
import Gilbert.FixedMaxima
import Gilbert.SourceTransfer
import Gilbert.MainResult
noncomputable section
namespace GS.Audit
open GS
def paperUnrestricted : Prop := ∀ {p : ℝ}, 1/2 < p → p < 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ G : Network d, ∀ v : Space d,
    G.IsOptimal p → (G.degree v : ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*Real.log d

def paperRestrictedStar : Prop := ∀ {d : ℕ} {p : ℝ}, 1/2<p → p<1 → 0<d →
  ∀ {H : ℕ} {R : ℝ}, 1≤R → ∀ {n:ℕ}, n ∈ starSinkCounts d p (some H) (some R) →
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p

def paperRestrictedSource : Prop := ∀ {d : ℕ} {p : ℝ}, 1/2<p → p<1 → 0<d →
  ∀ {H : ℕ} {R : ℝ}, 1≤R → ∀ {n:ℕ}, n ∈ sourceDegrees d p (some H) (some R) →
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p

example : GS.Audit.paperRestrictedSource := GS.restricted_source_upper
#print axioms GS.restricted_source_upper
example : GS.Audit.paperUnrestricted := GS.unrestricted_fixed_upper
#print axioms GS.unrestricted_fixed_upper
example : GS.Audit.paperRestrictedStar := GS.restricted_star_count_upper
#print axioms GS.restricted_star_count_upper
def paperUniformFinite : Prop := ∀ d : ℕ, ∃ M : ℕ, ∀ p ∈ Set.Ioo (1/2 : ℝ) 1,
  ∀ n ∈ equalMassCounts d p, n ≤ M

example : GS.Audit.paperUniformFinite := GS.equal_mass_counts_uniformly_bounded
#print axioms GS.equal_mass_counts_uniformly_bounded
open scoped BigOperators RealInnerProductSpace
def paperCalibration : Prop := ∀ {d k : ℕ} (G : Network d) (z : Space d)
  (x e : Fin k → Space d) (m : Fin k → ℝ), (0:ℕ) < k → (∀ i : Fin k, (0:ℝ) < m i) → (∀ i : Fin k, x i ≠ z) →
  ∀ {p : ℝ}, 0<p → p<1 → G.boundary=Network.sinkBoundary z x m →
    (∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) →
    ∑ i,m i^p * ⟪e i,x i-z⟫ ≤ G.cost p

def paperAttainment : Prop := ∃ N : ℕ → ℝ → ℕ,
    (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, IsGreatest (equalMassCounts d p) (N d p)) ∧
    ∀ d ≥ 2, ∃ D : ℕ, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) D

example : GS.Audit.paperCalibration := GS.global_calibration
#print axioms GS.global_calibration
example : GS.Audit.paperAttainment := GS.attained_maxima
#print axioms GS.attained_maxima
def paperRefinedUpper : Prop := ∀ {p : ℝ}, 1/2 < p → p < 1 →
    ∃ C : ℝ, 0<C ∧ ∀ d : ℕ, 2≤d → ∀ (H : Option ℕ) (R : Option ℝ), (∀ r∈R,1≤r) →
    ∀ n : ℕ, n ∈ starSinkCounts d p H R ∨ n ∈ sourceDegrees d p H R →
    (n:ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*massFactor d H R

example : GS.Audit.paperRefinedUpper := GS.uniform_restricted_upper
#print axioms GS.uniform_restricted_upper
def paperLinearConstruction : Prop := ∀ d : ℕ, 2 ≤ d → ∀ p ∈ Set.Ioo (1/2:ℝ) 1,
    d ∈ equalMassCounts d p

def signMatrixCounting : Prop := ∀ k q : ℕ, ∀ v : Fin k → ℝ, ∀ u : ℝ,
  1 ≤ u → 0 < ∑ i, (v i)^2 →
  ((Finset.univ.filter (fun A : Fin q → Fin k → Bool =>
    (q:ℝ) * (∑ i, (v i)^2) * u ≤ ∑ j, (∑ i, GS.Signs.bit (A j i) * v i)^2)).card:ℝ) ≤
    ((2:ℝ)^k)^q * Real.exp (-(q:ℝ)*(u-1-Real.log u)/2)

theorem linearConstruction : paperLinearConstruction := by
  intro d hd p hp; exact GS.dimension_many_equal_sinks d hd hp.1 hp.2
example : GS.Audit.paperLinearConstruction := GS.Audit.linearConstruction
#print axioms GS.Audit.linearConstruction
example : GS.Audit.signMatrixCounting := GS.Signs.sign_matrix_chi
#print axioms GS.Signs.sign_matrix_chi
open Filter
def paperEqualFixedOrder : Prop :=
  ∀ {p:ℝ}, 1/2<p → p<1 → ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ d:ℕ in atTop,
    between (equalMassCounts d p) (c*(d:ℝ)^(1/(2*(1-p)))) (C*(d:ℝ)^(1/(2*(1-p))))
example : GS.Audit.paperEqualFixedOrder := GS.EqualLadder.equal_fixed_order
#print axioms GS.EqualLadder.equal_fixed_order
def paperJointUpper : Prop := ∀ (d n:ℕ→ℕ)(p:ℕ→ℝ), Tendsto d atTop atTop →
    (∀ j,p j∈Set.Ioo (1/2:ℝ) 1) → Tendsto p atTop (nhds 1) → (∀ j,n j∈equalMassCounts (d j) (p j)) →
    ∀ ε:ℝ,0<ε → ∀ᶠ j in atTop, ((n j:ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ))≤1+ε
example : GS.Audit.paperJointUpper := GS.JointUpper.actual_joint_upper
#print axioms GS.JointUpper.actual_joint_upper
def paperSourceTransfer : Prop := ∀ {d n:ℕ}{p:ℝ},0<p → p<1 → ∀ {H:Option ℕ}{R:Option ℝ},
    n∈starSinkCounts d p H R → n∈sourceDegrees d p H R
example : GS.Audit.paperSourceTransfer := GS.star_to_source
#print axioms GS.star_to_source
def fixedTheoremPaper : Prop :=
  ∀ p : ℝ, 1/2 < p → p < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    let dist := (d:ℝ)^(1/(2*(1-p)))
    let unif := fun (s : Set ℕ) (x : ℝ) => ∃ m : ℕ, IsGreatest s m ∧ c*x ≤ (m:ℝ) ∧ (m:ℝ) ≤ C*x
    unif (branchDegrees d p) (dist*Real.log d) ∧
    unif ((fun n:ℕ=>n+1) '' starSinkCounts d p none none) (dist*Real.log d) ∧
    unif (sourceDegrees d p none none) (dist*Real.log d) ∧
    ∀ H R, (∀ h∈H,1≤h) → (∀ r∈R,1≤r) →
      unif (starSinkCounts d p H R) (dist*massFactor d H R) ∧
      unif (sourceDegrees d p H R) (dist*massFactor d H R)
example : GS.Audit.fixedTheoremPaper := GS.theorem_1_1
#print axioms GS.theorem_1_1
open scoped Topology

/-- Independently transcribed V2 (1.2); N and its dimensional supremum are
attained for each admissible dimension. The limit p→1 is one sided. -/
def jointTheoremPaper : Prop :=
  ∃ N : ℕ → ℝ → ℕ,
    (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2 : ℝ) 1,
       IsGreatest (equalMassCounts d p) (N d p)) ∧
    (∀ (d : ℕ → ℕ) (p : ℕ → ℝ), Tendsto d atTop atTop →
       Tendsto p atTop (𝓝[<] (1:ℝ)) →
       Tendsto (fun i => ((N (d i) (p i):ℝ) ^ (2*(1-p i)) - 1) /
           ((1-p i)*(d i:ℝ))) atTop (𝓝 1) ∧
       ∀ c : ℝ, 0 ≤ c → Tendsto (fun i => (1-p i)*(d i:ℝ)) atTop (𝓝 c) →
         Tendsto (fun i => Real.log (N (d i) (p i)) / (d i:ℝ)) atTop
           (𝓝 (if c = 0 then 1/2 else Real.log (1+c) / (2*c)))) ∧
    ∃ M : ℕ → ℕ,
      (∀ d ≥ 2, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) (M d)) ∧
      Tendsto (fun d => Real.log (M d)/(d:ℝ)) atTop (𝓝 (1/2:ℝ))
example : GS.Audit.jointTheoremPaper := GS.theorem_1_2
#print axioms GS.theorem_1_2

end GS.Audit
