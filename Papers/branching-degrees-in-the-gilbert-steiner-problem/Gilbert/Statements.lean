import Gilbert.Network
noncomputable section
open scoped Topology
open Filter Set
namespace GS

/-- Realized degrees in arbitrary optimal networks for the paper's cost. -/
def branchDegrees (d : ℕ) (p : ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (v : Space d), G.IsOptimal p ∧ G.IsBranch v ∧ G.degree v = n}

/-- The number counted here is the number of outgoing edges, exactly B₁−1. -/
def starSinkCounts (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (z v : Space d), G.IsOptimal p ∧ G.IsSingleSourceStar z v ∧
       G.restricted v H R ∧ G.degree v = n + 1}

def sourceDegrees (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : Set ℕ :=
 {n | ∃ (G : Network d) (z : Space d), G.IsOptimal p ∧ G.IsOnlySource z ∧
       G.restricted z H R ∧ G.degree z = n}

def equalMassCounts (d : ℕ) (p : ℝ) : Set ℕ := starSinkCounts d p (some 1) (some 1)

/-- Upper bounds apply to every attained degree; lower bounds demand an actual network. -/
def between (A : Set ℕ) (L U : ℝ) : Prop :=
  (∀ n ∈ A, (n:ℝ) ≤ U) ∧ ∃ n ∈ A, L ≤ (n:ℝ)

def massFactor (d : ℕ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  min (Real.log d) (min (H.elim (Real.log d) fun h => (h:ℝ)) (R.elim (Real.log d) fun r => 1+Real.log r))

/-- Paper V2 Theorem 1.1 expressed using attainable degrees and constants rather
than assuming maximal degrees exist. Option.none represents an unrestricted parameter. -/
def FixedExponentClaim : Prop :=
  ∀ p : ℝ, 1/2 < p → p < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ d : ℕ in atTop, let D := (d:ℝ)^(1/(2*(1-p))); let X := D * Real.log d
                        between (branchDegrees d p) (c*X) (C*X) ∧
                        between ((fun n : ℕ => n+1) '' starSinkCounts d p none none) (c*X) (C*X) ∧
                        between (sourceDegrees d p none none) (c*X) (C*X) ∧
                        ∀ H R, (∀ h ∈ H, 1 ≤ h) → (∀ r ∈ R, 1 ≤ r) →
                          let Y := D * massFactor d H R
                          between (starSinkCounts d p H R) (c*Y) (C*Y) ∧
                          between (sourceDegrees d p H R) (c*Y) (C*Y)

/-- The actual finite greatest equal-mass count is demanded separately; no
unbounded family can pass merely because Nat.sSup defaults to zero. -/
def jointTarget : Prop :=
  ∃ N : ℕ → ℝ → ℕ, (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, IsGreatest (equalMassCounts d p) (N d p)) ∧
    (∀ (d : ℕ → ℕ) (p : ℕ → ℝ), Tendsto d atTop atTop →
       (∀ t, p t ∈ Set.Ioo (1/2:ℝ) 1) → Tendsto p atTop (𝓝 1) →
       (Tendsto (fun t => ((N (d t) (p t) : ℝ)^(2*(1-p t))-1) / ((1-p t)*(d t:ℝ))) atTop (𝓝 1)) ∧
       ∀ c : ℝ, 0 ≤ c → Tendsto (fun t => (1-p t)*(d t:ℝ)) atTop (𝓝 c) →
         Tendsto (fun t => Real.log (N (d t) (p t)) / (d t:ℝ)) atTop
           (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c)))) ∧
    (∃ D : ℕ → ℕ, (∀ d ≥ 2, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) (D d)) ∧
       Tendsto (fun d : ℕ => Real.log (D d) / (d:ℝ)) atTop (𝓝 (1/2:ℝ)))
end GS
