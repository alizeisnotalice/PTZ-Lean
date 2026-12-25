import R493.FourierInverse
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform RealInnerProductSpace Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def BallPorous {d : ℕ} (X : Set (DVec d)) (ν R : ℝ) : Prop :=
  ∀ x : DVec d,∃ z : DVec d,Metric.ball z (ν*R)⊆Metric.ball x (R/2) ∧
    Disjoint (Metric.ball z (ν*R)) X

def LinePorous {d : ℕ} (Y : Set (DVec d)) (ν R : ℝ) : Prop :=
  ∀ (x e : DVec d),‖e‖=1→∃ s : ℝ,|s|≤R/2 ∧
    Metric.ball (x+s•e) (ν*R)⊆Metric.ball x (R/2) ∧
    Disjoint (Metric.ball (x+s•e) (ν*R)) Y

def FreqSupport {d : ℕ} (f : ActualL2 d) (Y : Set (DVec d)) : Prop :=
  ∀ᵐ ξ : DVec d ∂volume,ξ∉Y→actualFourierL2 d f ξ=0

def regionEnergy {d : ℕ} (X : Set (DVec d)) (f : ActualL2 d) : ℝ≥0∞ :=
  ∫⁻ x in X,‖f x‖ₑ^2

def regionNorm {d : ℕ} (X : Set (DVec d)) (f : ActualL2 d) : ℝ :=
  Real.sqrt (regionEnergy X f).toReal

def GoodScales {d : ℕ} (ν : ℝ) (N : ℕ) (X Y : Set (DVec d)) (A B : Finset ℕ) : Prop :=
  A⊆Finset.range N ∧ B⊆Finset.range N ∧
  (∀ i∈A,BallPorous X ν ((2:ℝ)^(-((i:ℤ)+1)))) ∧
  (∀ j∈B,LinePorous Y ν ((2:ℝ)^j))

def coordBox {d : ℕ} (R : ℝ) : Set (DVec d) := {x|∀ i,|x i|≤R}

def PaperR493Upper : Prop :=
  ∀ d : ℕ,1≤d→∀ ν η : ℝ,0<ν→ν<1/4→0<η→
    ∃ C β : ℝ,0<C ∧ 0<β ∧
    ∀ a b : ℝ,0≤a→a≤1→0≤b→b≤1→a+b-1=η→
    ∀ N : ℕ,1≤N→∀ X Y : Set (DVec d),MeasurableSet X→MeasurableSet Y→
    ∀ A B : Finset ℕ,GoodScales ν N X Y A B→a*N≤A.card→b*N≤B.card→
    ∀ f : ActualL2 d,FreqSupport f Y→
      regionNorm X f≤C*((2:ℝ)^(-(N:ℤ)))^β*‖f‖

def PaperR493Sharp : Prop :=
  ∀ d : ℕ,1≤d→∀ ν a b : ℝ,0<ν→ν<1/4→0≤a→a≤1→0≤b→b≤1→a+b≤1→
    ∃ c : ℝ,0<c ∧ ∀ N : ℕ,1≤N→
      ∃ r s : ℝ,0<r ∧ 0<s ∧
      let X := Metric.closedBall (0:DVec d) r
      let Y := Metric.closedBall (0:DVec d) s
      X⊆coordBox 1 ∧ Y⊆coordBox ((2:ℝ)^N) ∧
      ∃ A B : Finset ℕ,GoodScales ν N X Y A B ∧ a*N≤A.card ∧ b*N≤B.card ∧
      ∃ f : 𝓢(DVec d,ℂ),f≠0 ∧ FreqSupport (schwartzEmbed d f) Y ∧
        regionNorm X (schwartzEmbed d f)=c*‖schwartzEmbed d f‖

end
end R493
