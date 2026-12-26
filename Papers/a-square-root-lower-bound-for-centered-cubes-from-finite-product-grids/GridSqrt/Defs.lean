import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual definitions for the five numbered results of Hexagon 2612.03476v1.
No mathematical conclusion is assumed by these definitions. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal BigOperators Topology

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Label (n m : ℕ) := Fin n → Fin m
def ell : ℝ := log 2
def a (m : ℕ) : ℝ := 1 - 1/(m:ℝ)
def P (m : ℕ) : ℝ := 2*a m - 1/ell
def limitP : ℝ := 2 - 1/ell
def side (n j : ℕ) : ℝ := (2:ℝ)^((j:ℝ)/(n:ℝ))
def lastScale (n m : ℕ) : ℕ := ⌊(n:ℝ)*P m⌋₊
def halfWindow (n : ℕ) : ℕ := ⌊√(n:ℝ)⌋₊
def weight (n m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((m:ℝ)⁻¹)^n)
def validSpacing {n : ℕ} (m : ℕ) (d : Point n) : Prop :=
  ∀ i, d i ∈ Icc (1:ℝ) ((2:ℝ)^(P m))

/-- Literal closed axis-parallel centered cube of side b. -/
def cube {n : ℕ} (b : ℝ) (x : Point n) : Set (Point n) :=
  univ.pi (fun i => Icc (x i-b/2) (x i+b/2))

def gridPoint {n m : ℕ} (d : Point n) (k : Label n m) : Point n :=
  fun i => ((k i).val:ℝ)*d i

/-- Uniform atomic probability on all actual product-grid sites. -/
def gridMeasure {n : ℕ} (m : ℕ) (d : Point n) : Measure (Point n) :=
  ∑ k : Label n m, weight n m • Measure.dirac (gridPoint d k)

def measureAverage {n : ℕ} (μ : Measure (Point n)) (b : ℝ) (x : Point n) :
    ℝ≥0∞ :=
  μ (cube b x) / ENNReal.ofReal (b^n)

/-- True L¹ cube-average of the absolute value, as an extended nonnegative real. -/
def functionAverage {n : ℕ} (f : Point n → ℝ) (b : ℝ) (x : Point n) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ y in cube b x, |f y| ∂volume)/b^n)

def maximal {n : ℕ} (f : Point n → ℝ) (x : Point n) : ℝ≥0∞ :=
  ⨆ (b : ℝ) (_ : 0 < b), functionAverage f b x

def weakAdmissible (n : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ f : Point n → ℝ, Integrable f volume →
    ∀ lam : ℝ, 0 < lam →
      ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < maximal f x}
       ≤ C * ENNReal.ofReal (∫ x, |f x| ∂volume)

/-- Infimal weak (1,1) constant, allowing ∞ if no finite constant exists. -/
def best (n : ℕ) : ℝ≥0∞ :=
  ⨅ C : ℝ≥0∞, ⨅ (_ : weakAdmissible n C), C

def gridLevel {n : ℕ} (m : ℕ) (d : Point n) : Set (Point n) :=
  {x | ∃ j ≤ lastScale n m, weight n m ≤ measureAverage (gridMeasure m d) (side n j) x}

/-- Literal G_{n,m}: finite geometric scale set, non-strict level, supremum
over independently chosen admissible actual real spacings. -/
def gridBest (n m : ℕ) : ℝ≥0∞ :=
  ⨆ d : Point n, ⨆ (_ : validSpacing m d), weight n m * volume (gridLevel m d)

def integrand (p : ℝ) : ℝ := (1-ell*p)/√(p*(1-p))
def L (q : ℝ) : ℝ := (1/(2*√(2*π)))*(∫ p in 0..q, integrand p)

def scaledBest (n : ℕ) : ℝ≥0∞ := best n / ENNReal.ofReal (√(n:ℝ))
def scaledGrid (m n : ℕ) : ℝ≥0∞ := gridBest n m / ENNReal.ofReal (√(n:ℝ))

/-- Public Theorem 1.1. This is a statement definition, not an axiom. -/
def MainClaim : Prop :=
  ENNReal.ofReal (L limitP) ≤ Filter.liminf scaledBest atTop ∧
    (0.28838:ℝ) < L limitP

/-- Public Theorem 1.2, exact family and numerical coefficient. -/
def GridClaim : Prop :=
  (∀ m : ℕ, 4 ≤ m →
    ENNReal.ofReal (L (P m)) ≤ Filter.liminf (scaledGrid m) atTop) ∧
  (0.09515:ℝ) < L (P 4)

/-- Number of actual sites in one coordinate interval. -/
def sites (m : ℕ) (d b x : ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun k => ((k.val:ℝ)*d) ∈ Icc (x-b/2) (x+b/2))
def capture (m : ℕ) (d b x : ℝ) : ℕ := (sites m d b x).card

/-- The article's mixed spacing law: atom at S=0 and density 1/(2a) on (0,P). -/
def spacingLaw (m : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*a m*ell)) • Measure.dirac 0 +
  ENNReal.ofReal (1/(2*a m)) • volume.restrict (Ioo 0 (P m))

def siteLaw (m : ℕ) : Measure (Fin m) :=
  ∑ k : Fin m, ENNReal.ofReal ((m:ℝ)⁻¹) • Measure.dirac k

def noiseLaw (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b⁻¹) • volume.restrict (Icc (-b/2) (b/2))

abbrev CoordRaw (m : ℕ) := ℝ × (Fin m × ℝ)
def coordLaw (m : ℕ) (b : ℝ) : Measure (CoordRaw m) :=
  (spacingLaw m).prod ((siteLaw m).prod (noiseLaw b))

def rawSpacing {m : ℕ} (w : CoordRaw m) : ℝ := (2:ℝ)^w.1
def rawCenter {m : ℕ} (w : CoordRaw m) : ℝ :=
  (w.2.1.val:ℝ)*rawSpacing w+w.2.2

def rawCapture {m : ℕ} (b : ℝ) (w : CoordRaw m) : ℕ :=
  capture m (rawSpacing w) b (rawCenter w)

abbrev RawGrid (n m : ℕ) := Fin n → CoordRaw m
def jointLaw (n m j : ℕ) : Measure (RawGrid n m) :=
  Measure.pi (fun _ : Fin n => coordLaw m (side n j))

def gridOfRaw {n m : ℕ} (w : RawGrid n m) : Point n :=
  fun i => rawSpacing (w i)
def centerOfRaw {n m : ℕ} (w : RawGrid n m) : Point n :=
  fun i => rawCenter (w i)

def doubleCoords {n m : ℕ} (j : ℕ) (w : RawGrid n m) : Finset (Fin n) :=
  Finset.univ.filter (fun i => rawCapture (side n j) (w i)=2)
def doubleCount {n m : ℕ} (j : ℕ) (w : RawGrid n m) : ℕ :=
  (doubleCoords j w).card

def conditionedLaw (n m j : ℕ) (D : Finset (Fin n)) : Measure (RawGrid n m) :=
  cond (jointLaw n m j) {w | doubleCoords j w=D}

def newCount {n m : ℕ} (j h : ℕ) (w : RawGrid n m) : ℕ :=
  ((doubleCoords (j+h) w) \ (doubleCoords j w)).card

def lateEvent {n m : ℕ} (j : ℕ) (d : Point n) : Set (Point n) :=
  {x | 0 < measureAverage (gridMeasure m d) (side n j) x ∧
    (Finset.univ.filter (fun i : Fin n =>
       capture m (d i) (side n j) (x i)=2)).card = j ∧
    ∀ h : ℕ, 1≤h → j+h≤lastScale n m →
      (Finset.univ.filter (fun i : Fin n =>
         capture m (d i) (side n (j+h)) (x i)=2)).card < j+h}

def actualLateEvent {n m : ℕ} (j : ℕ) : Set (RawGrid n m) :=
  {w | centerOfRaw w ∈ lateEvent (m:=m) j (gridOfRaw w)}

/-- Actual one-coordinate single-to-double event, with original center sampled at b. -/
def transitionEvent (m : ℕ) (p u : ℝ) : Set (CoordRaw m) :=
  {w | rawCapture ((2:ℝ)^p) w = 1 ∧ rawCapture ((2:ℝ)^(p+u)) w = 2}

def Z (u : ℝ) : ℝ := (1+(2:ℝ)^u)/2
def F (p u : ℝ) : ℝ := Z u * (log (Z u)/ell) + p*(Z u-1)
def gamma0 (p : ℝ) : ℝ := (1+ell*p)/2
def rho (m : ℕ) : ℝ := a m*((2:ℝ)^(P m)-1)/(P m)

def shortEvent {n m : ℕ} (j H : ℕ) : Set (RawGrid n m) :=
  {w | ∀ h : ℕ, 1≤h → h≤H → newCount j h w < h}
def longEvent {n m : ℕ} (j : ℕ) : Set (RawGrid n m) :=
  {w | ∃ h : ℕ, halfWindow n<h ∧ j+h≤lastScale n m ∧ h≤newCount j h w}

end GridSqrt
