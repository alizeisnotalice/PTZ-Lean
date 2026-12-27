import PlanarFourier.Grid
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric Function
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators SchwartzMap
noncomputable section

/-- Sum of actual successive increments of an ordered list of cutoffs. -/
def jumpMass {α:Type*}(r:ℝ)(F:α → ℂ):List α → ℝ≥0∞
  | []=>0
  | [_]=>0
  | u::v::rest=>ENNReal.ofReal (‖F v-F u‖^r)+jumpMass r F (v::rest)

/-- The initial jump from zero of the manuscript's V₀. -/
def initialJumpMass {α:Type*}(r:ℝ)(F:α → ℂ):List α → ℝ≥0∞
  | []=>0
  | u::rest=>ENNReal.ofReal (‖F u‖^r)+jumpMass r F (u::rest)

abbrev OrderedSubsequence (D:Finset ℝ):Type:=
  {l:List {x:ℝ // x∈D} // l.Pairwise (fun u v=>u.1<v.1)}

def finiteVariationSq (D:Finset ℝ)(r:ℝ)(F:ℝ → ℂ):ℝ≥0∞:=
  ⨆ l:OrderedSubsequence D, (jumpMass r (fun u=>F u.1) l.1)^(2/r)

def finiteVariation0Sq (D:Finset ℝ)(r:ℝ)(F:ℝ → ℂ):ℝ≥0∞:=
  ⨆ l:OrderedSubsequence D, (initialJumpMass r (fun u=>F u.1) l.1)^(2/r)

def flatIntegral (h:ℝ → ℂ)(v t:ℝ):ℂ:=
  ∫ s in Iic v,cis2pi (s*t)*h s

/-- Explicit external input, exactly finite-set consequence of Theorem
1.2 in Oberlin–Seeger–Tao–Thiele–Wright (JEMS 14 (2012), 421–464, DOI 10.4171/JEMS/307) at p=2, r>2,
in the Fourier-integral convention of the manuscript. This is a Prop,
NOT an axiom, and is NOT established by the current development.
It includes all finite sets simultaneously with one constant C_r.
The initial jump is handled separately by prepending a lower cutoff
where compactly supported frequency data has zero primitive. -/
def VariationCarlesonInput : Prop:=
  ∀ r:ℝ,2<r → ∃ C:ℝ,0<C∧∀ h:𝓢(ℝ,ℂ),∀ D:Finset ℝ,
    (∫⁻t,finiteVariationSq D r (fun v=>flatIntegral h v t))≤
      ENNReal.ofReal (C^2)*energy volume h

def meshValues (j:ℕ):Finset ℝ:=(meshIndex j).image (mesh j)

def sectorCount (j:ℕ):ℕ:=⌈100*gridSide j⌉₊

def centerAngle (j:ℕ)(k:Fin (sectorCount j)):ℝ:=
  2*Real.pi*((k:ℝ)+1/2)/(sectorCount j:ℝ)

def centerVec (j:ℕ)(k:Fin (sectorCount j)):E:=
  planeChart.symm (Real.cos (centerAngle j k),Real.sin (centerAngle j k))

def pointAngle (ξ:E):ℝ:=
  let θ:=Complex.arg ⟨ξ 0,ξ 1⟩
  if 0≤θ then θ else θ+2*Real.pi

def sector (j:ℕ)(k:Fin (sectorCount j)):Set E:=
  {ξ| 2*Real.pi*k/(sectorCount j:ℝ) ≤ pointAngle ξ ∧
    pointAngle ξ < 2*Real.pi*((k:ℝ)+1)/(sectorCount j:ℝ)}

def sectorSupported (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):Prop:=
  ∀ᵐ ξ∂(volume:Measure E),ξ ∉ (annulus∩sector j k) → g ξ=0

/-- Literal Lemma 2.2, on the equal-angle sector and all finite mesh
cutoffs, with the initial jump included. -/
def ManuscriptLemma22:Prop:=
  ∀ r:ℝ,2<r → ∃ C:ℝ,0<C∧∀j:ℕ,1≤j → ∀ k:Fin (sectorCount j),∀g:ActualL2,sectorSupported j k g→
    (∫⁻ x,finiteVariation0Sq (meshValues j) r (fun u=>P g u x))≤
      ENNReal.ofReal (C^2)*energy volume g

end
end PlanarFourier
