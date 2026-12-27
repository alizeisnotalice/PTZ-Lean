import Caloric.ActualEssentialBoundary
import Caloric.ActualOrdinaryDifferential
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual analytic comparison classes for BG §3, finite bounded-domain
case. The independent cylinder tests use real time derivatives and
spatial derivatives of real functions, NOT Brownian exit probabilities.
The classical C^{2,1} test includes all spatial and time derivatives
jointly continuous in the interior, continuous on the closed cylinder.
Analytic class and stochastic mean class are kept distinct. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1800000

def bgCylinder {n:ℕ}(x:Spatial n)(r a b:ℝ):Set (OrdinaryST n):=
  ball x r ×ˢ Ioo a b

def bgClosedCylinder {n:ℕ}(x:Spatial n)(r a b:ℝ):Set (OrdinaryST n):=
  closedBall x r ×ˢ Icc a b

def bgParabolicCylinderBoundary {n:ℕ}(x:Spatial n)(r a b:ℝ):Set (OrdinaryST n):=
  (closedBall x r ×ˢ {a}) ∪ (sphere x r ×ˢ Icc a b)

theorem bgClosedCylinder_compact {n:ℕ}(x:Spatial n)(r a b:ℝ):
    IsCompact (bgClosedCylinder x r a b):=
  (isCompact_closedBall x r).prod isCompact_Icc

theorem bgParabolicCylinderBoundary_compact {n:ℕ}(x:Spatial n)(r a b:ℝ):
    IsCompact (bgParabolicCylinderBoundary x r a b):=
  ((isCompact_closedBall x r).prod isCompact_singleton).union
    ((isCompact_sphere x r).prod isCompact_Icc)

theorem bgParabolicCylinderBoundary_subset {n:ℕ}(x:Spatial n)(r a b:ℝ)
    (hab:a≤b):bgParabolicCylinderBoundary x r a b⊆bgClosedCylinder x r a b:=by
  rintro z (h|h)
  · exact ⟨h.1,by simpa [show z.2=a from h.2] using (show a∈Icc a b from ⟨le_rfl,hab⟩)⟩
  · exact ⟨sphere_subset_closedBall h.1,h.2⟩

theorem bgCylinder_subset_closed {n:ℕ}(x:Spatial n)(r a b:ℝ):
    bgCylinder x r a b⊆bgClosedCylinder x r a b:=by
  rintro z ⟨hx,ht⟩
  exact ⟨ball_subset_closedBall hx,Ioo_subset_Icc_self ht⟩

def bgTimePartial {n:ℕ}(h:OrdinaryST n→ℝ)(z:OrdinaryST n):ℝ:=
  deriv (fun t:ℝ=>h (z.1,t)) z.2

def bgSpatialLine {n:ℕ}(h:OrdinaryST n→ℝ)(z:OrdinaryST n)(i:Fin n)(s:ℝ):ℝ:=
  h (z.1+s • (EuclideanSpace.basisFun (Fin n) ℝ) i,z.2)

def bgSpaceSecond {n:ℕ}(h:OrdinaryST n→ℝ)(z:OrdinaryST n)(i:Fin n):ℝ:=
  deriv (deriv (bgSpatialLine h z i)) 0

def bgLineDefect {n:ℕ}(h:OrdinaryST n→ℝ)(z:OrdinaryST n):ℝ:=
  (∑ i:Fin n,bgSpaceSecond h z i)-bgTimePartial h z

/-- Classical interior C^{2,1} regularity, without requiring mixed
space-time derivatives of order >1 in time. -/
def bgC21 {n:ℕ}(U:Set (OrdinaryST n))(h:OrdinaryST n→ℝ):Prop:=
  ContinuousOn h U ∧
  (∀ t:ℝ,ContDiffOn ℝ 2 (fun x:Spatial n=>h (x,t)) {x|(x,t)∈U}) ∧
  (∀ x:Spatial n,ContDiffOn ℝ 1 (fun t:ℝ=>h (x,t)) {t|(x,t)∈U}) ∧
  ContinuousOn (fun z:OrdinaryST n=>fderiv ℝ (fun x:Spatial n=>h (x,z.2)) z.1) U ∧
  ContinuousOn (fun z:OrdinaryST n=>
    fderiv ℝ (fun x:Spatial n=>fderiv ℝ (fun y:Spatial n=>h (y,z.2)) x) z.1) U ∧
  ContinuousOn (bgTimePartial h) U

def bgClassicalTemperature {n:ℕ}(U:Set (OrdinaryST n))(h:OrdinaryST n→ℝ):Prop:=
  bgC21 U h ∧ ∀ z∈U,bgLineDefect h z=0

/-- The comparison is analytic: on every genuine compact interior
cylinder compare against classical temperatures, prescribed only on
the bottom and spatial sides, never the future/top. -/
def bgCylinderComparison {n:ℕ}(Ω:Set (SpaceTime n))(v:SpaceTime n→EReal):Prop:=
  ∀ (x:Spatial n) (r a b:ℝ),0<r→a<b→
    paraMake '' bgClosedCylinder x r a b⊆Ω→
    ∀ h:OrdinaryST n→ℝ,ContinuousOn h (bgClosedCylinder x r a b)→
      bgClassicalTemperature (bgCylinder x r a b) h→
      (∀ z∈bgParabolicCylinderBoundary x r a b,(h z:EReal)≤v (paraMake z))→
      ∀ z∈bgCylinder x r a b,(h z:EReal)≤v (paraMake z)

def bgHypertemperature {n:ℕ}(Ω:Set (SpaceTime n))(v:SpaceTime n→EReal):Prop:=
  LowerSemicontinuousOn v Ω ∧ bgCylinderComparison Ω v

/-- Convergence at a normal point uses all approaches within Ω;
semi-singular points use only the strict physical future. The
singular boundary is never prescribed. -/
def bgBoundaryApproach {n:ℕ}(Ω:Set (SpaceTime n))(e:SpaceTime n):Set (SpaceTime n):=
  if e∈bgNormalBoundary Ω then Ω
  else Ω∩{z|timeValue e.2<timeValue z.2}

def bgPerronBoundaryLower {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)
    (v:SpaceTime n→EReal):Prop:=
  ∀ e∈bgEssentialBoundary Ω,∀ ε:ℝ,0<ε→
    ∀ᶠ z in 𝓝[bgBoundaryApproach Ω e] e,((f e-ε:ℝ):EReal)≤v z

def bgPerronUpperClass {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)
    (v:SpaceTime n→EReal):Prop:=
  bgHypertemperature Ω v ∧ (∃ L:ℝ,∀ z∈Ω,(L:EReal)≤v z) ∧
    bgPerronBoundaryLower Ω f v

def bgPerronLowerClass {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)
    (v:SpaceTime n→EReal):Prop:=
  bgPerronUpperClass Ω (fun z=>-f z) (fun z=>-v z)

def bgPerronUpper {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)(z:SpaceTime n):EReal:=
  sInf {a|∃v:SpaceTime n→EReal,bgPerronUpperClass Ω f v ∧ a=v z}

def bgPerronLower {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)(z:SpaceTime n):EReal:=
  sSup {a|∃v:SpaceTime n→EReal,bgPerronLowerClass Ω f v ∧ a=v z}

theorem bgBoundaryApproach_normal {n:ℕ}{Ω:Set (SpaceTime n)}{e:SpaceTime n}
    (he:e∈bgNormalBoundary Ω):bgBoundaryApproach Ω e=Ω:=by simp [bgBoundaryApproach,he]

theorem bgBoundaryApproach_semisingular {n:ℕ}{Ω:Set (SpaceTime n)}{e:SpaceTime n}
    (he:e∈bgSemiSingularBoundary Ω):
    bgBoundaryApproach Ω e=Ω∩{z|timeValue e.2<timeValue z.2}:=by
  simp [bgBoundaryApproach,he.1.2]

theorem bgPerronUpperClass_top {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ):
    bgPerronUpperClass Ω f (fun _=>⊤):=by
  refine ⟨⟨lowerSemicontinuous_const.lowerSemicontinuousOn Ω,?_⟩,⟨0,fun _ _=>le_top⟩,?_⟩
  · intro x r a b hr hab hS h hc hTemp hB z hz
    exact le_top
  · intro e he ε hε
    exact Eventually.of_forall fun _=>le_top

theorem bgPerronUpper_le_member {n:ℕ}{Ω:Set (SpaceTime n)}{f:SpaceTime n→ℝ}
    {v:SpaceTime n→EReal}(hv:bgPerronUpperClass Ω f v)(z:SpaceTime n):
    bgPerronUpper Ω f z≤v z:=sInf_le ⟨v,hv,rfl⟩

theorem bgPerronLower_ge_member {n:ℕ}{Ω:Set (SpaceTime n)}{f:SpaceTime n→ℝ}
    {v:SpaceTime n→EReal}(hv:bgPerronLowerClass Ω f v)(z:SpaceTime n):
    v z≤bgPerronLower Ω f z:=le_sSup ⟨v,hv,rfl⟩

/-- Pointwise lower class as negative upper class, preserving the
proper extended-real infinities. -/
theorem bgPerronLower_neg_upper {n:ℕ}(Ω:Set (SpaceTime n))(f:SpaceTime n→ℝ)
    (z:SpaceTime n):bgPerronLower Ω f z= -bgPerronUpper Ω (fun w=>-f w) z:=by
  apply le_antisymm
  · apply sSup_le
    rintro a ⟨v,hv,rfl⟩
    have h:=bgPerronUpper_le_member hv z
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h
  · apply EReal.neg_le_neg_iff.mp
    rw [neg_neg]
    apply le_sInf
    rintro a ⟨v,hv,rfl⟩
    have hL:bgPerronLowerClass Ω f (fun w=>-v w):=by
      simpa [bgPerronLowerClass] using hv
    have h:=bgPerronLower_ge_member hL z
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h

end Caloric.Actual
