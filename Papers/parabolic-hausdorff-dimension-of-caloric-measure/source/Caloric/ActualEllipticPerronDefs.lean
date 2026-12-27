import Caloric.ActualHarmonicExit
import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
import Mathlib.Topology.Semicontinuity.Basic

/-! Independent **elliptic** Perron comparison. The test is Mathlib's
actual Laplacian-zero classical harmonic function, continuous on the
closed spatial ball. Neither Wiener measures nor parabolic comparison
occur in these definitions. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

def ellipticBallComparison {n:ℕ}(D:Set (Spatial n))(v:Spatial n→EReal):Prop:=
  ∀ (c:Spatial n)(r:ℝ),0<r→closedBall c r⊆D→
    ∀ h:Spatial n→ℝ, ContinuousOn h (closedBall c r)→
      InnerProductSpace.HarmonicOnNhd h (ball c r)→
      (∀ y∈sphere c r,(h y:EReal)≤v y)→
      ∀ y∈ball c r,(h y:EReal)≤v y

def ellipticHyperharmonic {n:ℕ}(D:Set (Spatial n))(v:Spatial n→EReal):Prop:=
  LowerSemicontinuousOn v D ∧ ellipticBallComparison D v

def ellipticBoundaryLower {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)
    (v:Spatial n→EReal):Prop:=
  ∀ e∈frontier D,∀ ε:ℝ,0<ε→∀ᶠ y in 𝓝[D] e,((f e-ε:ℝ):EReal)≤v y

def ellipticUpperClass {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)
    (v:Spatial n→EReal):Prop:=
  ellipticHyperharmonic D v ∧ (∃ L:ℝ,∀ y∈D,(L:EReal)≤v y) ∧
    ellipticBoundaryLower D f v

def ellipticLowerClass {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)
    (v:Spatial n→EReal):Prop:=
  ellipticUpperClass D (fun y=>-f y) (fun y=>-v y)

def harmonicPerronUpper {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)(x:Spatial n):EReal:=
  sInf {a|∃ v:Spatial n→EReal,ellipticUpperClass D f v ∧ a=v x}

def harmonicPerronLower {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)(x:Spatial n):EReal:=
  sSup {a|∃ v:Spatial n→EReal,ellipticLowerClass D f v ∧ a=v x}

theorem ellipticUpperClass_top {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ):
    ellipticUpperClass D f (fun _=>⊤):=by
  refine ⟨⟨lowerSemicontinuous_const.lowerSemicontinuousOn D,?_⟩,
    ⟨0,fun _ _=>le_top⟩,?_⟩
  · intro c r hr hsub h hh hH hb y hy
    exact le_top
  · intro e he ε hε
    exact Eventually.of_forall fun _=>le_top

theorem harmonicPerronUpper_le_member {n:ℕ}{D:Set (Spatial n)}{f:Spatial n→ℝ}
    {v:Spatial n→EReal}(hv:ellipticUpperClass D f v)(x:Spatial n):
    harmonicPerronUpper D f x≤v x:=sInf_le ⟨v,hv,rfl⟩

theorem harmonicPerronLower_ge_member {n:ℕ}{D:Set (Spatial n)}{f:Spatial n→ℝ}
    {v:Spatial n→EReal}(hv:ellipticLowerClass D f v)(x:Spatial n):
    v x≤harmonicPerronLower D f x:=le_sSup ⟨v,hv,rfl⟩

theorem harmonicPerronLower_neg_upper {n:ℕ}(D:Set (Spatial n))(f:Spatial n→ℝ)
    (x:Spatial n):harmonicPerronLower D f x= -harmonicPerronUpper D (fun y=>-f y) x:=by
  apply le_antisymm
  · apply sSup_le
    rintro a ⟨v,hv,rfl⟩
    have h:=harmonicPerronUpper_le_member hv x
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h
  · apply EReal.neg_le_neg_iff.mp
    rw [neg_neg]
    apply le_sInf
    rintro a ⟨v,hv,rfl⟩
    have hL:ellipticLowerClass D f (fun y=>-v y):=by
      simpa [ellipticLowerClass] using hv
    have h:=harmonicPerronLower_ge_member hL x
    simpa only [neg_neg] using EReal.neg_le_neg_iff.mpr h

theorem ellipticUpperClass_mono {n:ℕ}{D:Set (Spatial n)}{f g:Spatial n→ℝ}
    (hfg:∀y∈frontier D,f y≤g y){v:Spatial n→EReal}
    (hv:ellipticUpperClass D g v):ellipticUpperClass D f v:=by
  refine ⟨hv.1,hv.2.1,?_⟩
  intro e he ε hε
  filter_upwards [hv.2.2 e he ε hε] with y hy
  exact (EReal.coe_le_coe_iff.mpr (sub_le_sub_right (hfg e he) ε)).trans hy

theorem harmonicPerronUpper_mono {n:ℕ}{D:Set (Spatial n)}{f g:Spatial n→ℝ}
    (hfg:∀y∈frontier D,f y≤g y)(x:Spatial n):
    harmonicPerronUpper D f x≤harmonicPerronUpper D g x:=by
  apply le_sInf
  rintro a ⟨v,hv,rfl⟩
  exact harmonicPerronUpper_le_member (ellipticUpperClass_mono hfg hv) x

#print axioms harmonicPerronLower_neg_upper
#print axioms harmonicPerronUpper_mono
end Caloric.Actual
