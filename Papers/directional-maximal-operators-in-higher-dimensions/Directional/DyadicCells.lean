import Directional.LowLineKernel
import Directional.ActualDirectionalSequence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
variable {n:ℕ}
def dyadicLabel (x:ℝ):ℤ:=⌈Real.log x/Real.log 2⌉-1
lemma dyadicLabel_bounds {x:ℝ}(hx:0<x):(2:ℝ)^(dyadicLabel x)<x∧x≤(2:ℝ)^(dyadicLabel x+1):=by
  have h2:0<Real.log 2:=Real.log_pos (by norm_num)
  have h1:((dyadicLabel x:ℤ):ℝ)<Real.log x/Real.log 2:=by
    unfold dyadicLabel
    push_cast
    linarith [Int.ceil_lt_add_one (Real.log x/Real.log 2)]
  have h3:Real.log x/Real.log 2 ≤ ((dyadicLabel x+1:ℤ):ℝ):=by
    unfold dyadicLabel
    norm_num
    exact Int.le_ceil _
  constructor
  · apply (Real.log_lt_log_iff (by positivity) hx).1
    rw [Real.log_zpow]
    exact (lt_div_iff₀ h2).1 h1
  · apply (Real.log_le_log_iff hx (by positivity)).1
    rw [Real.log_zpow]
    exact (div_le_iff₀ h2).1 h3

def vectorLabel (u:DSpace n)(s:CoordinatePair (n+1)):ℤ:=dyadicLabel (u s.val.2/u s.val.1)
def cellLabels (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1))):Finset (Γ→ℤ):=
  S.image (fun u s=>vectorLabel u s.val)
def directionCell (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ):Set (DSpace n):=
  {u∈(↑S:Set (DSpace n))|∀s:Γ,vectorLabel u s.val=l s}
lemma directionCell_subset (S:Finset (DSpace n))(Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ):
    directionCell S Γ l⊆(↑S:Set (DSpace n)):=fun u h=>h.1
lemma directionCell_slice (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(l:Γ→ℤ)(s:Γ):
    directionCell S Γ l⊆ratioSlice (coordForm s.val.val.1) (coordForm s.val.val.2) (l s) S:=by
  intro u hu
  have hv:=hS u hu.1
  have h:=dyadicLabel_bounds (div_pos (hv s.val.val.2) (hv s.val.val.1))
  rw [←show vectorLabel u s.val=dyadicLabel (u s.val.val.2/u s.val.val.1) from rfl, hu.2 s] at h
  refine ⟨hu.1,?_⟩
  change u s.val.val.1≠0∧(2:ℝ)^(l s)< |u s.val.val.2/u s.val.val.1|∧|u s.val.val.2/u s.val.val.1| ≤ (2:ℝ)^(l s+1)
  rw [abs_of_pos (div_pos (hv _) (hv _))]
  exact ⟨(hv _).ne',h⟩
lemma directionCell_energy (S:Finset (DSpace n))(hS:∀u∈S,∀i,0<u i)
    (Γ:Finset (CoordinatePair (n+1)))(hΓ:Γ.Nonempty)(l:Γ→ℤ){p:ℝ}(hp:1<p){B:ℝ≥0∞}
    (hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l S) p B):
    AllLineEnergy (directionCell S Γ l) p B:=by
  obtain ⟨s,hs⟩:=hΓ
  let t:Γ:=⟨s,hs⟩
  intro f hf
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (lineMax_mono (directionCell_slice S hS Γ l t) f x)
    (by linarith:0≤p))).trans (hB s (l t) f hf)
end
end Directional
