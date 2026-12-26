import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Exact strict angle condition, not merely an antipodal or non-obtuse set. -/
def IsAcute {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Set E) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ z∈S, x≠y → x≠z → y≠z →
    0 < ⟪x-y,z-y⟫_ℝ

/-- The exact main paper statement, expressed without any geometric or
probabilistic premise. Strict inequality at the original numerical constant. -/
def MainClaim : Prop :=
  ∀ d : ℕ, 2≤d → ∀ S : Finset (Point d), IsAcute (S : Set (Point d)) →
    (S.card : ℝ) < (1999/2000 : ℝ)*(2:ℝ)^d

theorem IsAcute.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Set E} (hS : IsAcute S) (h : T⊆S) : IsAcute T :=
  fun x hx y hy z hz hxy hxz hyz => hS x (h hx) y (h hy) z (h hz) hxy hxz hyz

theorem IsAcute.translate {d : ℕ} {S : Set (Point d)} (hS : IsAcute S)
    (a : Point d) : IsAcute ((fun x => x+a) '' S) := by
  rintro x ⟨x,hx,rfl⟩ y ⟨y,hy,rfl⟩ z ⟨z,hz,rfl⟩ hxy hxz hyz
  have hxy' : x≠y := fun h => hxy (congrArg (fun x=>x+a) h)
  have hxz' : x≠z := fun h => hxz (congrArg (fun x=>x+a) h)
  have hyz' : y≠z := fun h => hyz (congrArg (fun x=>x+a) h)
  simpa only [add_sub_add_right_eq_sub] using hS x hx y hy z hz hxy' hxz' hyz'

/-- True isometries of the ambient inner product preserve the exact condition. -/
theorem IsAcute.isometry_image {d k : ℕ} {S : Set (Point d)} (hS : IsAcute S)
    (T : Point d →ₗᵢ[ℝ] Point k) : IsAcute (T '' S) := by
  rintro x ⟨x,hx,rfl⟩ y ⟨y,hy,rfl⟩ z ⟨z,hz,rfl⟩ hxy hxz hyz
  have hxy' : x≠y := fun h => hxy (congrArg T h)
  have hxz' : x≠z := fun h => hxz (congrArg T h)
  have hyz' : y≠z := fun h => hyz (congrArg T h)
  rw [←map_sub T,←map_sub T,T.inner_map_map]
  exact hS x hx y hy z hz hxy' hxz' hyz'

end AcuteSets
