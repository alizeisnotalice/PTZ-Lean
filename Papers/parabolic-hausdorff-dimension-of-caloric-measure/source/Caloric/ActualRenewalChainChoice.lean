import Caloric.ActualRenewalFamilyHistory

/-! Exact actual finite decreasing-chain event factorization needed
by the deterministic section argument. Before adding a selected
older index i, every tested list has all indices >i. Its genuine
first-contact time depends only on the external non-i clocks and
Brownian path. The choice to continue to another index ℓ>i is
equivalent to a wholly external condition and one closed-window
test of index i at that elapsed true contact. Selection of i at
the final edge requires it to be actually open. No hidden
future selected-clock dependence. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory Function
set_option maxHeartbeats 650000

/-- Exact source choice of the smallest open index below current m.
This event is evaluated at the genuine current list's contact. -/
def renewalChoosesOlder {n:ℕ}(r:Fin n→ℝ)(w:RenewalFamily n)(s:ℝ)(m:ℕ)(ℓ:Fin n):Prop:=
  (ℓ:ℕ)<m∧renewalActualOpenAt (s/r ℓ) (w ℓ)∧
    ∀j:Fin n,(j:ℕ)<(ℓ:ℕ)→¬renewalActualOpenAt (s/r j) (w j)

/-- Strip out only the selected i from the external chain-choice
predicate. No values of w i are queried. -/
def renewalChoosesExternal {n:ℕ}(r:Fin n→ℝ)(w:RenewalFamily n)(s:ℝ)
    (m:ℕ)(ℓ i:Fin n):Prop:=
  (ℓ:ℕ)<m∧renewalActualOpenAt (s/r ℓ) (w ℓ)∧
    ∀j:Fin n,(j:ℕ)<(ℓ:ℕ)→ j≠i→¬renewalActualOpenAt (s/r j) (w j)

theorem renewalChoosesOlder_before_selected_factor {n:ℕ}(r:Fin n→ℝ)
    (w w':RenewalFamily n)(i ℓ:Fin n)(hi:(i:ℕ)<(ℓ:ℕ))
    (hSame:∀j,j≠i→ w j=w' j)(s:ℝ)(m:ℕ):
    renewalChoosesOlder r w s m ℓ↔
      renewalChoosesExternal r w' s m ℓ i∧¬renewalActualOpenAt (s/r i) (w i):=by
  have hℓ:ℓ≠i:=by intro he;subst ℓ;omega
  unfold renewalChoosesOlder renewalChoosesExternal
  constructor
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨h1,by rwa [←hSame ℓ hℓ],?_⟩,h3 i hi⟩
    intro j hj hji
    rw [←hSame j hji]
    exact h3 j hj
  · rintro ⟨⟨h1,h2,h3⟩,h4⟩
    refine ⟨h1,by rwa [hSame ℓ hℓ],?_⟩
    intro j hj
    by_cases hji:j=i
    · subst j;exact h4
    · rw [hSame j hji]
      exact h3 j hj hji

/-- A finite prescribed prefix of chosen indices >i factorizes
exactly into full external choice tests and the finite sequence of
closed tests of selected i at the elapsed contacts. When these
contacts are all ≤launch, previous results prove the actual
sectionwise input weight is measurable in the accepted past. -/
theorem renewalChain_prefix_factor {n N:ℕ}(r:Fin n→ℝ)
    (w w':RenewalFamily n)(i:Fin n)
    (hSame:∀j,j≠i→ w j=w' j)
    (I:Fin N→ Fin n)(hI:∀k,(i:ℕ)<(I k:ℕ))(M:Fin N→ℕ)(S:Fin N→ℝ):
    (∀k,renewalChoosesOlder r w (S k) (M k) (I k))↔
      (∀k,renewalChoosesExternal r w' (S k) (M k) (I k) i)∧
      (∀k,¬renewalActualOpenAt (S k/r i) (w i)):=by
  constructor
  · intro h
    exact ⟨fun k=>((renewalChoosesOlder_before_selected_factor r w w' i (I k) (hI k)
      hSame (S k) (M k)).mp (h k)).1,
      fun k=>((renewalChoosesOlder_before_selected_factor r w w' i (I k) (hI k)
      hSame (S k) (M k)).mp (h k)).2⟩
  · rintro ⟨hExt,hClosed⟩ k
    exact (renewalChoosesOlder_before_selected_factor r w w' i (I k) (hI k)
      hSame (S k) (M k)).mpr ⟨hExt k,hClosed k⟩

/-- Final selection of i has the opposite open test at new hit.
Everything about still older indices is externally determined. -/
theorem renewalChoosesOlder_selected_factor {n:ℕ}(r:Fin n→ℝ)
    (w w':RenewalFamily n)(i:Fin n)(hSame:∀j,j≠i→ w j=w' j)(s:ℝ)(m:ℕ):
    renewalChoosesOlder r w s m i↔
      ((i:ℕ)<m∧∀j:Fin n,(j:ℕ)<(i:ℕ)→¬renewalActualOpenAt (s/r j) (w' j))∧
      renewalActualOpenAt (s/r i) (w i):=by
  unfold renewalChoosesOlder
  constructor
  · rintro ⟨hm,ho,hC⟩
    refine ⟨⟨hm,?_⟩,ho⟩
    intro j hj
    have hne:j≠i:=by intro he;subst j;omega
    rw [←hSame j hne]
    exact hC j hj
  · rintro ⟨⟨hm,hC⟩,ho⟩
    refine ⟨hm,ho,?_⟩
    intro j hj
    have hne:j≠i:=by intro he;subst j;omega
    rw [hSame j hne]
    exact hC j hj

end Caloric.Actual
