import Gilbert.FrameColumns
noncomputable section
open scoped BigOperators
namespace GS.Signs
abbrev Word (k : ℕ) := (S : Finset (Fin k)) × (S→Bool)
def wordCoeff {k : ℕ} (w : Word k) (i : Fin k) : ℝ :=
  if h : i∈w.1 then bit (w.2 ⟨i,h⟩) else 0
def tests (k s : ℕ) : Finset (Word k) := (Finset.univ.powersetCard s).sigma (fun _ => Finset.univ)

theorem coeff_energy {k : ℕ} (w : Word k) : (∑ i,(wordCoeff w i)^2)=(w.1.card:ℝ) := by
  classical
  have point (i : Fin k) : (wordCoeff w i)^2 = if i∈w.1 then 1 else 0 := by
    by_cases hi : i∈w.1
    · simp only [wordCoeff,dif_pos hi,if_pos hi]
      cases w.2 ⟨i,hi⟩ <;> norm_num [bit]
    · simp [wordCoeff,hi]
  simp [point]

theorem mem_tests {k s : ℕ} {w : Word k} : w∈tests k s ↔ w.1.card=s := by
  classical
  simp [tests,Finset.mem_powersetCard]

theorem count_tests (k s : ℕ) : (tests k s).card=k.choose s*2^s := by
  classical
  rw [tests, Finset.card_sigma]
  calc
    _ = ∑ _ ∈ Finset.univ.powersetCard s, 2^s := by
      apply Finset.sum_congr rfl; intro S hS
      have eq := (Finset.mem_powersetCard.mp hS).2
      simp [eq]
    _ = _ := by simp [Finset.card_powersetCard]

/-- An actual Euclidean frame satisfying every signed subset test, simultaneously,
under the stated explicit sum of failure probabilities. -/
theorem sparse_frame (k q : ℕ) (hq : 0<q) (u : ℕ→ℝ) (h1 : ∀ s∈Finset.Icc 1 k,1≤u s)
    (budget : (∑ s∈Finset.Icc 1 k, ((k.choose s:ℝ)*2^s)*
      Real.exp (-(q:ℝ)*(u s-1-Real.log (u s))/2)) < 1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧ ∀ w : Word k, w.1.Nonempty →
      ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*u w.1.card := by
  classical
  let T := (Finset.Icc 1 k).sigma (fun s => tests k s)
  have hb : (∑ z∈T, Real.exp (-(q:ℝ)*(u z.1-1-Real.log (u z.1))/2)) < 1 := by
    dsimp only [T]; rw [Finset.sum_sigma]
    simpa only [Finset.sum_const,nsmul_eq_mul,count_tests,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using budget
  obtain ⟨E,unit,size⟩ := exists_frame T k q hq (fun z => wordCoeff z.2) (fun z => u z.1)
    (fun z hz => h1 _ (Finset.mem_sigma.mp hz).1) (fun z hz => by
      rw [coeff_energy,mem_tests.mp (Finset.mem_sigma.mp hz).2]
      exact Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_sigma.mp hz).1).1) hb
  refine ⟨E,unit,fun w hw => ?_⟩
  have hsk : w.1.card≤k := by simpa using Finset.card_le_univ w.1
  have hz : (⟨w.1.card,w⟩ : Σ _ : ℕ, Word k) ∈ T :=
    Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hw,hsk⟩,mem_tests.mpr rfl⟩
  simpa only [coeff_energy] using size ⟨w.1.card,w⟩ hz
end GS.Signs
