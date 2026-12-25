import Gilbert.SparseEntropy
noncomputable section
open scoped BigOperators
namespace GS.Signs
def scopedTests {k : ℕ} (B : Finset (Fin k)) (s : ℕ) : Finset (Word k) :=
  (B.powersetCard s).sigma (fun _ => Finset.univ)

theorem mem_scoped {k s : ℕ} {B : Finset (Fin k)} {w:Word k} :
    w∈scopedTests B s ↔ w.1⊆B ∧ w.1.card=s := by
  simp [scopedTests,Finset.mem_powersetCard]

theorem count_scoped {k : ℕ} (B:Finset (Fin k)) (s:ℕ) :
    (scopedTests B s).card=B.card.choose s*2^s := by
  classical
  rw [scopedTests,Finset.card_sigma]
  calc
    _ = ∑ _∈B.powersetCard s, 2^s := by
      apply Finset.sum_congr rfl; intro S hS
      have h := (Finset.mem_powersetCard.mp hS).2
      simp [h]
    _ = _ := by simp [Finset.card_powersetCard]

/-- Distinct scopes may overlap freely. Each scope can test selected sizes with its
own threshold, e.g. all sizes within each level plus 2-sparse tests across levels. -/
theorem scope_frame {ι : Type*} [DecidableEq ι] (k q : ℕ) (hq:0<q) (F : Finset ι)
    (B : ι→Finset (Fin k)) (sizes : ι→Finset ℕ) (u : ι→ℕ→ℝ)
    (admiss : ∀ j∈F,∀ s∈sizes j, 0<s ∧ 1≤u j s)
    (budget : (∑ j∈F,∑ s∈sizes j, (((B j).card.choose s:ℝ)*2^s)*
       Real.exp (-(q:ℝ)*(u j s-1-Real.log (u j s))/2))<1) :
    ∃ E : Fin k→Space q,(∀ i,‖E i‖=1) ∧ ∀ j∈F,∀ w : Word k,w.1⊆B j →
      w.1.card∈sizes j → ‖∑ i,wordCoeff w i • E i‖^2 < (w.1.card:ℝ)*u j w.1.card := by
  classical
  let T := F.sigma (fun j => (sizes j).sigma (fun s => scopedTests (B j) s))
  let V := fun z : (Σ _ : ι, Σ _ : ℕ, Word k) => wordCoeff z.2.2
  let U := fun z : (Σ _ : ι, Σ _ : ℕ, Word k) => u z.1 z.2.1
  have admissT z (hz:z∈T) : 1≤U z ∧ 0<∑ i,(V z i)^2 := by
    obtain ⟨j,s,w⟩ := z
    obtain ⟨hj,hsw⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hs,hw⟩ := Finset.mem_sigma.mp hsw
    obtain ⟨hsp,hu⟩ := admiss j hj s hs
    refine ⟨hu,?_⟩
    change 0<∑ i,(wordCoeff w i)^2
    rw [coeff_energy,(mem_scoped.mp hw).2]; exact Nat.cast_pos.mpr hsp
  have hb : (∑ z∈T,Real.exp (-(q:ℝ)*(U z-1-Real.log (U z))/2))<1 := by
    dsimp only [T,U]; simp_rw [Finset.sum_sigma]
    simpa only [Finset.sum_const,nsmul_eq_mul,count_scoped,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using budget
  obtain ⟨E,hu,h⟩ := exists_frame T k q hq V U (fun z hz => (admissT z hz).1) (fun z hz => (admissT z hz).2) hb
  refine ⟨E,hu,fun j hj w hw hs => ?_⟩
  have hz : (⟨j,⟨w.1.card,w⟩⟩ : Σ _ : ι, Σ _ : ℕ, Word k)∈T :=
    Finset.mem_sigma.mpr ⟨hj,Finset.mem_sigma.mpr ⟨hs,mem_scoped.mpr ⟨hw,rfl⟩⟩⟩
  simpa only [V,U,coeff_energy] using h ⟨j,⟨w.1.card,w⟩⟩ hz

/-- A pointwise elementary chi-tail estimate near λ=1; no asymptotic Taylor
expansion or unspecified universal constant. -/
theorem small_chi {u : ℝ} (h0 : 0≤u) (h1:u≤1) : u^2/9 ≤ u-Real.log (1+u) := by
  let h := Real.sqrt (1+u)
  have sq : h^2=1+u := Real.sq_sqrt (by linarith)
  have pos : 0<h := Real.sqrt_pos.mpr (by linarith)
  have hi : h≤2 := by nlinarith
  have lo : 1≤h := by nlinarith
  have log := Real.log_le_sub_one_of_pos pos
  rw [←sq,Real.log_pow]; push_cast
  have fact : u=(h-1)*(h+1) := by nlinarith
  have ua : u≤3*(h-1) := by nth_rw 1 [fact]; nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have qa := mul_self_le_mul_self h0 ua
  nlinarith only [qa,log,sq]
end GS.Signs
