import R368.ActualCoefficientMap
import Mathlib.Data.Nat.Pairing
namespace R368
open scoped InnerProductSpace BigOperators ENNReal
noncomputable section
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every orthonormal-basis vector occurs at arbitrarily large indices. -/
def repeatedBasis (b:HilbertBasis ℕ 𝕜 H) (n:ℕ):H:=b (Nat.unpair n).2

lemma repeatedBasis_complete (b:HilbertBasis ℕ 𝕜 H):
    (Submodule.span 𝕜 (Set.range (repeatedBasis b))).topologicalClosure=⊤:=by
  have he:Set.range (repeatedBasis b)=Set.range b:=by
    ext x
    constructor
    · rintro ⟨n,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨j,rfl⟩;refine ⟨Nat.pair 0 j,?_⟩;simp [repeatedBasis,Nat.unpair_pair]
  rw [he]
  exact b.dense_span

/-- The manuscript's extreme case: a complete repeated basis and the
prescribed weights η_n=n (positive indexing) force D∞={0}. -/
theorem repeatedBasis_coeffDomain_trivial (b:HilbertBasis ℕ 𝕜 H) (w:ℕ→ℝ)
    (hw:∀ n:ℕ,(n:ℝ)+1≤w n) (x:H):
    inCoeffDomain (𝕜:=𝕜) (repeatedBasis b) w x ↔ x=0:=by
  classical
  constructor
  · rintro ⟨M,hM⟩
    apply b.repr.injective
    ext j
    rw [HilbertBasis.repr_apply_apply,map_zero]
    have h0:‖⟪b j,x⟫_𝕜‖=0:=by
      by_contra hn
      have hpos:0<‖⟪b j,x⟫_𝕜‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      obtain ⟨m,hm⟩:=exists_nat_gt (M/‖⟪b j,x⟫_𝕜‖)
      let k:=Nat.pair m j
      have hmk:(m:ℝ)≤k:=by exact_mod_cast Nat.left_le_pair m j
      have h1:=hM (show w k*‖⟪repeatedBasis b k,x⟫_𝕜‖ ∈ Set.range (fun n=>w n*‖⟪repeatedBasis b n,x⟫_𝕜‖) from ⟨k,rfl⟩)
      have h2:repeatedBasis b k=b j:=by simp [repeatedBasis,k,Nat.unpair_pair]
      rw [h2] at h1
      have h3:= (div_lt_iff₀ hpos).mp hm
      have h4: (m:ℝ)*‖⟪b j,x⟫_𝕜‖≤w k*‖⟪b j,x⟫_𝕜‖:=
        mul_le_mul_of_nonneg_right (hmk.trans (by linarith [hw k])) (norm_nonneg _)
      linarith
    exact norm_eq_zero.mp h0
  · rintro rfl
    exact ⟨0,by rintro _ ⟨n,rfl⟩;simp⟩

end
end R368
