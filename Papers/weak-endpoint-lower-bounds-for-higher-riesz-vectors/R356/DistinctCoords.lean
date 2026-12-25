import Mathlib
import R356.Constants
import R356.AdditionAndMain

/-!
# R356: Products of Distinct Coordinates (Section 3)

This module formalizes Section 3 of R356:
- Ordered $k$-tuples of distinct indices $I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d$
  and monomials $P_I(\omega) = \prod_{a=1}^k \omega_{I(a)}$.
- Harmonicity: every second coordinate derivative vanishes, hence $\Delta P_I = 0$.
- Upper bound $F(\omega)^2 \le (\sum_i \omega_i^2)^k = 1$ (giving $L^2$ contraction).
- Union bound lower estimate:
  $$F(\omega)^2 \ge 1 - \binom{k}{2} \sum_{i=1}^d \omega_i^4.$$
- Uniform sphere moment identities ($d \ge 2$):
  from $4a = 2a + 6b$ (rotation by $\pi/4$ and sign symmetry) and $da + d(d-1)b = 1$,
  we obtain $b = \frac{1}{d(d+2)}$, $a = \frac{3}{d(d+2)}$, and $da = \frac{3}{d+2}$.
- Weak lower bound corollary:
  $$\int F \, d\nu \ge \max\left\{0, 1 - \frac{3\binom{k}{2}}{d+2}\right\}.$$
- Ordered vs. unordered subset scaling: $V_{\mathcal P} f = \sqrt{k!} \, V_{\mathcal U} f$,
  leaving the ratio $[T]_1 / \|V\|_2$ unchanged.
-/

open Real

namespace R356

/-- Monomial associated with an ordered tuple of distinct indices $I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d$:
$P_I(\omega) = \prod_{a=1}^k \omega_{I(a)}$. -/
def distinctCoordPoly {d k : ℕ} (I : Fin k ↪ Fin d) (ω : Fin d → ℝ) : ℝ :=
  ∏ a : Fin k, ω (I a)

/-- First coordinate derivative of `distinctCoordPoly I` with respect to coordinate $m$
is constant in $\omega_m$ (since $I$ is injective, $m$ appears at most once in the product). -/
theorem distinctCoordPoly_second_deriv_zero {d k : ℕ} (I : Fin k ↪ Fin d) (m : Fin d)
    (ω : Fin d → ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => distinctCoordPoly I (Function.update ω m s)) t)
      (ω m) = 0 := by
  by_cases hm : ∃ a₀ : Fin k, I a₀ = m
  · obtain ⟨a₀, ha₀⟩ := hm
    have hlin : ∀ s : ℝ, distinctCoordPoly I (Function.update ω m s) =
        (∏ a ∈ Finset.univ.erase a₀, ω (I a)) * s := by
      intro s
      unfold distinctCoordPoly
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      have h1 : Function.update ω m s (I a₀) = s := by rw [ha₀]; exact Function.update_self m s ω
      have h2 : ∀ a ∈ Finset.univ.erase a₀, Function.update ω m s (I a) = ω (I a) := by
        intro a ha
        have hne : I a ≠ m := fun h => (Finset.ne_of_mem_erase ha) (I.injective (h.trans ha₀.symm))
        exact Function.update_of_ne hne s ω
      rw [h1, Finset.prod_congr rfl h2, mul_comm]
    simp_rw [hlin]
    have hfirst : ∀ t : ℝ, deriv (fun s : ℝ => (∏ a ∈ Finset.univ.erase a₀, ω (I a)) * s) t =
        ∏ a ∈ Finset.univ.erase a₀, ω (I a) := by
      intro t
      simpa using (deriv_const_mul (∏ a ∈ Finset.univ.erase a₀, ω (I a)) (differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ => s) t))
    simp_rw [hfirst]
    exact deriv_const _ _
  · push_neg at hm
    have hconst : ∀ s : ℝ, distinctCoordPoly I (Function.update ω m s) = distinctCoordPoly I ω := by
      intro s
      unfold distinctCoordPoly
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [hm a]
    simp_rw [hconst]
    have hfirst : ∀ t : ℝ, deriv (fun _ : ℝ => distinctCoordPoly I ω) t = 0 :=
      fun t => deriv_const t _
    simp_rw [hfirst]
    exact deriv_const _ _

/-- Harmonicity of every distinct-coordinate monomial: $\Delta P_I(\omega) = 0$. -/
theorem distinctCoordPoly_harmonic {d k : ℕ} (I : Fin k ↪ Fin d) (ω : Fin d → ℝ) :
    ∑ m : Fin d,
      deriv (fun t : ℝ => deriv (fun s : ℝ => distinctCoordPoly I (Function.update ω m s)) t)
        (ω m) = 0 := by
  simp [distinctCoordPoly_second_deriv_zero]

/-- Squared length of the distinct-coordinate vector:
$F(\omega)^2 = \sum_{I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d} \prod_{a=1}^k \omega_{I(a)}^2$. -/
noncomputable def distinctVecSqLen {d k : ℕ} (ω : Fin d → ℝ) : ℝ :=
  ∑ I : Fin k ↪ Fin d, (distinctCoordPoly I ω) ^ 2

theorem distinctVecSqLen_eq_sum_prod_sq {d k : ℕ} (ω : Fin d → ℝ) :
    distinctVecSqLen (k := k) ω = ∑ I : Fin k ↪ Fin d, ∏ a : Fin k, (ω (I a)) ^ 2 := by
  unfold distinctVecSqLen distinctCoordPoly
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_pow]

/-- Expansion of $(\sum_i p_i)^k = \sum_{f : \mathrm{Fin}\, k \to \mathrm{Fin}\, d} \prod_a p_{f(a)}$. -/
theorem sum_pow_eq_sum_fun_prod {d k : ℕ} (p : Fin d → ℝ) :
    (∑ i : Fin d, p i) ^ k = ∑ f : Fin k → Fin d, ∏ a : Fin k, p (f a) := by
  rw [show (∑ i : Fin d, p i) ^ k = ∏ _a : Fin k, ∑ i : Fin d, p i by simp]
  exact Fintype.prod_sum (fun (_ : Fin k) (i : Fin d) => p i)

/-- Upper bound from Section 3: for $\omega \in S^{d-1}$ ($\sum_i \omega_i^2 = 1$),
$F(\omega)^2 \le 1$. -/
theorem distinctVecSqLen_le_one {d k : ℕ} (ω : Fin d → ℝ) (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    distinctVecSqLen (k := k) ω ≤ 1 := by
  rw [distinctVecSqLen_eq_sum_prod_sq]
  have h1 : ∑ I : Fin k ↪ Fin d, ∏ a : Fin k, (ω (I a)) ^ 2 =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin d) → Prop),
        ∏ a : Fin k, (ω (f a)) ^ 2 := by
    refine Finset.sum_bij (fun I _ => (I : Fin k → Fin d)) ?_ ?_ ?_ ?_
    · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.injective⟩
    · intro I₁ _ I₂ _ h; apply Function.Embedding.ext; intro a; exact congrFun h a
    · intro f hf
      refine ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
    · intro I _; rfl
  rw [h1]
  calc ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin d) → Prop),
          ∏ a : Fin k, (ω (f a)) ^ 2
      ≤ ∑ f : Fin k → Fin d, ∏ a : Fin k, (ω (f a)) ^ 2 := by
        exact Finset.sum_le_univ_sum_of_nonneg fun f =>
          Finset.prod_nonneg fun a _ => sq_nonneg _
    _ = (∑ i : Fin d, (ω i) ^ 2) ^ k := (sum_pow_eq_sum_fun_prod (fun i => (ω i) ^ 2)).symm
    _ = 1 := by rw [hω, one_pow]

/-- Collision probability for a fixed pair $a \ne b \in \mathrm{Fin}\, k$:
$\sum_{f(a)=f(b)} \prod_c p_{f(c)} = \left(\sum_i p_i^2\right) \left(\sum_i p_i\right)^{k-2}$. -/
theorem sum_collision_pair {d k : ℕ} (p : Fin d → ℝ) (hp : ∑ i : Fin d, p i = 1)
    {a b : Fin k} (hab : a ≠ b) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
      ∑ i : Fin d, (p i) ^ 2 := by
  have hk2 : 2 ≤ k := by
    have hcard : 2 ≤ Fintype.card (Fin k) :=
      Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    simpa using hcard
  let S : Finset (Fin k) := Finset.univ.erase b
  let e : {f : Fin k → Fin d // f a = f b} ≃ (S → Fin d) :=
    { toFun := fun f c => f.1 c.1
      invFun := fun g =>
        ⟨fun c => if h : c = b then g ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩
                  else g ⟨c, Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩⟩,
         by simp [hab]⟩
      left_inv := fun f => by
        ext c
        by_cases hc : c = b
        · subst hc; simp [f.2]
        · simp [hc]
      right_inv := fun g => by
        ext ⟨c, hc⟩
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        simp [hcb] }
  have hsum_eq :
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
      ∑ g : S → Fin d, ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) := by
    have hsub : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
        ∑ f : {f : Fin k → Fin d // f a = f b}, ∏ c : Fin k, p (f.1 c) := by
      exact (Finset.sum_subtype (Finset.univ.filter (fun f : Fin k → Fin d => f a = f b))
        (p := fun f : Fin k → Fin d => f a = f b) (by intro f; simp)
        (fun f => ∏ c : Fin k, p (f c)))
    rw [hsub]
    refine (Equiv.sum_comp e.symm (fun f : {f : Fin k → Fin d // f a = f b} => ∏ c : Fin k, p (f.1 c))).symm.trans ?_
    refine Fintype.sum_congr _ _ fun g => ?_
    let f := e.symm g
    have hf : ∀ c : S, f.1 c.1 = g c := by
      intro c
      have h := e.apply_symm_apply g
      simpa [e, f] using congrFun h c
    change ∏ c : Fin k, p (f.1 c) = ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c))
    rw [← Finset.mul_prod_erase Finset.univ (fun c => p (f.1 c)) (Finset.mem_univ b)]
    rw [← f.2]
    have hprod_S : ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) =
        p (f.1 a) * ∏ c ∈ S, p (f.1 c) := by
      have hg_eq : ∀ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) =
          (if c.1 = a then (p (f.1 c.1)) ^ 2 else p (f.1 c.1)) := by
        intro c; rw [hf c]
      simp_rw [hg_eq]
      rw [Finset.prod_coe_sort S (fun c => if c = a then (p (f.1 c)) ^ 2 else p (f.1 c))]
      have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
      rw [← Finset.mul_prod_erase S _ haS]
      rw [← Finset.mul_prod_erase S (fun c => p (f.1 c)) haS]
      simp only [↓reduceIte]
      have hrest : ∏ c ∈ S.erase a, (if c = a then (p (f.1 c)) ^ 2 else p (f.1 c)) =
          ∏ c ∈ S.erase a, p (f.1 c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        simp [Finset.ne_of_mem_erase hc]
      rw [hrest]; ring
    exact hprod_S.symm
  rw [hsum_eq, ← Fintype.prod_sum (f := fun (c : S) (i : Fin d) => if c.1 = a then (p i) ^ 2 else p i)]
  have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  rw [Finset.prod_coe_sort S (fun c => ∑ i : Fin d, if c = a then (p i) ^ 2 else p i)]
  rw [← Finset.mul_prod_erase S _ haS]
  simp only [↓reduceIte]
  have hrest_one : ∏ c ∈ S.erase a, (∑ i : Fin d, if c = a then (p i) ^ 2 else p i) = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    simp [Finset.ne_of_mem_erase hc, hp]
  rw [hrest_one, mul_one]

/-- Union bound lower estimate from Section 3:
For $\omega \in S^{d-1}$ ($\sum_i \omega_i^2 = 1$),
$$1 - \binom{k}{2} \sum_{i=1}^d \omega_i^4 \le F(\omega)^2.$$ -/
theorem distinctVecSqLen_ge_union_bound {d k : ℕ} (ω : Fin d → ℝ)
    (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    1 - (Nat.choose k 2 : ℝ) * ∑ i : Fin d, (ω i) ^ 4 ≤ distinctVecSqLen (k := k) ω := by
  let p : Fin d → ℝ := fun i => (ω i) ^ 2
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hp_sum : ∑ i : Fin d, p i = 1 := hω
  let injSet : Finset (Fin k → Fin d) := Finset.univ.filter Function.Injective
  let nonInjSet : Finset (Fin k → Fin d) := Finset.univ.filter (fun f => ¬ Function.Injective f)
  have hsplit : ∑ f : Fin k → Fin d, ∏ c : Fin k, p (f c) =
      (∑ f ∈ injSet, ∏ c : Fin k, p (f c)) + ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c) := by
    simpa [injSet, nonInjSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (Function.Injective : (Fin k → Fin d) → Prop)
        (fun f => ∏ c : Fin k, p (f c))).symm
  have htotal : ∑ f : Fin k → Fin d, ∏ c : Fin k, p (f c) = 1 := by
    rw [← sum_pow_eq_sum_fun_prod p, hp_sum, one_pow]
  have hinj_eq : ∑ f ∈ injSet, ∏ c : Fin k, p (f c) = distinctVecSqLen (k := k) ω := by
    rw [distinctVecSqLen_eq_sum_prod_sq]
    refine Finset.sum_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h; funext a; exact congrArg (fun I : Fin k ↪ Fin d => I a) h
    · intro I _; exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.injective⟩, by ext a; rfl⟩
    · intro f _; rfl
  -- Cover nonInjSet by pairs (a, b) with a < b
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun ab => ab.1 < ab.2)
  have hcover : nonInjSet ⊆ pairs.biUnion (fun ab =>
      Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)) := by
    intro f hf
    have hni : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hni
    push_neg at hni
    obtain ⟨a, b, hfab, hab⟩ := hni
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩
    · refine Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab.symm⟩
  have hnoninj_le : ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c) ≤
      (pairs.card : ℝ) * ∑ i : Fin d, (p i) ^ 2 := by
    calc ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c)
        ≤ ∑ f ∈ pairs.biUnion (fun ab =>
            Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
            ∏ c : Fin k, p (f c) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => hp_nonneg _
      _ ≤ ∑ ab ∈ pairs, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2),
            ∏ c : Fin k, p (f c) :=
          (by
            have hbi : ∀ (s : Finset (Fin k × Fin k)),
                ∑ f ∈ s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                  ∏ c : Fin k, p (f c) ≤
                ∑ ab ∈ s, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2),
                  ∏ c : Fin k, p (f c) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ha]
                calc ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2)) ∪
                        s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                        ∏ c : Fin k, p (f c)
                    ≤ (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2),
                        ∏ c : Fin k, p (f c)) +
                      ∑ f ∈ s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                        ∏ c : Fin k, p (f c) :=
                      (by
                        have hunion := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2))
                          (s₂ := s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)))
                          (f := fun f => ∏ c : Fin k, p (f c))
                        have hinter : 0 ≤ ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2)) ∩
                            s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                            ∏ c : Fin k, p (f c) :=
                          Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hp_nonneg _
                        linarith)
                  _ ≤ _ := add_le_add_left ih _
            exact hbi pairs)
      _ = ∑ _ab ∈ pairs, ∑ i : Fin d, (p i) ^ 2 := by
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
          exact sum_collision_pair p hp_sum (ne_of_lt hlt)
      _ = (pairs.card : ℝ) * ∑ i : Fin d, (p i) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hpairs_card : pairs.card = Nat.choose k 2 := by
    have hbij : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun ab _ => ({ab.1, ab.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro ab hab
        have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro ab₁ hab₁ ab₂ hab₂ h
        dsimp only at h
        have hlt₁ : ab₁.1 < ab₁.2 := (Finset.mem_filter.mp hab₁).2
        have hlt₂ : ab₂.1 < ab₂.2 := (Finset.mem_filter.mp hab₂).2
        have hm1 : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin k)) := h ▸ Finset.mem_insert_self _ _
        have hm2 : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin k)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        apply Prod.ext
        · rcases hm1 with h1 | h1
          · exact h1
          · rcases hm2 with h2 | h2
            · exfalso; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
            · exact absurd (h1.trans h2.symm) (ne_of_lt hlt₁)
        · rcases hm2 with h2 | h2
          · rcases hm1 with h1 | h1
            · exact absurd (h1.trans h2.symm) (ne_of_lt hlt₁)
            · exfalso; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
          · exact h2
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hp4 : ∑ i : Fin d, (p i) ^ 2 = ∑ i : Fin d, (ω i) ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [p]; ring
  rw [hpairs_card, hp4] at hnoninj_le
  linarith

/-- Uniform sphere moment calculation from Section 3:
From rotation symmetry $4a = 2a + 6b$ and normalization $da + d(d-1)b = 1$,
we get $b = \frac{1}{d(d+2)}$, $a = \frac{3}{d(d+2)}$, and $da = \frac{3}{d+2}$. -/
theorem sphere_fourth_moment_exact {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (h_rot : 4 * a = 2 * a + 6 * b)
    (h_norm : (d : ℝ) * a + (d : ℝ) * ((d : ℝ) - 1) * b = 1) :
    b = 1 / ((d : ℝ) * ((d : ℝ) + 2)) ∧
    a = 3 / ((d : ℝ) * ((d : ℝ) + 2)) ∧
    (d : ℝ) * a = 3 / ((d : ℝ) + 2) := by
  have hab : a = 3 * b := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
  have h1 : (d : ℝ) * ((d : ℝ) + 2) * b = 1 := by
    rw [hab] at h_norm; linarith
  have hb : b = 1 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    field_simp [hd_ne, hd2_ne]
    linarith
  have ha : a = 3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    rw [hab, hb]; ring
  have hda : (d : ℝ) * a = 3 / ((d : ℝ) + 2) := by
    rw [ha]; field_simp [hd_ne, hd2_ne]; ring
  exact ⟨hb, ha, hda⟩

/-- Since $0 \le F^2 \le 1$, we have $F \ge F^2$, yielding the explicit Section 3 lower bound:
$$\int F \, d\nu \ge \max\left\{0, 1 - \frac{3\binom{k}{2}}{d+2}\right\}.$$ -/
theorem distinct_weak_lower_bound_factor {d k : ℕ} {intF intSqF : ℝ}
    (h_nonneg : 0 ≤ intF)
    (h_ge_sq : intSqF ≤ intF)
    (h_sq_lower : 1 - (Nat.choose k 2 : ℝ) * (3 / ((d : ℝ) + 2)) ≤ intSqF) :
    max 0 (1 - 3 * (Nat.choose k 2 : ℝ) / ((d : ℝ) + 2)) ≤ intF := by
  refine max_le h_nonneg ?_
  calc 1 - 3 * (Nat.choose k 2 : ℝ) / ((d : ℝ) + 2)
      = 1 - (Nat.choose k 2 : ℝ) * (3 / ((d : ℝ) + 2)) := by ring
    _ ≤ intSqF := h_sq_lower
    _ ≤ intF := h_ge_sq

/-- Ordered vs. unordered subset scaling (Section 3):
Grouping the $k!$ permutations of each unordered $k$-subset yields
$V_{\mathcal P} = \sqrt{k!} \, V_{\mathcal U}$, and the ratio $[T]_1 / \|V\|_2$ is invariant. -/
theorem ordered_unordered_scaling (k : ℕ) {VU : ℝ} (hVU : 0 ≤ VU) :
    Real.sqrt ((k.factorial : ℝ) * VU ^ 2) = Real.sqrt (k.factorial : ℝ) * VU := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hVU]

theorem ordered_unordered_ratio_invariant (k : ℕ) {weakU normU : ℝ} (hnormU : normU ≠ 0) :
    (Real.sqrt (k.factorial : ℝ) * weakU) / (Real.sqrt (k.factorial : ℝ) * normU) =
      weakU / normU := by
  have hk_pos : (0 : ℝ) < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  field_simp [hk_pos.ne', hnormU]
  ring

end R356
