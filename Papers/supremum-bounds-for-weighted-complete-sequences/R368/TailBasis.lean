import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Countable

/-!
# R368 Section 2: An orthonormal basis adapted to the tails

Given a complete sequence `f : ℕ → H` in a real or complex Hilbert space `H`
(`RCLike 𝕜`), we define the tail subspaces
`H_n = closure (span {f_j | j ≥ n})`, `H_∞ = ⋂_n H_n`, and defects `E_n = H_n ⊖ H_{n+1}`,
and construct an orthonormal basis `(b_k)_{k ∈ I}` of `H` with labels `s(k) : ℕ`
such that `b_k ∈ H_{s(k)}` and at most two basis vectors share any label.
-/

namespace R368

open scoped InnerProductSpace BigOperators

section TailSubspaces

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The tail subspace `H_n = closure (span {f j | j ≥ n})`. -/
def tailSubspace (f : ℕ → H) (n : ℕ) : Submodule 𝕜 H :=
  (Submodule.span 𝕜 (f '' Set.Ici n)).topologicalClosure

/-- The asymptotic tail subspace `H_∞ = ⋂_n H_n`. -/
def tailInf (f : ℕ → H) : Submodule 𝕜 H :=
  ⨅ n, tailSubspace (𝕜 := 𝕜) f n

/-- The defect subspace `E_n = H_n ⊓ H_{n+1}ᗮ`. -/
def tailDefect (f : ℕ → H) (n : ℕ) : Submodule 𝕜 H :=
  tailSubspace (𝕜 := 𝕜) f n ⊓ (tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ

lemma isClosed_tailSubspace (f : ℕ → H) (n : ℕ) :
    IsClosed (tailSubspace (𝕜 := 𝕜) f n : Set H) :=
  Submodule.isClosed_topologicalClosure _

lemma isClosed_tailInf (f : ℕ → H) :
    IsClosed (tailInf (𝕜 := 𝕜) f : Set H) := by
  have h : (tailInf (𝕜 := 𝕜) f : Set H) = ⋂ n, (tailSubspace (𝕜 := 𝕜) f n : Set H) := by
    ext x
    simp [tailInf, Submodule.mem_iInf]
  rw [h]
  exact isClosed_iInter fun n => isClosed_tailSubspace f n

lemma mem_tailSubspace_of_le (f : ℕ → H) {n j : ℕ} (h : n ≤ j) :
    f j ∈ tailSubspace (𝕜 := 𝕜) f n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, h, rfl⟩)

lemma tailSubspace_antitone (f : ℕ → H) : Antitone (tailSubspace (𝕜 := 𝕜) f) := by
  intro m n hmn
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hmn)))

lemma tailInf_le_tailSubspace (f : ℕ → H) (n : ℕ) :
    tailInf (𝕜 := 𝕜) f ≤ tailSubspace (𝕜 := 𝕜) f n :=
  iInf_le _ n

lemma tailSubspace_zero (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤) :
    tailSubspace (𝕜 := 𝕜) f 0 = ⊤ := by
  have h : Set.Ici (0 : ℕ) = Set.univ := by ext n; simp
  simpa [tailSubspace, h] using hcomplete

lemma tailDefect_orthogonal_of_ne (f : ℕ → H) {m n : ℕ} (hne : m ≠ n)
    {x y : H} (hx : x ∈ tailDefect (𝕜 := 𝕜) f m) (hy : y ∈ tailDefect (𝕜 := 𝕜) f n) :
    ⟪x, y⟫_𝕜 = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : tailSubspace (𝕜 := 𝕜) f n ≤ tailSubspace (𝕜 := 𝕜) f (m + 1) :=
      tailSubspace_antitone f hlt
    exact inner_eq_zero_symm.mp (hx.2 y (hsub hy.1))
  · have hsub : tailSubspace (𝕜 := 𝕜) f m ≤ tailSubspace (𝕜 := 𝕜) f (n + 1) :=
      tailSubspace_antitone f hgt
    exact hy.2 x (hsub hx.1)

/-- A complete sequence in a Hilbert space implies separability of `H`. -/
lemma separableSpace_of_complete (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤) :
    TopologicalSpace.SeparableSpace H := by
  let evalQ : ℚ × ℚ → 𝕜 := fun q => (q.1 : 𝕜) + (q.2 : 𝕜) * RCLike.I
  let Φ : (s : Finset ℕ) → (s → ℚ × ℚ) → H := fun s c => ∑ i : s, evalQ (c i) • f i.1
  let S : Set H := ⋃ s : Finset ℕ, Set.range (Φ s)
  have hS_count : S.Countable :=
    Set.countable_iUnion fun s => Set.countable_range (Φ s)
  have hdense_Q : ∀ (z : 𝕜) (ε : ℝ), 0 < ε → ∃ q : ℚ × ℚ, ‖evalQ q - z‖ < ε := by
    intro z ε hε
    obtain ⟨a, ha⟩ := Metric.dense_iff.mp Rat.denseRange_cast (RCLike.re z) (ε / 2) (by linarith)
    obtain ⟨b, hb⟩ := Metric.dense_iff.mp Rat.denseRange_cast (RCLike.im z) (ε / 2) (by linarith)
    obtain ⟨q1, rfl⟩ := ha.2
    obtain ⟨q2, rfl⟩ := hb.2
    refine ⟨(q1, q2), ?_⟩
    have hre : |(q1 : ℝ) - RCLike.re z| < ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using ha.1
    have him : |(q2 : ℝ) - RCLike.im z| < ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hb.1
    have hdecomp : evalQ (q1, q2) - z =
        (((q1 : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((q2 : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I := by
      have hz : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := by
        simpa [mul_comm] using (RCLike.re_add_im z).symm
      calc evalQ (q1, q2) - z
          = ((q1 : 𝕜) + (q2 : 𝕜) * RCLike.I) -
              ((RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I) := by
            simp only [evalQ]; exact congrArg (fun t => ((q1 : 𝕜) + (q2 : 𝕜) * RCLike.I) - t) hz
        _ = ((q1 : 𝕜) - (RCLike.re z : 𝕜)) +
              ((q2 : 𝕜) - (RCLike.im z : 𝕜)) * RCLike.I := by ring
        _ = (((q1 : ℝ) - RCLike.re z : ℝ) : 𝕜) +
              (((q2 : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I := by
            push_cast; rfl
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rcases RCLike.I_mul_I_ax (K := 𝕜) with h | h
      · have : (RCLike.I : 𝕜) = 0 := h
        simp [this]
      · have hsq : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ = 1 := by
          rw [← norm_mul, h, norm_neg, norm_one]
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    rw [hdecomp]
    calc ‖(((q1 : ℝ) - RCLike.re z : ℝ) : 𝕜) + (((q2 : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I‖
        ≤ ‖(((q1 : ℝ) - RCLike.re z : ℝ) : 𝕜)‖ +
            ‖(((q2 : ℝ) - RCLike.im z : ℝ) : 𝕜) * RCLike.I‖ := norm_add_le _ _
      _ = |(q1 : ℝ) - RCLike.re z| + |(q2 : ℝ) - RCLike.im z| * ‖(RCLike.I : 𝕜)‖ := by
          rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      _ ≤ |(q1 : ℝ) - RCLike.re z| + |(q2 : ℝ) - RCLike.im z| * 1 := by gcongr
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hspan_le_closureS : ∀ x ∈ Submodule.span 𝕜 (Set.range f), x ∈ closure S := by
    intro x hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let m := c.support.card
    have hstep : ∀ (s : Finset ℕ), ∃ (cs : s → ℚ × ℚ),
        dist (∑ i ∈ s, c i • f i) (Φ s cs) <
          ε / 2 + (s.card : ℝ) * (ε / (2 * (m + 1))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨fun _ => (0, 0), by simp [Φ]; positivity⟩
      | @insert a s ha ih =>
        rcases ih with ⟨cs, hcs⟩
        obtain ⟨qa, hqa⟩ := hdense_Q (c a) (ε / (2 * (m + 1) * (‖f a‖ + 1))) (by positivity)
        classical
        let cs' : ↥(insert a s) → ℚ × ℚ := fun i =>
          if h : i.1 = a then qa else cs ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        refine ⟨cs', ?_⟩
        have hΦ : Φ (insert a s) cs' = evalQ qa • f a + Φ s cs := by
          simp only [Φ]
          have hsub : (∑ i : (insert a s : Finset ℕ), evalQ (cs' i) • f i.1) =
              evalQ (cs' ⟨a, Finset.mem_insert_self a s⟩) • f a +
              ∑ i : s, evalQ (cs' ⟨i.1, Finset.mem_insert_of_mem i.2⟩) • f i.1 := by
            let e : Option s ≃ (insert a s : Finset ℕ) :=
              { toFun := fun o => match o with
                  | none => ⟨a, Finset.mem_insert_self a s⟩
                  | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
                invFun := fun i =>
                  if h : i.1 = a then none
                  else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
                left_inv := by
                  rintro (_ | ⟨i, hi⟩)
                  · simp
                  · have hne : i ≠ a := fun heq => ha (heq ▸ hi)
                    simp [hne]
                right_inv := by
                  rintro ⟨i, hi⟩
                  by_cases h : i = a
                  · subst h; simp
                  · simp [h] }
            rw [← e.sum_comp, Fintype.sum_option]
            rfl
          rw [hsub]
          congr 1
          · simp [cs']
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hne : i.1 ≠ a := fun heq => ha (heq ▸ i.2)
            simp [cs', hne]
        rw [hΦ, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        have h1 : dist (c a • f a) (evalQ qa • f a) < ε / (2 * (m + 1)) := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, norm_sub_rev]
          calc ‖evalQ qa - c a‖ * ‖f a‖
              ≤ ‖evalQ qa - c a‖ * (‖f a‖ + 1) := by gcongr; linarith
            _ < (ε / (2 * (m + 1) * (‖f a‖ + 1))) * (‖f a‖ + 1) := by gcongr
            _ = ε / (2 * (m + 1)) := by field_simp; ring
        calc dist (c a • f a + ∑ i ∈ s, c i • f i) (evalQ qa • f a + Φ s cs)
            ≤ dist (c a • f a) (evalQ qa • f a) +
              dist (∑ i ∈ s, c i • f i) (Φ s cs) := dist_add_add_le _ _ _ _
          _ < ε / (2 * (m + 1)) + (ε / 2 + (s.card : ℝ) * (ε / (2 * (m + 1)))) := by linarith
          _ = ε / 2 + ((s.card + 1 : ℕ) : ℝ) * (ε / (2 * (m + 1))) := by push_cast; ring
    obtain ⟨cs, hcs⟩ := hstep c.support
    refine ⟨Φ c.support cs, Set.mem_iUnion.mpr ⟨c.support, ⟨cs, rfl⟩⟩, ?_⟩
    have hm : (c.support.card : ℝ) * (ε / (2 * (m + 1))) < ε / 2 := by
      have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      change (m : ℝ) * (ε / (2 * ((m : ℝ) + 1))) < ε / 2
      rw [mul_div_assoc', div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hsum : ∑ i ∈ c.support, c i • f i = Finsupp.sum c fun i a => a • f i := by
      simp [Finsupp.sum]
    change dist (∑ i ∈ c.support, c i • f i) (Φ c.support cs) < ε
    linarith
  have hdense : Dense S := by
    intro x
    have hx : x ∈ (Submodule.span 𝕜 (Set.range f)).topologicalClosure := by
      rw [hcomplete]; trivial
    have hx' : x ∈ closure (closure S) :=
      closure_mono hspan_le_closureS (by simpa [Submodule.topologicalClosure_coe] using hx)
    rwa [closure_closure] at hx'
  exact ⟨⟨S, hS_count, hdense⟩⟩

/-- A tail-adapted orthonormal basis of `H` as in Lemma 2.1 of R368. -/
structure TailAdaptedBasis (f : ℕ → H) where
  /-- Index set of the orthonormal basis (in `Type 0`). -/
  I : Type
  /-- Countability of the index set. -/
  countableI : Countable I
  /-- The orthonormal basis of `H`. -/
  basis : HilbertBasis I 𝕜 H
  /-- Nonnegative integer label assigned to each basis vector (0-indexed: paper's `s(k) - 1`). -/
  label : I → ℕ
  /-- Each basis vector lies in the tail subspace corresponding to its label. -/
  mem_tail : ∀ k : I, basis k ∈ tailSubspace (𝕜 := 𝕜) f (label k)
  /-- Explicit finset of basis indices having a given label `m`. -/
  labelFiber : ℕ → Finset I
  /-- Exact membership characterization of `labelFiber`. -/
  mem_labelFiber : ∀ (m : ℕ) (k : I), k ∈ labelFiber m ↔ label k = m
  /-- At most two basis vectors share any label `m`. -/
  card_labelFiber_le : ∀ m : ℕ, (labelFiber m).card ≤ 2

/-- Finite set of all basis indices with label `≤ n`. -/
noncomputable def TailAdaptedBasis.labelLe {f : ℕ → H} (B : TailAdaptedBasis (𝕜 := 𝕜) f) (n : ℕ) :
    Finset B.I := by
  classical
  exact (Finset.range (n + 1)).biUnion B.labelFiber

lemma TailAdaptedBasis.mem_labelLe {f : ℕ → H} (B : TailAdaptedBasis (𝕜 := 𝕜) f)
    (n : ℕ) (k : B.I) :
    k ∈ B.labelLe n ↔ B.label k ≤ n := by
  classical
  simp [TailAdaptedBasis.labelLe, B.mem_labelFiber, Nat.lt_succ_iff]

/-- Equation (2.1) of R368: `#{k : s(k) ≤ n} ≤ 2 * (n + 1)` (0-indexed). -/
lemma TailAdaptedBasis.card_labelLe_le {f : ℕ → H} (B : TailAdaptedBasis (𝕜 := 𝕜) f) (n : ℕ) :
    (B.labelLe n).card ≤ 2 * (n + 1) := by
  classical
  calc (B.labelLe n).card
      ≤ ∑ m ∈ Finset.range (n + 1), (B.labelFiber m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ Finset.range (n + 1), 2 := Finset.sum_le_sum fun m _ => B.card_labelFiber_le m
    _ = 2 * (n + 1) := by simp [mul_comm]

end TailSubspaces

section TailProjection

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

instance tailSubspace_hasOrthogonalProjection (f : ℕ → H) (n : ℕ) :
    (tailSubspace (𝕜 := 𝕜) f n).HasOrthogonalProjection := by
  haveI : CompleteSpace (tailSubspace (𝕜 := 𝕜) f n) :=
    (isClosed_tailSubspace f n).completeSpace_coe
  infer_instance

instance tailSubspace_orth_hasOrthogonalProjection (f : ℕ → H) (n : ℕ) :
    ((tailSubspace (𝕜 := 𝕜) f n)ᗮ).HasOrthogonalProjection := by
  haveI : CompleteSpace ((tailSubspace (𝕜 := 𝕜) f n)ᗮ) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  infer_instance

instance tailInf_hasOrthogonalProjection (f : ℕ → H) :
    (tailInf (𝕜 := 𝕜) f).HasOrthogonalProjection := by
  haveI : CompleteSpace (tailInf (𝕜 := 𝕜) f) :=
    (isClosed_tailInf f).completeSpace_coe
  infer_instance

/-- The orthogonal projection onto `H_{n+1}ᗮ` as a continuous linear endomorphism of `H`. -/
noncomputable def tailOrthProj (f : ℕ → H) (n : ℕ) : H →L[𝕜] H :=
  ((tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ.subtypeL).comp
    ((tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ.orthogonalProjection)

lemma tailOrthProj_mem (f : ℕ → H) (n : ℕ) (x : H) :
    tailOrthProj (𝕜 := 𝕜) f n x ∈ (tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ :=
  ((tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ.orthogonalProjection x).2

lemma tailOrthProj_eq_self_of_mem (f : ℕ → H) (n : ℕ) {x : H}
    (hx : x ∈ (tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ) :
    tailOrthProj (𝕜 := 𝕜) f n x = x := by
  simp [tailOrthProj, Submodule.orthogonalProjection_mem_subspace_eq_self ⟨x, hx⟩]

lemma tailOrthProj_eq_zero_iff (f : ℕ → H) (n : ℕ) (x : H) :
    tailOrthProj (𝕜 := 𝕜) f n x = 0 ↔ x ∈ tailSubspace (𝕜 := 𝕜) f (n + 1) := by
  change (((tailSubspace (𝕜 := 𝕜) f (n + 1))ᗮ.orthogonalProjection x) : H) = 0 ↔ _
  rw [Submodule.coe_eq_zero, Submodule.orthogonalProjection_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

/-- The orthogonal projection onto `H_{n+1}ᗮ` characterizes `H_n`:
`x ∈ H_n ↔ P x ∈ span {P (f n)}`. -/
lemma mem_tailSubspace_iff_proj_mem_span (f : ℕ → H) (n : ℕ) (x : H) :
    x ∈ tailSubspace (𝕜 := 𝕜) f n ↔
      tailOrthProj (𝕜 := 𝕜) f n x ∈
        Submodule.span 𝕜 {tailOrthProj (𝕜 := 𝕜) f n (f n)} := by
  let P : H →L[𝕜] H := tailOrthProj (𝕜 := 𝕜) f n
  let S : Submodule 𝕜 H := Submodule.span 𝕜 {P (f n)}
  constructor
  · have hclosedS : IsClosed (S : Set H) := Submodule.closed_of_finiteDimensional S
    have hclosedPre : IsClosed ((S.comap P.toLinearMap : Submodule 𝕜 H) : Set H) :=
      hclosedS.preimage P.continuous
    have hspan_le : Submodule.span 𝕜 (f '' Set.Ici n) ≤ S.comap P.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change P (f j) ∈ S
      have hj' : n ≤ j := hj
      rcases eq_or_lt_of_le hj' with rfl | hlt
      · exact Submodule.subset_span (Set.mem_singleton _)
      · have hmem : f j ∈ tailSubspace (𝕜 := 𝕜) f (n + 1) := mem_tailSubspace_of_le f hlt
        have hzero : P (f j) = 0 := (tailOrthProj_eq_zero_iff f n (f j)).mpr hmem
        rw [hzero]
        exact S.zero_mem
    have hcl_le : tailSubspace (𝕜 := 𝕜) f n ≤ S.comap P.toLinearMap :=
      Submodule.topologicalClosure_minimal _ hspan_le hclosedPre
    intro hx
    exact hcl_le hx
  · intro hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨α, hα⟩
    have hdiff : x - α • f n ∈ tailSubspace (𝕜 := 𝕜) f (n + 1) := by
      apply (tailOrthProj_eq_zero_iff f n (x - α • f n)).mp
      rw [map_sub, map_smul]
      exact sub_eq_zero.mpr hα.symm
    have hdiff' : x - α • f n ∈ tailSubspace (𝕜 := 𝕜) f n :=
      tailSubspace_antitone f (Nat.le_succ n) hdiff
    have hfn : α • f n ∈ tailSubspace (𝕜 := 𝕜) f n :=
      Submodule.smul_mem _ α (mem_tailSubspace_of_le f le_rfl)
    have : x = (x - α • f n) + α • f n := by abel
    rw [this]
    exact Submodule.add_mem _ hdiff' hfn

/-- Every defect subspace `E_n = H_n ⊓ H_{n+1}ᗮ` is spanned by the single vector `P (f n)`. -/
lemma tailDefect_eq_span_proj (f : ℕ → H) (n : ℕ) :
    tailDefect (𝕜 := 𝕜) f n =
      Submodule.span 𝕜 {tailOrthProj (𝕜 := 𝕜) f n (f n)} := by
  let P : H →L[𝕜] H := tailOrthProj (𝕜 := 𝕜) f n
  ext x
  constructor
  · rintro ⟨hxH, hxO⟩
    have hPx : P x = x := tailOrthProj_eq_self_of_mem f n hxO
    rw [← hPx]
    exact (mem_tailSubspace_iff_proj_mem_span f n x).mp hxH
  · intro hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨α, rfl⟩
    refine ⟨?_, Submodule.smul_mem _ α (tailOrthProj_mem f n (f n))⟩
    apply (mem_tailSubspace_iff_proj_mem_span f n _).mpr
    have hidem : P (P (f n)) = P (f n) :=
      tailOrthProj_eq_self_of_mem f n (tailOrthProj_mem f n (f n))
    rw [map_smul, hidem]
    exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))

/-- If `x ∈ H_n`, then `x = d + h` with `d ∈ E_n` and `h ∈ H_{n+1}`. -/
lemma tailSubspace_decomp (f : ℕ → H) (n : ℕ) {x : H}
    (hx : x ∈ tailSubspace (𝕜 := 𝕜) f n) :
    ∃ d ∈ tailDefect (𝕜 := 𝕜) f n, ∃ h ∈ tailSubspace (𝕜 := 𝕜) f (n + 1), x = d + h := by
  let Hn1 := tailSubspace (𝕜 := 𝕜) f (n + 1)
  let d : H := tailOrthProj (𝕜 := 𝕜) f n x
  let h : H := (Hn1.orthogonalProjection x : H)
  have hsum : h + d = x := Hn1.orthogonalProjection_add_orthogonalProjection_orthogonal x
  refine ⟨d, ?_, h, (Hn1.orthogonalProjection x).2, ?_⟩
  · refine ⟨?_, tailOrthProj_mem f n x⟩
    have : d = x - h := by rw [← hsum]; abel
    rw [this]
    exact Submodule.sub_mem _ hx (tailSubspace_antitone f (Nat.le_succ n) (Hn1.orthogonalProjection x).2)
  · rw [add_comm] at hsum; exact hsum.symm

/-- A vector orthogonal to every defect subspace `E_n` belongs to `H_∞`. -/
lemma mem_tailInf_of_orthogonal_defects (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤)
    {x : H} (horth : ∀ n, x ∈ (tailDefect (𝕜 := 𝕜) f n)ᗮ) :
    x ∈ tailInf (𝕜 := 𝕜) f := by
  refine (Submodule.mem_iInf _).mpr ?_
  intro n
  induction n with
  | zero =>
    rw [tailSubspace_zero f hcomplete]
    trivial
  | succ n ih =>
    rcases tailSubspace_decomp f n ih with ⟨d, hd, h, hh, hEq⟩
    have hd0 : d = 0 := by
      have hxd : ⟪d, x⟫_𝕜 = 0 := horth n d hd
      have hdh : ⟪d, h⟫_𝕜 = 0 := inner_eq_zero_symm.mp (hd.2 h hh)
      have hdd : ⟪d, d⟫_𝕜 = 0 := by
        have : ⟪d, d + h⟫_𝕜 = 0 := by rwa [← hEq]
        rw [inner_add_right, hdh, add_zero] at this
        exact this
      exact inner_self_eq_zero.mp hdd
    simpa [hEq, hd0] using hh

/-- Lemma 2.1 of R368: Every complete sequence admits a tail-adapted orthonormal basis
with at most two basis vectors per label. -/
theorem exists_tailAdaptedBasis (f : ℕ → H)
    (hcomplete : (Submodule.span 𝕜 (Set.range f)).topologicalClosure = ⊤) :
    Nonempty (TailAdaptedBasis (𝕜 := 𝕜) f) := by
  classical
  haveI : TopologicalSpace.SeparableSpace H := separableSpace_of_complete f hcomplete
  haveI : CompleteSpace (tailInf (𝕜 := 𝕜) f) := (isClosed_tailInf f).completeSpace_coe
  -- Choose an orthonormal basis of H_∞
  obtain ⟨J, bInf, hbInf_coe⟩ := exists_hilbertBasis 𝕜 (tailInf (𝕜 := 𝕜) f)
  have hbInf_orth_H : Orthonormal 𝕜 (fun j : J => (bInf j : H)) := by
    refine ⟨fun j => by simpa using bInf.orthonormal.1 j, fun i j hij => ?_⟩
    simpa using bInf.orthonormal.2 hij
  haveI : Countable J := by
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
    have hchoose : ∀ j : J, ∃ d ∈ D, dist (bInf j : H) d < 1 / 2 := fun j =>
      Metric.dense_iff.mp hD_dense (bInf j : H) (1 / 2) (by norm_num) |>.imp fun d hd => ⟨hd.2, by simpa [dist_comm] using hd.1⟩
    let φ : J → D := fun j => ⟨(hchoose j).choose, (hchoose j).choose_spec.1⟩
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      by_contra hne
      have hdist_ij : dist (bInf i : H) (bInf j : H) = Real.sqrt 2 := by
        rw [dist_eq_norm]
        have hsq : ‖(bInf i : H) - (bInf j : H)‖ ^ 2 = 2 := by
          rw [@norm_sub_sq 𝕜, hbInf_orth_H.1 i, hbInf_orth_H.1 j, hbInf_orth_H.2 hne]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have hd_eq : (φ i : H) = (φ j : H) := congrArg Subtype.val hij
      have hlt : dist (bInf i : H) (bInf j : H) < 1 := by
        calc dist (bInf i : H) (bInf j : H)
            ≤ dist (bInf i : H) (φ i : H) + dist (φ j : H) (bInf j : H) := by
              rw [← hd_eq]; exact dist_triangle _ _ _
          _ < 1 / 2 + 1 / 2 := by
              linarith [(hchoose i).choose_spec.2,
                show dist (φ j : H) (bInf j : H) < 1 / 2 by
                  rw [dist_comm]; exact (hchoose j).choose_spec.2]
          _ = 1 := by norm_num
      have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    haveI : Countable D := hD_count.to_subtype
    exact Function.Injective.countable hφ_inj
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat J
  -- Choose unit vectors for nonzero defect subspaces E_n
  let P : ℕ → H →L[𝕜] H := fun n => tailOrthProj (𝕜 := 𝕜) f n
  let defVec : (n : {n : ℕ // tailDefect (𝕜 := 𝕜) f n ≠ ⊥}) → H :=
    fun n => (‖P n.1 (f n.1)‖ : 𝕜)⁻¹ • P n.1 (f n.1)
  have hP_ne : ∀ n : {n : ℕ // tailDefect (𝕜 := 𝕜) f n ≠ ⊥}, P n.1 (f n.1) ≠ 0 := by
    intro n hzero
    apply n.2
    rw [tailDefect_eq_span_proj f n.1]
    change Submodule.span 𝕜 {P n.1 (f n.1)} = ⊥
    rw [hzero, Submodule.span_zero_singleton]
  have hdef_mem : ∀ n : {n : ℕ // tailDefect (𝕜 := 𝕜) f n ≠ ⊥},
      defVec n ∈ tailDefect (𝕜 := 𝕜) f n.1 := by
    intro n
    rw [tailDefect_eq_span_proj f n.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hdef_norm : ∀ n : {n : ℕ // tailDefect (𝕜 := 𝕜) f n ≠ ⊥}, ‖defVec n‖ = 1 := by
    intro n
    have hpos : 0 < ‖P n.1 (f n.1)‖ := norm_pos_iff.mpr (hP_ne n)
    simp [defVec, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
  -- Combined index type in Type 0
  let I : Type := {n : ℕ // tailDefect (𝕜 := 𝕜) f n ≠ ⊥} ⊕ {m : ℕ // m ∈ Set.range emb}
  let v : I → H := fun k => match k with
    | Sum.inl n => defVec n
    | Sum.inr m => (bInf m.2.choose : H)
  let lbl : I → ℕ := fun k => match k with
    | Sum.inl n => n.1
    | Sum.inr m => m.1
  have hv_orth : Orthonormal 𝕜 v := by
    refine ⟨?_, ?_⟩
    · rintro (n | m)
      · exact hdef_norm n
      · exact hbInf_orth_H.1 m.2.choose
    · rintro (n₁ | m₁) (n₂ | m₂) hne
      · have hne' : n₁.1 ≠ n₂.1 := fun h => hne (by congr; exact Subtype.ext h)
        exact tailDefect_orthogonal_of_ne f hne' (hdef_mem n₁) (hdef_mem n₂)
      · have hmem : (bInf m₂.2.choose : H) ∈ tailSubspace (𝕜 := 𝕜) f (n₁.1 + 1) :=
          tailInf_le_tailSubspace f (n₁.1 + 1) (bInf m₂.2.choose).2
        exact inner_eq_zero_symm.mp ((hdef_mem n₁).2 _ hmem)
      · have hmem : (bInf m₁.2.choose : H) ∈ tailSubspace (𝕜 := 𝕜) f (n₂.1 + 1) :=
          tailInf_le_tailSubspace f (n₂.1 + 1) (bInf m₁.2.choose).2
        exact (hdef_mem n₂).2 _ hmem
      · have hne' : m₁.2.choose ≠ m₂.2.choose := by
          intro heq
          apply hne
          congr
          apply Subtype.ext
          rw [← m₁.2.choose_spec, ← m₂.2.choose_spec, heq]
        exact hbInf_orth_H.2 hne'
  have hv_complete : ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hdef_orth : ∀ n, x ∈ (tailDefect (𝕜 := 𝕜) f n)ᗮ := by
      intro n
      by_cases hn : tailDefect (𝕜 := 𝕜) f n = ⊥
      · rw [hn]; simp
      · rw [tailDefect_eq_span_proj f n]
        intro y hy
        rw [Submodule.mem_span_singleton] at hy
        rcases hy with ⟨α, rfl⟩
        have hmem_span : defVec ⟨n, hn⟩ ∈ Submodule.span 𝕜 (Set.range v) :=
          Submodule.subset_span ⟨Sum.inl ⟨n, hn⟩, rfl⟩
        have h0 : ⟪defVec ⟨n, hn⟩, x⟫_𝕜 = 0 :=
          hx _ (Submodule.le_topologicalClosure _ hmem_span)
        have hP_eq : P n (f n) = (‖P n (f n)‖ : 𝕜) • defVec ⟨n, hn⟩ := by
          have hpos : (‖P n (f n)‖ : 𝕜) ≠ 0 := by
            exact_mod_cast (ne_of_gt (norm_pos_iff.mpr (hP_ne ⟨n, hn⟩)))
          simp [defVec, smul_smul, mul_inv_cancel₀ hpos]
        change ⟪α • P n (f n), x⟫_𝕜 = 0
        rw [hP_eq, smul_smul, inner_smul_left, h0, mul_zero]
    have hx_inf : x ∈ tailInf (𝕜 := 𝕜) f := mem_tailInf_of_orthogonal_defects f hcomplete hdef_orth
    have hsub_zero : (⟨x, hx_inf⟩ : tailInf (𝕜 := 𝕜) f) = 0 := by
      apply bInf.repr.injective
      ext j
      have hmem_span : (bInf j : H) ∈ Submodule.span 𝕜 (Set.range v) := by
        refine Submodule.subset_span ⟨Sum.inr ⟨emb j, ⟨j, rfl⟩⟩, ?_⟩
        simp only [v]
        have heq : (⟨j, rfl⟩ : ∃ i, emb i = emb j).choose = j :=
          hemb (⟨j, rfl⟩ : ∃ i, emb i = emb j).choose_spec
        rw [heq]
      have h0 : ⟪(bInf j : H), x⟫_𝕜 = 0 :=
        hx _ (Submodule.le_topologicalClosure _ hmem_span)
      simpa [HilbertBasis.repr_apply_apply] using h0
    simpa using congrArg Subtype.val hsub_zero
  let b : HilbertBasis I 𝕜 H := HilbertBasis.mk hv_orth hv_complete
  let fiber : ℕ → Finset I := fun m =>
    (if hm : tailDefect (𝕜 := 𝕜) f m ≠ ⊥ then ({Sum.inl ⟨m, hm⟩} : Finset I) else ∅) ∪
    (if hm : m ∈ Set.range emb then ({Sum.inr ⟨m, hm⟩} : Finset I) else ∅)
  refine ⟨⟨I, inferInstance, b, lbl, ?_, fiber, ?_, ?_⟩⟩
  · intro k
    have hbk : b k = v k := by simp [b, HilbertBasis.coe_mk]
    rw [hbk]
    rcases k with n | m
    · exact (hdef_mem n).1
    · exact tailInf_le_tailSubspace f m.1 (bInf m.2.choose).2
  · intro m k
    rcases k with n | m'
    · simp only [fiber, Finset.mem_union, lbl]
      constructor
      · intro hk
        rcases hk with h1 | h2
        · split_ifs at h1 with hm
          · rw [Finset.mem_singleton] at h1
            exact congrArg Subtype.val (Sum.inl.inj h1)
          · simp at h1
        · split_ifs at h2 with hm
          · simp at h2
          · simp at h2
      · rintro rfl
        left
        rw [dif_pos n.2]
        simp
    · simp only [fiber, Finset.mem_union, lbl]
      constructor
      · intro hk
        rcases hk with h1 | h2
        · split_ifs at h1 with hm
          · simp at h1
          · simp at h1
        · split_ifs at h2 with hm
          · rw [Finset.mem_singleton] at h2
            exact congrArg Subtype.val (Sum.inr.inj h2)
          · simp at h2
      · rintro rfl
        right
        rw [dif_pos m'.2]
        simp
  · intro m
    have h1 : (if hm : tailDefect (𝕜 := 𝕜) f m ≠ ⊥ then ({Sum.inl ⟨m, hm⟩} : Finset I) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if hm : m ∈ Set.range emb then ({Sum.inr ⟨m, hm⟩} : Finset I) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    calc (fiber m).card
        ≤ (if hm : tailDefect (𝕜 := 𝕜) f m ≠ ⊥ then ({Sum.inl ⟨m, hm⟩} : Finset I) else ∅).card +
          (if hm : m ∈ Set.range emb then ({Sum.inr ⟨m, hm⟩} : Finset I) else ∅).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add h1 h2
      _ = 2 := rfl

end TailProjection

end R368
