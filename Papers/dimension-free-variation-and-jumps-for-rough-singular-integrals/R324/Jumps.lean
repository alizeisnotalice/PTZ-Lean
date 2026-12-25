import Mathlib

/-!
# R324: Jumps and q-Variation for Scalar/Normed Paths

Formalizes Remark 2.2 (equivalence between disjoint-interval jump counting and
chain jump counting via the `λ/2` triangle inequality), shift invariance of
`V^q` and `N_λ`, and Section 6 (finite `q`-variation implies existence of the
endpoint limit `lim_{ε ↓ 0} a ε`).
-/

open Set Filter Topology

namespace R324

variable {E : Type*} [NormedAddCommGroup E]

/-- A finite list of `m` ordered disjoint intervals
`0 < s_0 < t_0 ≤ s_1 < t_1 ≤ ... ≤ s_{m-1} < t_{m-1}` (empty when `m = 0`). -/
structure DisjointIntervals (m : ℕ) where
  s : Fin m → ℝ
  t : Fin m → ℝ
  pos_start : ∀ k : Fin m, 0 < s k
  lt_pair : ∀ k : Fin m, s k < t k
  le_next : ∀ (k : ℕ) (hk : k + 1 < m), t ⟨k, by omega⟩ ≤ s ⟨k + 1, hk⟩

/-- Strictly increasing chain of `m + 1` positive points `0 < u_0 < u_1 < ... < u_m`. -/
structure ChainPoints (m : ℕ) where
  u : Fin (m + 1) → ℝ
  pos : ∀ k : Fin (m + 1), 0 < u k
  strictMono : StrictMono u

/-- A list of disjoint intervals has all jumps strictly above `lam`. -/
def IsDisjointJump {m : ℕ} (a : ℝ → E) (lam : ℝ) (I : DisjointIntervals m) : Prop :=
  ∀ k : Fin m, lam < ‖a (I.t k) - a (I.s k)‖

/-- A chain of `m + 1` points has all `m` consecutive jumps strictly above `lam`. -/
def IsChainJump {m : ℕ} (a : ℝ → E) (lam : ℝ) (C : ChainPoints m) : Prop :=
  ∀ k : Fin m, lam < ‖a (C.u k.succ) - a (C.u k.castSucc)‖

/-- Remark 2.2 (forward direction): a chain of `m` jumps above `lam` gives a
disjoint list of `m` jumps above `lam`. -/
theorem chain_to_disjoint_jump {m : ℕ} (a : ℝ → E) (lam : ℝ)
    (C : ChainPoints m) (hC : IsChainJump a lam C) :
    ∃ I : DisjointIntervals m, IsDisjointJump a lam I := by
  refine ⟨{
    s := fun k => C.u k.castSucc
    t := fun k => C.u k.succ
    pos_start := fun k => C.pos k.castSucc
    lt_pair := fun k => C.strictMono (Fin.castSucc_lt_succ k)
    le_next := fun k hk => by
      have : (⟨k, by omega⟩ : Fin m).succ = (⟨k + 1, hk⟩ : Fin m).castSucc := by
        ext; simp
      rw [this]
  }, hC⟩

/-- Auxiliary recursion for Remark 2.2 (reverse direction):
starting at `last ≤ s_k`, for each pair `(s_j, t_j)` with `j ≥ k`, choose `s_j` if
`‖a(s_j) - a(last)‖ > λ/2` and `t_j` otherwise. By the triangle inequality each pair
contributes a new jump strictly above `λ/2`. -/
private noncomputable def buildChain {m : ℕ} (a : ℝ → E) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ (k : ℕ), (hk : k ≤ m) → (I : DisjointIntervals m) → (last : ℝ) →
    (hlast_pos : 0 < last) →
    (hlast_le : ∀ (hkm : k < m), last ≤ I.s ⟨k, hkm⟩) →
    (hI : IsDisjointJump a lam I) →
    { C : ChainPoints (m - k) //
        C.u ⟨0, by omega⟩ = last ∧
        IsChainJump a (lam / 2) C }
  | k, hk, I, last, hlast_pos, hlast_le, hI =>
    if hkm : k < m then
      let sk := I.s ⟨k, hkm⟩
      let tk := I.t ⟨k, hkm⟩
      let hsk_lt_tk : sk < tk := I.lt_pair ⟨k, hkm⟩
      let hlast_le_sk : last ≤ sk := hlast_le hkm
      have hjump : lam < ‖a tk - a sk‖ := hI ⟨k, hkm⟩
      let pickS : Prop := lam / 2 < ‖a sk - a last‖
      let nxt : ℝ := @ite ℝ pickS (Classical.propDecidable pickS) sk tk
      have hlast_lt_nxt : last < nxt := by
        by_cases hp : pickS
        · simp only [nxt, if_pos hp]
          rcases lt_or_eq_of_le hlast_le_sk with hlt | heq
          · exact hlt
          · exfalso
            have hzero : ‖a sk - a last‖ = 0 := by rw [heq, sub_self, norm_zero]
            have hp' : lam / 2 < ‖a sk - a last‖ := hp
            rw [hzero] at hp'
            linarith
        · simp only [nxt, if_neg hp]
          exact lt_of_le_of_lt hlast_le_sk hsk_lt_tk
      have hnxt_jump : lam / 2 < ‖a nxt - a last‖ := by
        by_cases hp : pickS
        · simp only [nxt, if_pos hp]; exact hp
        · simp only [nxt, if_neg hp]
          have hle : ‖a sk - a last‖ ≤ lam / 2 := not_lt.mp hp
          have htri : ‖a tk - a sk‖ ≤ ‖a tk - a last‖ + ‖a sk - a last‖ := by
            have : a tk - a sk = (a tk - a last) - (a sk - a last) := by abel
            rw [this]
            exact norm_sub_le _ _
          linarith
      have hnxt_pos : 0 < nxt := lt_trans hlast_pos hlast_lt_nxt
      have hnxt_le_next : ∀ (hk1 : k + 1 < m), nxt ≤ I.s ⟨k + 1, hk1⟩ := by
        intro hk1
        have htk_le : tk ≤ I.s ⟨k + 1, hk1⟩ := I.le_next k hk1
        by_cases hp : pickS
        · simp only [nxt, if_pos hp]; exact le_trans (le_of_lt hsk_lt_tk) htk_le
        · simp only [nxt, if_neg hp]; exact htk_le
      let recRes := buildChain a lam hlam (k + 1) (by omega) I nxt hnxt_pos hnxt_le_next hI
      let rest := recRes.1
      ⟨{
        u := fun i =>
          if hi : i.val = 0 then last
          else rest.u ⟨i.val - 1, by omega⟩
        pos := fun i => by
          by_cases hi : i.val = 0
          · simp [hi, hlast_pos]
          · simp [hi, rest.pos]
        strictMono := fun i j hij => by
          by_cases hi : i.val = 0
          · have hj : j.val ≠ 0 := by omega
            simp only [hi, dite_true, hj, dite_false]
            have h0le : rest.u ⟨0, by omega⟩ ≤ rest.u ⟨j.val - 1, by omega⟩ :=
              rest.strictMono.monotone (by simp [Fin.le_iff_val_le_val])
            rw [recRes.2.1] at h0le
            exact lt_of_lt_of_le hlast_lt_nxt h0le
          · have hj : j.val ≠ 0 := by omega
            simp only [hi, hj, dite_false]
            exact rest.strictMono (by simp [Fin.lt_iff_val_lt_val]; omega)
      }, by
        refine ⟨by simp, ?_⟩
        intro i
        by_cases hi : i.val = 0
        · have hc : (i.castSucc : Fin (m - k + 1)).val = 0 := by simp [hi]
          have hs : (i.succ : Fin (m - k + 1)).val = 1 := by simp [hi]
          have h0 := recRes.2.1
          change lam / 2 < ‖a (if h : (i.succ : Fin (m - k + 1)).val = 0 then last else rest.u ⟨(i.succ : Fin (m - k + 1)).val - 1, by omega⟩) - a (if h : (i.castSucc : Fin (m - k + 1)).val = 0 then last else rest.u ⟨(i.castSucc : Fin (m - k + 1)).val - 1, by omega⟩)‖
          simp only [hc, dite_true, hs, Nat.one_ne_zero, dite_false, Nat.sub_self]
          rw [h0]
          exact hnxt_jump
        · have hc : (i.castSucc : Fin (m - k + 1)).val ≠ 0 := by simp [hi]
          have hs : (i.succ : Fin (m - k + 1)).val ≠ 0 := by simp
          change lam / 2 < ‖a (if h : (i.succ : Fin (m - k + 1)).val = 0 then last else rest.u ⟨(i.succ : Fin (m - k + 1)).val - 1, by omega⟩) - a (if h : (i.castSucc : Fin (m - k + 1)).val = 0 then last else rest.u ⟨(i.castSucc : Fin (m - k + 1)).val - 1, by omega⟩)‖
          simp only [hc, hs, dite_false]
          have hcj := recRes.2.2 ⟨i.val - 1, by omega⟩
          have h1 : (⟨(i.succ : Fin (m - k + 1)).val - 1, by omega⟩ : Fin (m - (k + 1) + 1)) =
              (⟨i.val - 1, by omega⟩ : Fin (m - (k + 1))).succ := by
            ext; simp; omega
          have h2 : (⟨(i.castSucc : Fin (m - k + 1)).val - 1, by omega⟩ : Fin (m - (k + 1) + 1)) =
              (⟨i.val - 1, by omega⟩ : Fin (m - (k + 1))).castSucc := by
            ext; simp
          rw [h1, h2]
          exact hcj
      ⟩
    else
      ⟨{
        u := fun _ => last
        pos := fun _ => hlast_pos
        strictMono := fun i j hij => by
          have : i.val < j.val := hij
          have h1 := i.isLt
          have h2 := j.isLt
          omega
      }, by
        refine ⟨rfl, ?_⟩
        intro i
        have := i.isLt
        omega⟩
termination_by k _ _ _ _ _ _ => m - k

/-- Remark 2.2 (reverse direction): for `lam ≥ 0`, a disjoint list of `m` jumps
above `lam` produces a strictly increasing chain of `m` consecutive jumps above
`lam / 2` (using the exact greedy `s_k` / `t_k` rule and triangle inequality). -/
theorem disjoint_to_chain_jump {m : ℕ} (a : ℝ → E) (lam : ℝ) (hlam : 0 ≤ lam)
    (I : DisjointIntervals m) (hI : IsDisjointJump a lam I) :
    ∃ C : ChainPoints m, IsChainJump a (lam / 2) C := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨{
      u := fun _ => 1
      pos := fun _ => one_pos
      strictMono := fun i j hij => by
        have : i.val < j.val := hij
        have h1 := i.isLt
        have h2 := j.isLt
        omega
    }, fun i => i.elim0⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hlast_le : ∀ (h0 : 0 < m), I.s ⟨0, hm_pos⟩ ≤ I.s ⟨0, h0⟩ := fun _ => le_refl _
    let res := buildChain a lam hlam 0 (Nat.zero_le m) I (I.s ⟨0, hm_pos⟩)
      (I.pos_start ⟨0, hm_pos⟩) hlast_le hI
    have heq : m - 0 = m := Nat.sub_zero m
    exact ⟨heq ▸ res.1, by simpa [heq] using res.2.2⟩

/-- Jump counting function `N_λ(a)` using disjoint intervals (in `ℕ∞`). -/
noncomputable def disjointJumpCount (a : ℝ → E) (lam : ℝ) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∃ I : DisjointIntervals m, IsDisjointJump a lam I), (m : ℕ∞)

/-- Jump counting function using chains of consecutive jumps (in `ℕ∞`). -/
noncomputable def chainJumpCount (a : ℝ → E) (lam : ℝ) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∃ C : ChainPoints m, IsChainJump a lam C), (m : ℕ∞)

/-- Remark 2.2: `chainJumpCount a lam ≤ disjointJumpCount a lam`. -/
theorem chainJumpCount_le_disjointJumpCount (a : ℝ → E) (lam : ℝ) :
    chainJumpCount a lam ≤ disjointJumpCount a lam := by
  refine iSup₂_le ?_
  intro m ⟨C, hC⟩
  exact le_iSup₂_of_le m (chain_to_disjoint_jump a lam C hC) (le_refl _)

/-- Remark 2.2: `disjointJumpCount a lam ≤ chainJumpCount a (lam / 2)` for `lam ≥ 0`. -/
theorem disjointJumpCount_le_chainJumpCount_half (a : ℝ → E) {lam : ℝ} (hlam : 0 ≤ lam) :
    disjointJumpCount a lam ≤ chainJumpCount a (lam / 2) := by
  refine iSup₂_le ?_
  intro m ⟨I, hI⟩
  exact le_iSup₂_of_le m (disjoint_to_chain_jump a lam hlam I hI) (le_refl _)

/-- `q`-variation `V^q(a)` defined over all finite disjoint interval lists (in `ℝ≥0∞`). -/
noncomputable def qVariation (a : ℝ → E) (q : ℝ) : ENNReal :=
  ⨆ (m : ℕ) (I : DisjointIntervals m),
    (∑ k : Fin m, ENNReal.ofReal (‖a (I.t k) - a (I.s k)‖ ^ q)) ^ (1 / q)

/-- Adding a constant to the path leaves `V^q` unchanged. -/
theorem qVariation_add_const (a : ℝ → E) (c : E) (q : ℝ) :
    qVariation (fun ε => a ε + c) q = qVariation a q := by
  unfold qVariation
  simp only [add_sub_add_right_eq_sub]

/-- Adding a constant to the path leaves `N_λ` unchanged. -/
theorem disjointJumpCount_add_const (a : ℝ → E) (c : E) (lam : ℝ) :
    disjointJumpCount (fun ε => a ε + c) lam = disjointJumpCount a lam := by
  unfold disjointJumpCount IsDisjointJump
  simp only [add_sub_add_right_eq_sub]

/-- Adding a constant to the path leaves `chainJumpCount` unchanged. -/
theorem chainJumpCount_add_const (a : ℝ → E) (c : E) (lam : ℝ) :
    chainJumpCount (fun ε => a ε + c) lam = chainJumpCount a lam := by
  unfold chainJumpCount IsChainJump
  simp only [add_sub_add_right_eq_sub]

/-- Each finite disjoint interval list satisfies
`∑ k, ‖a(t_k) - a(s_k)‖^q ≤ V^q(a)^q` (when `V^q(a) < ∞` and `q > 0`). -/
lemma sum_rpow_le_qVariation_rpow {m : ℕ} {a : ℝ → E} {q : ℝ} (hq : 0 < q)
    (I : DisjointIntervals m) (hfin : qVariation a q ≠ ⊤) :
    ∑ k : Fin m, ‖a (I.t k) - a (I.s k)‖ ^ q ≤ (qVariation a q).toReal ^ q := by
  have hle_enn :
      (∑ k : Fin m, ENNReal.ofReal (‖a (I.t k) - a (I.s k)‖ ^ q)) ^ (1 / q) ≤ qVariation a q :=
    le_iSup₂_of_le m I (le_refl _)
  have hpow := ENNReal.rpow_le_rpow hle_enn (le_of_lt hq)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq), ENNReal.rpow_one] at hpow
  have hsum_eq :
      ∑ k : Fin m, ENNReal.ofReal (‖a (I.t k) - a (I.s k)‖ ^ q) =
        ENNReal.ofReal (∑ k : Fin m, ‖a (I.t k) - a (I.s k)‖ ^ q) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro k _
    exact Real.rpow_nonneg (norm_nonneg _) q
  rw [hsum_eq] at hpow
  have hrhs_eq : qVariation a q ^ q = ENNReal.ofReal ((qVariation a q).toReal ^ q) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hq),
        ENNReal.ofReal_toReal hfin]
  rw [hrhs_eq] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ENNReal.toReal_nonneg q)).mp hpow

/-- Section 6: If `V^q(a) < ∞` (`q > 0`) for a path into a complete normed space `E`,
then the endpoint limit `lim_{ε ↓ 0} a ε` exists.

Proof: by the Cauchy criterion as `ε ↓ 0`. If `a` is not Cauchy along `𝓝[>] 0`, then
there exists `δ > 0` such that in every `(0, r)` there is a pair `0 < s < t < r` with
`‖a t - a s‖ ≥ δ`. Iteratively choosing such pairs from right to left produces a
disjoint list of `m` intervals with `m * δ^q ≤ V^q(a)^q` for every `m`, a contradiction. -/
theorem finite_qVariation_exists_limit_zero [CompleteSpace E]
    (a : ℝ → E) {q : ℝ} (hq : 0 < q) (hfin : qVariation a q ≠ ⊤) :
    ∃ L : E, Tendsto a (𝓝[>] 0) (𝓝 L) := by
  have hcauchy : Cauchy (Filter.map a (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, ?_⟩
    intro δ hδ
    by_contra hnot
    push_neg at hnot
    -- From failure of Cauchy, in every `(0, r)` there exist `0 < s < t < r` with `δ ≤ ‖a t - a s‖`.
    have hex_pair : ∀ r : ℝ, 0 < r →
        ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < r ∧ δ ≤ ‖a t - a s‖ := by
      intro r hr
      -- Apply `hnot` to the set `a '' Ioo 0 r` ∈ map a (𝓝[>] 0)
      have hmem : a '' Ioo 0 r ∈ Filter.map a (𝓝[>] 0) :=
        Filter.image_mem_map (Ioo_mem_nhdsGT hr)
      obtain ⟨x, hx, y, hy, hdist⟩ := hnot (a '' Ioo 0 r) hmem
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      rcases lt_trichotomy u v with huv | rfl | hvu
      · refine ⟨u, v, hu.1, huv, hv.2, ?_⟩
        rw [dist_eq_norm, norm_sub_rev] at hdist
        exact hdist
      · exfalso
        rw [dist_self] at hdist
        linarith
      · refine ⟨v, u, hv.1, hvu, hu.2, ?_⟩
        rw [dist_eq_norm] at hdist
        exact hdist
    -- Build arbitrarily many disjoint intervals going toward 0
    have hbuild : ∀ m : ℕ, ∃ I : DisjointIntervals m,
        ∀ k : Fin m, δ ≤ ‖a (I.t k) - a (I.s k)‖ := by
      intro m
      induction m with
      | zero =>
        exact ⟨{
          s := Fin.elim0
          t := Fin.elim0
          pos_start := fun k => k.elim0
          lt_pair := fun k => k.elim0
          le_next := fun k hk => by omega
        }, fun k => k.elim0⟩
      | succ m ih =>
        obtain ⟨I, hI⟩ := ih
        by_cases hm : m = 0
        · subst hm
          obtain ⟨s0, t0, hs0, hst, _, hd⟩ := hex_pair 1 one_pos
          exact ⟨{
            s := fun _ => s0
            t := fun _ => t0
            pos_start := fun _ => hs0
            lt_pair := fun _ => hst
            le_next := fun k hk => by omega
          }, fun _ => hd⟩
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
          obtain ⟨s0, t0, hs0, hst, ht0_lt, hd⟩ := hex_pair (I.s ⟨0, hm_pos⟩) (I.pos_start ⟨0, hm_pos⟩)
          refine ⟨{
            s := fun k => if hk : k.val = 0 then s0 else I.s ⟨k.val - 1, by omega⟩
            t := fun k => if hk : k.val = 0 then t0 else I.t ⟨k.val - 1, by omega⟩
            pos_start := fun k => by
              by_cases hk : k.val = 0
              · simp [hk, hs0]
              · simp [hk, I.pos_start]
            lt_pair := fun k => by
              by_cases hk : k.val = 0
              · simp [hk, hst]
              · simp [hk, I.lt_pair]
            le_next := fun k hk => by
              by_cases hk0 : k = 0
              · subst hk0
                simp only [dite_true, zero_add, Nat.one_ne_zero, dite_false, Nat.sub_self]
                exact le_of_lt ht0_lt
              · have hk1 : k + 1 ≠ 0 := by omega
                simp only [hk0, dite_false, hk1, Nat.add_sub_cancel]
                exact by simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
                  I.le_next (k - 1) (by omega)
          }, fun k => by
            by_cases hk : k.val = 0
            · simp [hk, hd]
            · simp [hk, hI]⟩
    -- Choose m large enough that m * δ^q > V^q(a)^q
    have hδq_pos : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
    obtain ⟨m, hm⟩ := exists_nat_gt ((qVariation a q).toReal ^ q / δ ^ q)
    obtain ⟨I, hI⟩ := hbuild m
    have hsum_le := sum_rpow_le_qVariation_rpow hq I hfin
    have hsum_ge : (m : ℝ) * δ ^ q ≤ ∑ k : Fin m, ‖a (I.t k) - a (I.s k)‖ ^ q := by
      calc (m : ℝ) * δ ^ q
          = ∑ _k : Fin m, δ ^ q := by simp
        _ ≤ ∑ k : Fin m, ‖a (I.t k) - a (I.s k)‖ ^ q :=
            Finset.sum_le_sum fun k _ =>
              Real.rpow_le_rpow (le_of_lt hδ) (hI k) (le_of_lt hq)
    have hlt : (qVariation a q).toReal ^ q < (m : ℝ) * δ ^ q := by
      rwa [div_lt_iff₀ hδq_pos] at hm
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact ⟨L, hL⟩

end R324
