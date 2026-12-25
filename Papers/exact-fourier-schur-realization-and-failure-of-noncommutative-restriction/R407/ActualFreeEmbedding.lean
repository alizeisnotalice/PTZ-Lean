import R407.FreePair
import Mathlib.GroupTheory.CoprodI
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Basic

/-! Actual free rank-two matrix subgroup via integer vector ping-pong. -/
namespace R407
open Matrix
open scoped Pointwise

noncomputable section

def slAHom : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun k := slA (Multiplicative.toAdd k)
  map_one' := Subtype.ext matA_zero
  map_mul' k l := (slA_mul (Multiplicative.toAdd k) (Multiplicative.toAdd l)).symm

def slBHom : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun k := slB (Multiplicative.toAdd k)
  map_one' := Subtype.ext matB_zero
  map_mul' k l := (slB_mul (Multiplicative.toAdd k) (Multiplicative.toAdd l)).symm

lemma slA_zpow (k : ℤ) : slA 1 ^ k = slA k := by
  have h := map_zpow slAHom (Multiplicative.ofAdd (1 : ℤ)) k
  simpa [slAHom] using h.symm

lemma slB_zpow (k : ℤ) : slB 1 ^ k = slB k := by
  have h := map_zpow slBHom (Multiplicative.ofAdd (1 : ℤ)) k
  simpa [slBHom] using h.symm

abbrev SLTwoZ := SpecialLinearGroup (Fin 2) ℤ
abbrev IntVecTwo := Fin 2 → ℤ

local instance : MulAction SLTwoZ IntVecTwo where
  smul M v := (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul M N v := by
    change ((M : Matrix (Fin 2) (Fin 2) ℤ) * (N : Matrix (Fin 2) (Fin 2) ℤ)).mulVec v =
      (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec ((N : Matrix (Fin 2) (Fin 2) ℤ).mulVec v)
    exact (Matrix.mulVec_mulVec v _ _).symm

def intXA : Set IntVecTwo := {v | |v 1| < |v 0|}
def intXB : Set IntVecTwo := {v | |v 0| < |v 1|}

lemma intXA_disjoint_intXB : Disjoint intXA intXB := by
  rw [Set.disjoint_left]
  intro v ha hb
  change |v 1| < |v 0| at ha
  change |v 0| < |v 1| at hb
  exact lt_asymm ha hb

lemma intXA_nonempty : intXA.Nonempty := by
  refine ⟨![1,0], ?_⟩
  norm_num [intXA]
lemma intXB_nonempty : intXB.Nonempty := by
  refine ⟨![0,1], ?_⟩
  norm_num [intXB]

lemma slA_act_coordinates (k : ℤ) (v : IntVecTwo) :
    ((slA k • v) 0 = v 0 + 2*k*v 1) ∧ ((slA k • v) 1 = v 1) := by
  constructor
  · change (matA k).mulVec v 0 = _
    simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (matA k).mulVec v 1 = _
    simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma slB_act_coordinates (k : ℤ) (v : IntVecTwo) :
    ((slB k • v) 0 = v 0) ∧ ((slB k • v) 1 = 2*k*v 0 + v 1) := by
  constructor
  · change (matB k).mulVec v 0 = _
    simp [matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (matB k).mulVec v 1 = _
    simp [matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma slA_maps_intXB {k : ℤ} (hk : k ≠ 0) : slA k • intXB ⊆ intXA := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
  change |w 0| < |w 1| at hw
  change |(slA k • w) 1| < |(slA k • w) 0|
  rw [(slA_act_coordinates k w).1, (slA_act_coordinates k w).2]
  have hkabs := Int.one_le_abs hk
  have hprod : 2 * |w 1| ≤ |2*k*w 1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg (w 1)]
  have htri : |2*k*w 1| - |w 0| ≤ |w 0+2*k*w 1| := by
    simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (2*k*w 1) (-w 0)
  linarith

lemma slB_maps_intXA {k : ℤ} (hk : k ≠ 0) : slB k • intXA ⊆ intXB := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
  change |w 1| < |w 0| at hw
  change |(slB k • w) 0| < |(slB k • w) 1|
  rw [(slB_act_coordinates k w).1, (slB_act_coordinates k w).2]
  have hkabs := Int.one_le_abs hk
  have hprod : 2 * |w 0| ≤ |2*k*w 0| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg (w 0)]
  have htri : |2*k*w 0| - |w 1| ≤ |2*k*w 0+w 1| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (2*k*w 0) (-w 1)
  linarith

def rankTwoGen (i : Fin 2) : SLTwoZ :=
  if i = 0 then slA 1 else slB 1

def rankTwoEmbedding : FreeRankTwo →* SLTwoZ := FreeGroup.lift rankTwoGen


def rankTwoDomains (i : Fin 2) : Set IntVecTwo :=
  if i = 0 then intXA else intXB

set_option maxHeartbeats 1000000 in
theorem rankTwoEmbedding_injective : Function.Injective rankTwoEmbedding := by
  classical
  let f : ∀ i : Fin 2, FreeGroup Unit →* SLTwoZ :=
    fun i => FreeGroup.lift (fun _ => rankTwoGen i)
  have heq : rankTwoEmbedding =
      (Monoid.CoprodI.lift f).comp ((freeGroupEquivCoprodI (ι := Fin 2)).toMonoidHom) := by
    ext i
    simp [rankTwoEmbedding, f]
  rw [heq, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ rankTwoDomains
  · intro i
    fin_cases i
    · simpa [rankTwoDomains] using intXA_nonempty
    · simpa [rankTwoDomains] using intXB_nonempty
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [rankTwoDomains] using intXA_disjoint_intXB
    · simpa [rankTwoDomains] using intXA_disjoint_intXB.symm
    · exact (hij rfl).elim
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro k hk
    change FreeGroup.lift (fun _ : Unit => rankTwoGen i) (FreeGroup.of () ^ k) •
      rankTwoDomains j ⊆ rankTwoDomains i
    simp only [map_zpow, FreeGroup.lift.of]
    have hk0 : k ≠ 0 := by
      intro h
      subst k
      apply hk
      simp [FreeGroup.freeGroupUnitEquivInt]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [rankTwoGen, rankTwoDomains, slA_zpow] using slA_maps_intXB hk0
    · simpa [rankTwoGen, rankTwoDomains, slB_zpow] using slB_maps_intXA hk0
    · exact (hij rfl).elim

  · right
    use (0 : Fin 2)
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact (Cardinal.nat_lt_aleph0 3).le

/-- The concrete integer matrix subgroup generated by the two specified shears. -/
def explicitFreeSubgroup : Subgroup SLTwoZ := rankTwoEmbedding.range

def rankTwoMulEquiv : FreeRankTwo ≃* explicitFreeSubgroup :=
  MonoidHom.ofInjective rankTwoEmbedding_injective


theorem explicitFreeSubgroup_eq_closure :
    explicitFreeSubgroup = Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨w, rfl⟩ := hg
    change rankTwoEmbedding w ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · rw [map_one]
      exact (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).one_mem
    · intro i
      fin_cases i
      · have h : slA 1 ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) :=
          Subgroup.subset_closure (by simp)
        change rankTwoEmbedding (FreeGroup.of (0 : Fin 2)) ∈ _
        simpa [rankTwoEmbedding, rankTwoGen] using h
      · have h : slB 1 ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) :=
          Subgroup.subset_closure (by simp)
        change rankTwoEmbedding (FreeGroup.of (1 : Fin 2)) ∈ _
        simpa [rankTwoEmbedding, rankTwoGen] using h
    · intro i hi
      simpa only [map_inv] using (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).inv_mem hi
    · intro x y hx hy
      simpa only [map_mul] using (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).mul_mem hx hy
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      exact ⟨FreeGroup.of (0 : Fin 2), by simp [rankTwoEmbedding, rankTwoGen]⟩
    · have h' : g = slB 1 := Set.mem_singleton_iff.mp h
      subst g
      exact ⟨FreeGroup.of (1 : Fin 2), by simp [rankTwoEmbedding, rankTwoGen]⟩

def realRankTwoEmbedding : FreeRankTwo →* SpecialLinearGroup (Fin 2) ℝ :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ)).comp rankTwoEmbedding

theorem realRankTwoEmbedding_injective : Function.Injective realRankTwoEmbedding := by
  intro a b h
  apply rankTwoEmbedding_injective
  apply SpecialLinearGroup.map_intCast_injective (R := ℝ)
  exact h

def explicitRealFreeSubgroup : Subgroup (SpecialLinearGroup (Fin 2) ℝ) :=
  realRankTwoEmbedding.range

def realRankTwoMulEquiv : FreeRankTwo ≃* explicitRealFreeSubgroup :=
  MonoidHom.ofInjective realRankTwoEmbedding_injective


/-- Ordinary real matrix coordinates of the concrete embedding. -/
def rankTwoRealCoordinates (g : FreeRankTwo) : Fin 2 → Fin 2 → ℝ :=
  fun i j => ((rankTwoEmbedding g : SLTwoZ).val i j : ℝ)

theorem rankTwoRealCoordinates_eq (g : FreeRankTwo) (i j : Fin 2) :
    rankTwoRealCoordinates g i j = (realRankTwoEmbedding g).val i j := by
  rfl

theorem rankTwoRealCoordinates_separated :
    Pairwise (fun a b : FreeRankTwo =>
      (1 : ℝ) ≤ dist (rankTwoRealCoordinates a) (rankTwoRealCoordinates b)) := by
  intro a b hab
  by_contra! hlt
  have hpos : (0 : ℝ) < 1 := by norm_num
  have hentry := (dist_pi_lt_iff hpos).mp hlt
  have he : rankTwoEmbedding a = rankTwoEmbedding b := by
    apply Subtype.ext
    ext i j
    change (rankTwoEmbedding a).val i j = (rankTwoEmbedding b).val i j
    by_contra hne
    have hN : 1 ≤ |(rankTwoEmbedding a).val i j - (rankTwoEmbedding b).val i j| :=
      Int.one_le_abs (sub_ne_zero.mpr hne)
    have hR : (1 : ℝ) ≤ |((rankTwoEmbedding a).val i j : ℝ) -
        ((rankTwoEmbedding b).val i j : ℝ)| := by exact_mod_cast hN
    have hL := (dist_pi_lt_iff hpos).mp (hentry i) j
    rw [Real.dist_eq] at hL
    exact (not_lt_of_ge hR) hL
  exact hab (rankTwoEmbedding_injective he)

/-- Closed in the ordinary finite-dimensional matrix coordinate topology. -/
theorem rankTwoRealCoordinates_closed : IsClosed (Set.range rankTwoRealCoordinates) := by
  apply Metric.isClosed_of_pairwise_le_dist (by norm_num : (0 : ℝ) < 1)
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  apply rankTwoRealCoordinates_separated
  intro hab
  exact hxy (congrArg rankTwoRealCoordinates hab)

/-- The concrete subgroup is uniformly discrete: a unit open ball around any
matrix point of the subgroup contains no other subgroup point. -/
theorem rankTwoRealCoordinates_isolated (g : FreeRankTwo) (x : Fin 2 → Fin 2 → ℝ)
    (hx : x ∈ Set.range rankTwoRealCoordinates)
    (hd : dist x (rankTwoRealCoordinates g) < 1) :
    x = rankTwoRealCoordinates g := by
  obtain ⟨a, rfl⟩ := hx
  by_contra hne
  have hag : a ≠ g := fun he => hne (congrArg rankTwoRealCoordinates he)
  exact (not_lt_of_ge (rankTwoRealCoordinates_separated hag)) hd

end
end R407
