import R256.ActualVariation
import Mathlib.Probability.Distributions.Gaussian.Real

/-! A genuine finite Gaussian mesh, with independent coordinates, its actual
coordinate filtration, and its conditional expectations and interval laws. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators ProbabilityTheory

abbrev GSpace (N : ℕ) := Fin N → ℝ

noncomputable def gMeasure (N : ℕ) (v : ℝ≥0) : Measure (GSpace N) :=
  Measure.pi (fun _ : Fin N => gaussianReal 0 v)

instance (N : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (gMeasure N v) := by
  unfold gMeasure
  infer_instance

theorem g_coordinate_law (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    (gMeasure N v).map (fun x => x i) = gaussianReal 0 v := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have heq : (fun x : GSpace N => x i) ⁻¹' s =
      Set.pi Set.univ (fun j => if j=i then s else Set.univ) := by
    ext x
    constructor
    · intro hx j hj
      by_cases hji : j=i
      · subst j
        simpa using hx
      · simp [hji]
    · intro hx
      simpa using hx i (Set.mem_univ i)
  rw [heq,gMeasure,Measure.pi_pi]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem g_coordinates_independent (N : ℕ) (v : ℝ≥0) :
    iIndepFun (fun (i : Fin N) (x : GSpace N) => x i) (gMeasure N v) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)]
  rw [show (fun (x : GSpace N) i => x i) = id from rfl, Measure.map_id]
  simp only [g_coordinate_law]
  rfl

theorem g_coordinate_integrable (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    Integrable (fun x : GSpace N => x i) (gMeasure N v) := by
  have h := (integrable_map_measure (μ := gMeasure N v) (f := fun x : GSpace N => x i) (g := id)
    (stronglyMeasurable_id.aestronglyMeasurable) (measurable_pi_apply i).aemeasurable).mp
  simp only [g_coordinate_law] at h
  exact h (memLp_one_iff_integrable.mp (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num)))

theorem g_coordinate_mean (N : ℕ) (v : ℝ≥0) (i : Fin N) :
    ∫ x : GSpace N, x i ∂gMeasure N v = 0 := by
  have h := integral_map (μ := gMeasure N v) (φ := fun x : GSpace N => x i)
    (measurable_pi_apply i).aemeasurable (f := id) stronglyMeasurable_id.aestronglyMeasurable
  rw [g_coordinate_law] at h
  change ∫ y, y ∂gaussianReal 0 v = _ at h
  rw [integral_id_gaussianReal] at h
  exact h.symm

noncomputable def gFiltration (N : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (GSpace N)) where
  seq t := ⨆ i : Fin N, ⨆ (_ : i.val < t), MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance
  mono' _ _ hst := iSup_mono fun i => iSup_mono' fun hi => ⟨hi.trans_le hst, le_rfl⟩
  le' t := iSup_le fun i => iSup_le fun _ => (measurable_pi_apply i).comap_le

noncomputable def gPartial (N : ℕ) (t : ℕ) (x : GSpace N) : ℝ :=
  ∑ i : Fin N, if i.val < t then x i else 0

theorem g_partial_condExp (N : ℕ) (v : ℝ≥0) (t : ℕ) :
    (gMeasure N v)[gPartial N N | gFiltration N t] =ᵐ[gMeasure N v] gPartial N t := by
  let μ := gMeasure N v
  let F := gFiltration N
  have hterm : gPartial N N = ∑ i : Fin N, (fun x : GSpace N => x i) := by
    funext x
    simp [gPartial, Finset.sum_apply, Fin.is_lt]
  rw [hterm]
  have hsum := condExp_finset_sum (μ := μ) (s := Finset.univ)
    (f := fun i (x : GSpace N) => x i) (fun i _ => g_coordinate_integrable N v i) (F t)
  refine hsum.trans ?_
  have hcoord (i : Fin N) :
      μ[(fun x : GSpace N => x i) | F t] =ᵐ[μ] fun x => if i.val < t then x i else 0 := by
    by_cases hi : i.val < t
    · have hle : MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance ≤ F t := by
        change _ ≤ ⨆ j : Fin N, ⨆ (_ : j.val < t), MeasurableSpace.comap (fun x : GSpace N => x j) inferInstance
        exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
      have hsm := ((comap_measurable (fun x : GSpace N => x i)).stronglyMeasurable).mono hle
      rw [condExp_of_stronglyMeasurable (F.le t) hsm (g_coordinate_integrable N v i)]
      simp [hi]
    · let S : Set (Fin N) := {i}
      let T : Set (Fin N) := {j | j.val < t}
      have hdisj : Disjoint S T := by
        simp [S,T,hi]
      have hind := indep_iSup_of_disjoint
        (μ := μ) (m := fun i : Fin N => MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance)
        (fun i => (measurable_pi_apply i).comap_le) (g_coordinates_independent N v).iIndep hdisj
      have hsingle : (⨆ j ∈ S, MeasurableSpace.comap (fun x : GSpace N => x j) inferInstance) =
            MeasurableSpace.comap (fun x : GSpace N => x i) inferInstance := by
        simp [S]
      rw [hsingle] at hind
      have hcond := condExp_indep_eq (μ := μ) (m₂ := F t)
        (measurable_pi_apply i).comap_le (F.le t)
        (comap_measurable (fun x : GSpace N => x i)).stronglyMeasurable hind
      exact hcond.trans (Filter.EventuallyEq.of_eq (by simp [μ,g_coordinate_mean,hi]))
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin N,
    μ[(fun x : GSpace N => x i) | F t] x = if i.val < t then x i else 0 :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  simp only [Finset.sum_apply, gPartial]
  exact Finset.sum_congr rfl (fun i _ => hx i)

theorem g_sum_law (N : ℕ) (v : ℝ≥0) (S : Finset (Fin N)) :
    (gMeasure N v).map (fun x : GSpace N => ∑ i ∈ S, x i) =
      gaussianReal 0 ((S.card:ℝ≥0)*v) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, gaussianReal_zero_var]
    rw [Measure.map_const]
    simp
  | @insert i S hi ih =>
    let μ := gMeasure N v
    let X : GSpace N → ℝ := fun x => ∑ j ∈ S, x j
    let Y : GSpace N → ℝ := fun x => x i
    have hX : Measurable X := by unfold X; fun_prop
    have hY : Measurable Y := measurable_pi_apply i
    have hind : IndepFun X Y μ := by
      have hh := (g_coordinates_independent N v).indepFun_finset_sum_of_notMem
        (fun j => measurable_pi_apply j) hi
      have heq : (∑ j ∈ S, (fun x : GSpace N => x j)) = X := by
        funext x
        simp [Finset.sum_apply, X]
      rw [heq] at hh
      exact hh
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind
    have hsum : (gMeasure N v).map (fun x : GSpace N => ∑ j ∈ insert i S, x j) =
          (μ.map X).conv (μ.map Y) := by
      unfold Measure.conv
      rw [← hp, Measure.map_map (by fun_prop) (hX.prodMk hY)]
      congr 1
      funext x
      simp [Finset.sum_insert hi, X,Y, add_comm]
    rw [hsum, show μ.map X = gaussianReal 0 ((S.card:ℝ≥0)*v) from ih,
      show μ.map Y = gaussianReal 0 v from g_coordinate_law N v i, gaussianReal_conv_gaussianReal]
    congr 1
    · simp
    · rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring

end R256.Actual
