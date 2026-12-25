import R411.HilbertPVAllL2
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma actualFourierProjection_inter {n : ℕ} (s t : Set (DVec n))
    (hs : MeasurableSet s) (ht : MeasurableSet t) (u : ActualL2 n) :
    actualFourierProjection s hs (actualFourierProjection t ht u)=actualFourierProjection (s∩t) (hs.inter ht) u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae s hs (actualFourierProjection t ht u),
    actualFourierProjection_freq_ae t ht u,actualFourierProjection_freq_ae (s∩t) (hs.inter ht) u] with ξ h1 h2 h3
  rw [h1,h3]
  by_cases hS : ξ∈s <;> by_cases hT : ξ∈t <;> simp [Set.indicator_apply,hS,hT,h2]

lemma actualFourierProjection_univ {n : ℕ} (u : ActualL2 n) :
    actualFourierProjection univ MeasurableSet.univ u=u := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae univ MeasurableSet.univ u] with ξ hx
  simpa using hx

lemma actualProjection_sub_inter {n : ℕ} (s t : Set (DVec n))
    (hs : MeasurableSet s) (ht : MeasurableSet t) (u : ActualL2 n) :
    actualFourierProjection s hs u-actualFourierProjection (t∩s) (ht.inter hs) u=
      actualFourierProjection (s\t) (hs.diff ht) u := by
  apply (actualFourierL2 n).injective
  rw [map_sub]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae s hs u,
    actualFourierProjection_freq_ae (t∩s) (ht.inter hs) u,
    actualFourierProjection_freq_ae (s\t) (hs.diff ht) u,
    Lp.coeFn_sub (actualFourierL2 n (actualFourierProjection s hs u))
      (actualFourierL2 n (actualFourierProjection (t∩s) (ht.inter hs) u))] with ξ h1 h2 h3 h4
  rw [h4,Pi.sub_apply,h1,h2,h3]
  by_cases hS : ξ∈s <;> by_cases hT : ξ∈t <;> simp [Set.indicator_apply,hS,hT]

lemma actualFourierProjection_energy {n : ℕ} (s : Set (DVec n)) (hs : MeasurableSet s)
    (u : ActualL2 n) :
    ENNReal.ofReal (‖actualFourierProjection s hs u‖^2)=
      spectralMass volume (fun ξ=>actualFourierL2 n u ξ) s := by
  rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_energy]
  rw [← spectralMass_indicator volume _ hs]
  apply lintegral_congr_ae
  filter_upwards [actualFourierProjection_freq_ae s hs u] with ξ h
  rw [h]

/-- Genuine edge energy for arbitrary ancestor masks on all levels; only
the current parent level's overlap is charged. The prefix support is not
required to be nested with any future child mask. -/
theorem actual_prefix_edge_energy {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (P S : I→Set (DVec n)) (hP : ∀ i,MeasurableSet (P i)) (hS : ∀ i,MeasurableSet (S i))
    (hSP : ∀ i,S i⊆P i) (Q : J→Set (DVec n)) (hQ : ∀ j,MeasurableSet (Q j))
    (par : J→I) (L b : ℕ)
    (hcross : ∀ ξ,(Finset.univ.filter fun i=>ξ∈P i).card≤L)
    (hbranch : ∀ i,(Finset.univ.filter fun j=>par j=i).card≤b)
    (u : ActualL2 n) :
    (∑ j : J, ‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2)
      ≤ (b*L:ℕ)*‖u‖^2 := by
  classical
  let f := fun ξ=>actualFourierL2 n u ξ
  let M (i : I) := spectralMass volume f (P i)
  have hE (j : J) : ENNReal.ofReal (‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2)
      ≤ M (par j) := by
    rw [actualFourierProjection_energy]
    exact lintegral_mono_set (Set.diff_subset.trans (hSP (par j)))
  have hF : (∑ j : J, M (par j)) = ∑ i : I, ((Finset.univ.filter fun j=>par j=i).card:ℝ≥0∞)*M i := by
    rw [← Finset.sum_fiberwise Finset.univ par (fun j=>M (par j))]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = ∑ j ∈ Finset.univ with par j=i,M i := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := by simp [nsmul_eq_mul]
  have hmass : (∑ i : I,M i)≤ (L:ℝ≥0∞)*(∫⁻ ξ,‖f ξ‖ₑ^2) :=
    spectralMass_sum_le volume (Lp.memLp (actualFourierL2 n u)).aestronglyMeasurable.aemeasurable P hP L hcross
  have HH : (∑ j : J, ENNReal.ofReal (‖actualFourierProjection (S (par j)\Q j) ((hS _).diff (hQ j)) u‖^2))
      ≤ ((b*L:ℕ):ℝ≥0∞)*ENNReal.ofReal (‖u‖^2) := by
    rw [← (actualFourierL2 n).norm_map u,actualL2_norm_sq_energy]
    calc
      _ ≤ ∑ j : J,M (par j) := Finset.sum_le_sum (fun j _=>hE j)
      _ = _ := hF
      _ ≤ ∑ i : I,(b:ℝ≥0∞)*M i := Finset.sum_le_sum (fun i _=>mul_le_mul_right' (by exact_mod_cast hbranch i) _)
      _ = (b:ℝ≥0∞)*∑ i : I,M i := (Finset.mul_sum _ _ _).symm
      _ ≤ (b:ℝ≥0∞)*((L:ℝ≥0∞)*∫⁻ ξ,‖f ξ‖ₑ^2) := mul_le_mul_left' hmass _
      _ = _ := by rw [← mul_assoc,Nat.cast_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp HH

end
end R411
