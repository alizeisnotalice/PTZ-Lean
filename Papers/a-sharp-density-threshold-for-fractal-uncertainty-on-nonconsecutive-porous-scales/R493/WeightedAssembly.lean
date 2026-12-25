import R493.LatticeCutoff
import R493.LatticeBudget
import R493.FiniteL2
import R493.ChainReceiver
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical SchwartzMap FourierTransform
noncomputable section
set_option maxHeartbeats 2800000

lemma localProduct_energy {d : ℕ} (φ : 𝓢(DVec d,ℂ)) (f : ActualL2 d) (U : Set (DVec d)) :
    (regionNorm U (boundedMul (schwartzBounded φ) f))^2=
      ∫ x in U,‖φ x‖^2*‖f x‖^2 := by
  rw [regionNorm_sq_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (boundedMul_ae (schwartzBounded φ) f)] with x hx
  rw [hx]
  change ‖φ x*f x‖^2=_
  rw [norm_mul,mul_pow]

lemma localProduct_integrable {d : ℕ} (φ : 𝓢(DVec d,ℂ)) (f : ActualL2 d) :
    Integrable (fun x=>‖φ x‖^2*‖f x‖^2) volume := by
  apply (normSq_integrable (boundedMul (schwartzBounded φ) f)).congr
  filter_upwards [boundedMul_ae (schwartzBounded φ) f] with x hx
  rw [hx]
  change ‖φ x*f x‖^2=_
  rw [norm_mul,mul_pow]

lemma fullProduct_energy {d : ℕ} (φ : 𝓢(DVec d,ℂ)) (f : ActualL2 d) :
    ‖boundedMul (schwartzBounded φ) f‖^2=
      ∫ x,‖φ x‖^2*‖f x‖^2 := by
  rw [←normSq_integral_eq]
  apply integral_congr_ae
  filter_upwards [boundedMul_ae (schwartzBounded φ) f] with x hx
  rw [hx]
  change ‖φ x*f x‖^2=_
  rw [norm_mul,mul_pow]

lemma latticeCell_weight_comparison {d : ℕ} (F : Set (DVec d)) (k : LatticeIndex d)
    (x : DVec d) (hx : x ∈ latticeCell k) :
    distanceWeight F 1 x ≤ (1+Real.sqrt d/2)*distanceWeight F 1 (latticePoint k) := by
  have h := distanceWeight_ratio F (latticePoint k) x
  rw [dist_comm (latticePoint k) x,dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [latticeCell_norm_bound k x hx])
    (distanceWeight_pos F (by norm_num : 0 < (1:ℝ)) _).le)

lemma finite_disjoint_setIntegral_le {d : ℕ} {ι : Type*} (K : Finset ι)
    (U : ι→Set (DVec d)) (V : Set (DVec d)) (hV : MeasurableSet V)
    (hU : ∀ i,MeasurableSet (U i)) (hdis : Pairwise (Function.onFun Disjoint U))
    (hsub : ∀ i,U i ⊆ V) (f : DVec d→ℝ) (hf : Integrable f volume) (hn : ∀ x,0 ≤ f x) :
    (∑ i ∈ K,∫ x in U i,f x) ≤ ∫ x in V,f x := by
  have hI : ∀ i ∈ K,Integrable ((U i).indicator f) volume := fun i _=>hf.indicator (hU i)
  simp_rw [←integral_indicator (hU _)]
  rw [←integral_finset_sum K hI,←integral_indicator hV]
  apply integral_mono (integrable_finset_sum K hI) (hf.indicator hV)
  intro x
  change (∑ i ∈ K,(U i).indicator f x) ≤ V.indicator f x
  by_cases hx : ∃ i ∈ K,x ∈ U i
  · obtain ⟨i,hi,hxi⟩ := hx
    rw [Set.indicator_of_mem (hsub i hxi),Finset.sum_eq_single i]
    · simp [hxi]
    · intro j hj hne
      exact Set.indicator_of_notMem (fun hy=>Set.disjoint_left.mp (hdis hne) hy hxi) _
    · intro hnot
      exact False.elim (hnot hi)
  · have he : (∑ i ∈ K,(U i).indicator f x)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact Set.indicator_of_notMem (fun h=>hx ⟨i,hi,h⟩) _
    rw [he]
    by_cases h : x ∈ V <;> simp [h,hn]

/-- Actual weighted aggregation of local continuation estimates over
any set of physically populated cells. The local quantitative inequality
is the explicitly exposed analytic input (later supplied by BF chain).
The weight sample at the lattice center rather than the supremum changes
only the fixed dimension-dependent constant. -/
theorem weighted_partial_receiver {d : ℕ} (φ : 𝓢(DVec d,ℂ)) (C : ℝ)
    (hC : 1 ≤ C)
    (hφ : ∀ x : DVec d,‖x‖ ≤ Real.sqrt d/2→1 ≤ ‖φ x‖)
    (hoverlap : ∀ (F : Set (DVec d)) (x : DVec d) (K : Finset (LatticeIndex d)),
      (∑ k ∈ K,distanceWeight F 1 (latticePoint k)*‖φ (x-latticePoint k)‖^2) ≤ C*distanceWeight F 1 x)
    (F : Set (DVec d)) (f : ActualL2 d) (G : Set (LatticeIndex d))
    (U : LatticeIndex d→Set (DVec d)) (hU : ∀ k,MeasurableSet (U k)) (hsub : ∀ k,U k ⊆ latticeCell k)
    (L ε : ℝ) (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hlocal : ∀ k ∈ G,
      regionNorm (latticeCell k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f) ≤
      L*regionNorm (U k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f)+
      ε*‖boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f‖) :
    let D := ⋃ k ∈ G,latticeCell k
    let W := ⋃ k ∈ G,U k
    let Cstar := Real.sqrt ((1+Real.sqrt d/2)*C)
    Real.sqrt (∫ x in D,weightedDensity F 1 f x) ≤
      Cstar*L*Real.sqrt (∫ x in W,weightedDensity F 1 f x)+Cstar*ε*Real.sqrt (weightedMass F 1 f) := by
  dsimp only
  let w (k : LatticeIndex d) := distanceWeight F 1 (latticePoint k)
  let g (k : LatticeIndex d) := boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) f
  let a (k : LatticeIndex d) := Real.sqrt (w k)*regionNorm (latticeCell k) (g k)
  let b (k : LatticeIndex d) := Real.sqrt (w k)*regionNorm (U k) (g k)
  let c (k : LatticeIndex d) := Real.sqrt (w k)*‖g k‖
  let D := ⋃ k ∈ G,latticeCell k
  let W := ⋃ k ∈ G,U k
  let A := 1+Real.sqrt (d:ℝ)/2
  let M := weightedMass F 1 f
  let V := ∫ x in W,weightedDensity F 1 f x
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw : ∀ k,0 ≤ w k := fun k=>(distanceWeight_pos F (by norm_num : 0 < (1:ℝ)) _).le
  have hnon : ∀ x,0 ≤ weightedDensity F 1 f x := weightedDensity_nonneg F (by norm_num) f
  have hI := weightedDensity_integrable F (by norm_num : 0 < (1:ℝ)) f
  have hW : MeasurableSet W := MeasurableSet.biUnion (Set.to_countable G) fun k hk=>hU k
  have hM : 0 ≤ M := integral_nonneg hnon
  have hV : 0 ≤ V := setIntegral_nonneg hW (fun x hx=>hnon x)
  have ha : ∀ k,0 ≤ a k := fun k=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb : ∀ k,0 ≤ b k := fun k=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hc : ∀ k,0 ≤ c k := fun k=>mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have perCell (k : LatticeIndex d) :
      (∫ x in latticeCell k,weightedDensity F 1 f x) ≤ A*(a k)^2 := by
    have heq : (a k)^2=w k*(∫ x in latticeCell k,‖φ (x-latticePoint k)‖^2*‖f x‖^2) := by
      simp only [a,mul_pow,Real.sq_sqrt (hw k)]
      dsimp only [g]
      rw [localProduct_energy]
      rfl
    rw [heq,←mul_assoc,←integral_const_mul]
    apply setIntegral_mono_on hI.restrict ((localProduct_integrable (translateSchwartz (latticePoint k) φ) f).const_mul (A*w k)).restrict (latticeCell_measurable k)
    intro x hx
    have hcmp := latticeCell_weight_comparison F k x hx
    have hcut := hφ _ (latticeCell_norm_bound k x hx)
    have hw' := mul_nonneg hA (hw k)
    unfold weightedDensity
    change distanceWeight F 1 x*‖f x‖^2≤A*w k*(‖φ (x-latticePoint k)‖^2*‖f x‖^2)
    change distanceWeight F 1 x≤A*w k at hcmp
    have h1 := mul_le_mul_of_nonneg_right hcmp (sq_nonneg ‖f x‖)
    exact h1.trans (by
      have h2 : 1 ≤ ‖φ (x-latticePoint k)‖^2 := by nlinarith
      have H := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw' (sq_nonneg ‖f x‖))
      nlinarith)
  have perB (k : LatticeIndex d) :
      (b k)^2≤C*(∫ x in U k,weightedDensity F 1 f x) := by
    simp only [b,mul_pow,Real.sq_sqrt (hw k)]
    dsimp only [g]
    rw [localProduct_energy,←integral_const_mul,←integral_const_mul]
    apply setIntegral_mono_on ((localProduct_integrable (translateSchwartz (latticePoint k) φ) f).const_mul (w k)).restrict
      (hI.const_mul C).restrict (hU k)
    intro x hx
    have h := hoverlap F x {k}
    simp only [Finset.sum_singleton] at h
    change w k*‖φ (x-latticePoint k)‖^2 ≤ C*distanceWeight F 1 x at h
    change w k*(‖φ (x-latticePoint k)‖^2*‖f x‖^2) ≤ C*(distanceWeight F 1 x*‖f x‖^2)
    have hh := mul_le_mul_of_nonneg_right h (sq_nonneg ‖f x‖)
    nlinarith [hh]
  have sumC (K : Finset (LatticeIndex d)) : (∑ k ∈ K,(c k)^2) ≤ C*M := by
    simp only [c,mul_pow,Real.sq_sqrt (hw _)]
    simp_rw [g,fullProduct_energy,←integral_const_mul]
    change _≤C*(∫ x,weightedDensity F 1 f x)
    rw [←integral_finset_sum K (fun k hk=>(localProduct_integrable (translateSchwartz (latticePoint k) φ) f).const_mul (w k)),
      ←integral_const_mul]
    apply integral_mono (integrable_finset_sum K (fun k hk=>(localProduct_integrable (translateSchwartz (latticePoint k) φ) f).const_mul (w k))) (hI.const_mul C)
    intro x
    have hh := mul_le_mul_of_nonneg_right (hoverlap F x K) (sq_nonneg ‖f x‖)
    rw [Finset.sum_mul] at hh
    simpa only [w,translateSchwartz_apply,weightedDensity,mul_assoc] using hh
  have sumB (K : Finset (LatticeIndex d)) (hK : ∀ k ∈ K,k ∈ G) : (∑ k ∈ K,(b k)^2) ≤ C*V := by
    have hdis : Pairwise (Function.onFun Disjoint U) :=
      fun k l hne=>(latticeCell_pairwise hne).mono (hsub k) (hsub l)
    let U' (k : LatticeIndex d) := if k ∈ G then U k else ∅
    have hU' : ∀ k,MeasurableSet (U' k) := by intro k; unfold U'; split <;> simp [hU]
    have hsub' : ∀ k,U' k ⊆ W := by
      intro k
      by_cases hk : k ∈ G
      · simp only [U',if_pos hk]
        exact subset_iUnion_of_subset k (subset_iUnion_of_subset hk subset_rfl)
      · simp [U',hk]
    have hdis' : Pairwise (Function.onFun Disjoint U') := by
      intro k l hne
      by_cases hk : k ∈ G <;> by_cases hl : l∈G <;> simp [Function.onFun,U',hk,hl,show Disjoint (U k) (U l) from hdis hne]
    have hc := finite_disjoint_setIntegral_le K U' W hW hU' hdis' hsub' _ hI hnon
    have hc' : (∑ k ∈ K,∫ x in U k,weightedDensity F 1 f x) ≤ V := by
      convert hc using 1
      apply Finset.sum_congr rfl
      intro k hk
      simp [U',hK k hk]
    calc
      _ ≤ ∑ k ∈ K,C*(∫ x in U k,weightedDensity F 1 f x) := Finset.sum_le_sum fun k _=>perB k
      _ = C*(∑ k ∈ K,∫ x in U k,weightedDensity F 1 f x) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hc' (by linarith)
  have hfinite : ∀ K : Finset (LatticeIndex d),(∀ k ∈ K,k ∈ G) →
      Real.sqrt (∑ k ∈ K,∫ x in latticeCell k,weightedDensity F 1 f x) ≤
        Real.sqrt (A*C)*L*Real.sqrt V+Real.sqrt (A*C)*ε*Real.sqrt M := by
    intro K hK
    have hlocal' : ∀ k ∈ K,a k ≤ L*b k+ε*c k := by
      intro k hk
      have h := mul_le_mul_of_nonneg_left (hlocal k (hK k hk)) (Real.sqrt_nonneg (w k))
      dsimp [a,b,c,g]
      nlinarith
    have hsq : (∑ k ∈ K,∫ x in latticeCell k,weightedDensity F 1 f x) ≤ A*(∑ k ∈ K,(a k)^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _=>perCell k
    calc
      _ ≤ Real.sqrt A * finiteL2 K a := by
        have hh := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul hA] at hh
        exact hh
      _ ≤ Real.sqrt A * finiteL2 K (fun k=>L*b k+ε*c k) :=
        mul_le_mul_of_nonneg_left (finiteL2_mono K a _ (fun k _=>ha k) hlocal') (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt A*(L*finiteL2 K b+ε*finiteL2 K c) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        exact (finiteL2_triangle K (fun k=>L*b k) (fun k=>ε*c k)).trans_eq
          (by rw [finiteL2_mul K b L hL,finiteL2_mul K c ε he])
      _ ≤ Real.sqrt A*(L*(Real.sqrt C*Real.sqrt V)+ε*(Real.sqrt C*Real.sqrt M)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ hL
          have hh := Real.sqrt_le_sqrt (sumB K hK)
          rwa [Real.sqrt_mul (by linarith : 0 ≤ C)] at hh
        · apply mul_le_mul_of_nonneg_left _ he
          have hh := Real.sqrt_le_sqrt (sumC K)
          rwa [Real.sqrt_mul (by linarith : 0 ≤ C)] at hh
      _ = _ := by rw [Real.sqrt_mul hA]; ring
  -- Countable union of actual populated cells. The finite sums converge
  -- by the proven disjoint measure partition, then pass through sqrt.
  let Q (k : LatticeIndex d) := if k ∈ G then latticeCell k else ∅
  have hQ : ∀ k,MeasurableSet (Q k) := by intro k; unfold Q; split <;> simp [latticeCell_measurable]
  have hQdis : Pairwise (Function.onFun Disjoint Q) := by
    intro k l hne
    by_cases hk : k ∈ G <;> by_cases hl : l∈G <;> simp [Function.onFun,Q,hk,hl,show Disjoint (latticeCell k) (latticeCell l) from latticeCell_pairwise hne]
  have hQeq : (⋃ k,Q k)=D := by ext x; simp [Q,D]
  have hsum := hasSum_integral_iUnion hQ hQdis hI.restrict
  rw [hQeq] at hsum
  have hLim := Real.continuous_sqrt.continuousAt.tendsto.comp hsum
  have hlimBound := le_of_tendsto hLim (Filter.Eventually.of_forall (fun K : Finset (LatticeIndex d)=>by
    let K' := K.filter (fun k=>k ∈ G)
    have heq : (∑ k ∈ K,∫ x in Q k,weightedDensity F 1 f x)=
        ∑ k ∈ K',∫ x in latticeCell k,weightedDensity F 1 f x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hg : k ∈ G <;> simp [Q,hg]
    change Real.sqrt (∑ k ∈ K,∫ x in Q k,weightedDensity F 1 f x) ≤ _
    rw [heq]
    exact hfinite K' (fun k hk=>(Finset.mem_filter.mp hk).2)))
  exact hlimBound

end
end R493
