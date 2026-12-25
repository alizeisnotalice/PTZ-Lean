import R17.ActualGridMeasure
import R17.GridNeighborhood

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Exact actual vector-moment composition across arbitrary levels. -/
theorem gridVector_composed {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)):
    ∀k l,l≤k→ ∀p:LatticeIndex d M,
      gridVector (physicalScale s₀ k) p.1 v =
        ∑q:LatticeIndex d M,composedCoeff (actualGridWeight s₀ M) k l p q •
          gridVector (physicalScale s₀ l) q.1 v := by
  intro k
  induction k with
  | zero =>
    intro l hl p
    have he:l=0:=by omega
    subst l
    simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
    simp
  | succ k ih =>
    intro l hl p
    by_cases h:l=k+1
    · subst l
      simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
      simp
    · have hle:l≤k:=by omega
      rw [actual_gridVector_refine hv hs hbox k p]
      simp_rw [ih l hle,composedCoeff_succ hle,smul_sum,Finset.sum_smul,smul_smul]
      rw [sum_comm]

def totalGridMass (s₀:ℝ) (M k:ℕ) (v:X d→X d):ℝ :=
  ∑p:LatticeIndex d M,gridMass (physicalScale s₀ k) p.1 v

theorem totalGridMass_mono {v:X d→X d} (hv:Integrable v volume)
    {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ):
    totalGridMass s₀ M (k+1) v≤ totalGridMass s₀ M k v := by
  unfold totalGridMass
  have H (p:LatticeIndex d M):gridMass (physicalScale s₀ (k+1)) p.1 v≤
      ∑q:LatticeIndex d M,actualGridWeight s₀ M k p q*gridMass (physicalScale s₀ k) q.1 v := by
    unfold gridMass
    rw [actual_gridVector_refine hv hs hbox k p]
    refine (norm_sum_le _ _).trans_eq ?_
    apply sum_congr rfl
    intro q _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤actualGridWeight s₀ M k p q from interpolationCoeff_nonneg _ _ _)]
  exact (sum_le_sum fun p _=>H p).trans_eq (sum_refinement_columns _ _ (actualGridWeight_columns hs hM k))

lemma totalGridMass_nonneg (s₀:ℝ) (M k:ℕ) (v:X d→X d):
    0≤ totalGridMass s₀ M k v:=sum_nonneg fun p _=>gridMass_nonneg _ _ _

/-- True preferred angular direction at each literal grid cell, found
by taking its exact maximum-mass 128-neighbour. -/
def preferredDirection {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (z:LatticeIndex d M):X d:=θ (maxMassNeighbor 128 a z)

def worstAngularChoice {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):LatticeIndex d M :=
  Classical.choose ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)

def spatialDefect {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):ℝ:=
  ‖preferredDirection a θ (worstAngularChoice a θ q)-θ q‖^2

lemma worstAngularChoice_mem {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):worstAngularChoice a θ q∈gridNeighborhood 80 q:=
  (Classical.choose_spec ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)).1

lemma spatialDefect_dominates {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    {q z:LatticeIndex d M} (hz:z∈gridNeighborhood 80 q):
    ‖preferredDirection a θ z-θ q‖^2≤spatialDefect a θ q:=
  (Classical.choose_spec ((gridNeighborhood 80 q).exists_max_image
    (fun z=>‖preferredDirection a θ z-θ q‖^2) ⟨q,gridNeighborhood_self 80 q⟩)).2 z hz

lemma spatialDefect_nonneg {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (q:LatticeIndex d M):0≤spatialDefect a θ q:=sq_nonneg _

lemma spatialDefect_le_four {M:ℕ} (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (hu:∀q,‖θ q‖=1) (q:LatticeIndex d M):spatialDefect a θ q≤4 := by
  unfold spatialDefect preferredDirection
  have H:=norm_sub_le (θ (maxMassNeighbor 128 a (worstAngularChoice a θ q))) (θ q)
  rw [hu,hu] at H
  have H2:=pow_le_pow_left₀ (norm_nonneg _) H 2
  norm_num at H2
  exact H2

def gridAngularDefect (e:X d) (s₀:ℝ) (M k:ℕ) (v:X d→X d) (q:LatticeIndex d M):ℝ :=
    spatialDefect (fun p=>gridMass (physicalScale s₀ k) p.1 v)
      (fun p=>gridDirection e (physicalScale s₀ k) p.1 v) q

lemma physicalScale_eleven (s₀:ℝ) (k:ℕ):
    physicalScale s₀ (k+11)=2048*physicalScale s₀ k:=by
  unfold physicalScale
  rw [pow_add]
  norm_num
  ring

/-- Actual source §4.2 spatial angular charge, paid by the *genuine*
difference of the geometric grid mass at two levels eleven apart.
All neighbour maximizations, actual interpolation, and multiplicity
are taken on the fixed finite padded lattice. -/
theorem gridAngularDefect_paid {v:X d→X d} (hv:Integrable v volume)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ):
    (∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*gridAngularDefect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*(totalGridMass s₀ M k v-totalGridMass s₀ M (k+11) v) := by
  let a:=fun q:LatticeIndex d M=>gridMass (physicalScale s₀ k) q.1 v
  let θ:=fun q:LatticeIndex d M=>gridDirection e (physicalScale s₀ k) q.1 v
  let A:=fun p:LatticeIndex d M=>gridMass (physicalScale s₀ (k+11)) p.1 v
  let θp:=fun p:LatticeIndex d M=>gridDirection e (physicalScale s₀ (k+11)) p.1 v
  let w:LatticeIndex d M→LatticeIndex d M→ℝ:=fun p q=>composedCoeff (actualGridWeight s₀ M) (k+11) k p q
  let W:LatticeIndex d M→LatticeIndex d M:=fun q=>maxMassNeighbor 128 a (worstAngularChoice a θ q)
  have hvect:∀p,(∑q,(w p q*a q) • θ q)=A p • θp p := by
    intro p
    unfold a θ A θp
    simp_rw [mul_smul,gridDirection_vector]
    exact (gridVector_composed hv hs hbox (k+11) k (by omega) p).symm
  have hW:∀q,coordNeighbor 208 q.1 (W q).1 ∧ a q≤a (W q):=fun q=>
    nearMaxMass_208 a (worstAngularChoice_mem a θ q)
  have hlower(q z:LatticeIndex d M)(hn:coordNeighbor 208 q.1 z.1):
      (1/3:ℝ)^d≤ w (nearest11Index q) z:=by
    unfold w
    rw [actualGrid_composedCoeff hs M (k+11) k (by omega),physicalScale_eleven,mul_comm (2048:ℝ)]
    exact neighbor208_coarse_hat_lower hn (physicalScale_pos hs k)
  have H:=spatial_direction_charge w a θ A θp nearest11Index W (2048^d:ℕ)
    (c:=(1/3:ℝ)^d) (by positivity)
    (fun p q=>composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
    (fun q=>gridMass_nonneg _ _ _)
    (fun q=>gridDirection_unit e he _ _ _) (fun p=>gridDirection_unit e he _ _ _) hvect
    (composedCoeff_column _ (actualGridWeight_columns hs hM) _ _ (by omega))
    (fun q=>(hW q).2) (fun q=>hlower q q (coordNeighbor_refl 208 _)) (fun q=>hlower q _ (hW q).1)
    nearest11_fiber_card
  simpa only [Nat.cast_pow,Nat.cast_ofNat,gridAngularDefect,spatialDefect,preferredDirection,totalGridMass,
    a,θ,A,θp,W] using H

end
end R17
