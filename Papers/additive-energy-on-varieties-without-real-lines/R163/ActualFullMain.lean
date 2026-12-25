import R163.ActualFinalPartition
import R163.ActualHypersurfaceCrossing
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem realHypersurfaceCrossing_proved : RealHypersurfaceCrossing := by
  intro n F q hF v D hD hq
  exact actual_hypersurface_crossing_bound F q hF v D hD hq

/-- Complete actual geometric partition receiver. The coarse wall polynomial
budget and polynomial B exponent in the cell-crossing estimate suffice for
both original final energy rates; no abstract component count is assumed. -/
theorem actual_full_geometric_partition {n k B D:ℕ}
    (hk:2≤k) (hB:1≤B) (hD:4*B≤D)
    {S:Set (RealCoords n)} (hS:RealIrredBudget n k B S)
    (A:Finset (RealCoords n)) (hA:(A:Set (RealCoords n))⊆S):
    ∃ (W:Finset (RealCoords n)) (I:Finset ℕ) (cell:ℕ→Finset (RealCoords n)) (S_W:Set (RealCoords n)),
      A=W∪I.biUnion cell∧W⊆A∧(∀ i∈I,cell i⊆A)∧
      (I:Set ℕ).PairwiseDisjoint cell∧
      (∀ i∈I,((cell i).card:ℝ)≤finalPartitionConstant n*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^k)∧
      (∀ t:RealCoords n,t≠0→
        (((I×ˢI).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
          finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^(k-1))∧
      RealVarietyBudget n (k-1) (B*D^(4^n-1)) S_W∧(W:Set (RealCoords n))⊆S_W:=by
  classical
  by_cases h0:A=∅
  · subst A
    exact ⟨∅,∅,fun _=>∅,∅,by simp,by simp,by simp,by simp [Set.PairwiseDisjoint],
      by simp,by intro t ht; simp;exact mul_nonneg (mul_nonneg (finalPartitionConstant_pos n).le (by positivity)) (by positivity),
      realVariety_empty _ _ _,by simp⟩
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨V,hV,rfl,hl⟩:=hS
  obtain ⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.mpr h0
  have hp:(realPart V).Nonempty:=⟨x,hA hx⟩
  have hkn:j+1≤n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨M,g,hgi,hgin,hg,hfib,hMQ⟩:=actual_common_irred_projection hV
  let π:=realMatrixProjection M
  let πC:=complexMatrixProjection M
  have hπ:∀ x,πC (realEmbed x)=realEmbed (π x):=matrixProjection_real_compatible M
  have hD1:1≤D:=by omega
  obtain ⟨q,hq0,hq,hbal⟩:=actual_polynomial_partition_unconditional n (j+1) B D V hV (A.image π) hk hD1
  let U:=polynomialComplement q
  have hbalance:∀ z∈U,(((A.image π).filter (fun y=>y∈connectedComponentIn U z)).card:ℝ)≤
      partitionConstant n*(A.card:ℝ)/(D:ℝ)^(j+1):=by
    intro z hz
    have hb:=hbal z hz
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_image_le) (partitionConstant_pos n).le) (by positivity))
  have hcross:∀ t:RealCoords n,t≠0→
      (projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)).Finite ∧
        ((projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)).ncard:ℝ)≤
          finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^((j+1)-1):=by
    intro t ht
    exact actual_projected_cross_bound realHypersurfaceCrossing_proved hV hp hl hk hD1 M hMQ q hq t ht
  have hFiberCard:∀ y,(A.filter (fun x=>π x=y)).card≤B:=
    projected_fiber_card A hA π.toContinuousLinearMap πC hπ B hfib
  obtain ⟨W,I,cell,hwall,hcover,hWA,hcell,hdis,hsize,hpair⟩:=
    actual_pair_partition_transfer (realPart V) A hA π U B hFiberCard hbalance hcross
  let VW:=actualWall V πC q
  have hVW:VarietyBudget j (B*D^(4^n-1)) VW:=
    actual_wall_coarse_budget hV (by omega) (by omega) g M hgi hgin hg q hq0 hq
  have hlW:¬ContainsRealLine (realPart VW):=lineFree_of_subset inter_subset_left hl
  have hwallSub:(W:Set (RealCoords n))⊆realPart VW:=by
    intro x hx
    rw [show VW=actualWall V πC q from rfl,actualWall_realPart π.toContinuousLinearMap πC hπ q]
    have hh:x∈A∧π x∉U:=by simpa only [hwall,Finset.mem_coe,Finset.mem_filter] using hx
    exact ⟨hA hh.1,not_not.mp hh.2⟩
  refine ⟨W,I,cell,realPart VW,hcover,hWA,hcell,hdis,?_,hpair,?_,hwallSub⟩
  · intro i hi
    have H:=hsize i hi
    calc
      _≤(B:ℝ)*(partitionConstant n*(A.card:ℝ)/(D:ℝ)^(j+1)):=H
      _=partitionConstant n*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^(j+1):=by ring
      _≤_:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)) (by positivity)
  · simpa only [Nat.add_sub_cancel] using (show RealVarietyBudget n j (B*D^(4^n-1)) (realPart VW) from ⟨VW,hVW,rfl,hlW⟩)

/-- The actual induction instance, using a fixed degree exponent
crossingPower n only as a numerical parameter; the true spaces have dimension n. -/
def fullActualPartitioningInput (n:ℕ):R163.PolyWall.PartitioningInput (RealCoords n) where
  n:=crossingPower n
  wallPower:=4^n-1
  C_n:=finalPartitionConstant n
  hC_n_pos:=finalPartitionConstant_pos n
  IsVariety:=RealVarietyBudget n
  IsIrredVariety:=RealIrredBudget n
  mono_dim:=realVariety_mono_dim
  dim_zero_card_le:=realVariety_dim_zero_bound
  dim_one_energy_le:=by
    intro B S hS A hA
    obtain ⟨V,hV,rfl,hl⟩:=hS
    exact_mod_cast actual_curve_energy_unconditional V hV hl A hA
  decompose_irred:=by
    intro k B V hk hB hV A hA
    exact actual_decompose_range hk hB hV A hA
  partition:=by
    intro k B D V hk hB hD hV A hA
    exact actual_full_geometric_partition hk hB hD hV A hA

/-- Actual epsilon-loss theorem, with no external geometry hypothesis, in
the genuine finite affine-section degree convention. -/
theorem actual_energy_epsilon_unconditional (n k:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ B:ℕ,1≤B→∀ V:Set (ComplexCoords n),VarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(R163.PolyWall.exponent k+ε):=by
  obtain ⟨C,L,hC,hL,H⟩:=R163.PolyWall.thm_1_1_eps (fullActualPartitioningInput n) k ε hε
  refine ⟨C,L,hC,hL,?_⟩
  intro B hB V hV hl A hA
  exact H B hB (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

/-- Actual logarithmic-loss theorem, with no external geometry hypothesis,
in the same genuine finite affine-section degree convention. -/
theorem actual_energy_log_unconditional (n k B:ℕ) (hk:3≤k) (hB:1≤B):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ V:Set (ComplexCoords n),VarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
          (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent k)*(Real.log (2+A.card))^L:=by
  obtain ⟨C,L,hC,hL,H⟩:=R163.PolyWall.thm_1_1_log (fullActualPartitioningInput n) k hk B hB
  refine ⟨C,L,hC,hL,?_⟩
  intro V hV hl A hA
  exact H (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

end
end R163.Actual
