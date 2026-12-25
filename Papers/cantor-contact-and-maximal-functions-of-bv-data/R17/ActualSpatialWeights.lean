import R17.PaddedMeshReceiver
import R17.FiniteHistoryRegularity

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma spatialMarginals_measurable (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hm:∀l i j,Measurable (P l i j)):∀k i,Measurable (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>intro i;exact measurable_const
  | succ k ih=>
    intro i
    change Measurable (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    exact Finset.measurable_sum _ (fun j _=>(ih j).mul (hm k j i))

lemma gridLabelMarginal_measurable (s:ℕ→ℝ) (hs:∀k,0<s k) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I):Measurable (gridLabelMarginal s τ z₀ lab Θ ν u k n):=by
  apply spatialMarginals_measurable
  intro l i j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.continuous.measurable

lemma gridMixedRate_measurable (s:ℝ) (hs:0<s) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:LatticeIndex d M→X d) (k:ℕ) (i:I):
    Measurable (fun x=>gridMixedRate s τ z₀ lab Θ k x i):=by
  unfold gridMixedRate
  split_ifs
  · exact measurable_const
  · unfold gridReplacementRate replacementRate
    apply Finset.measurable_sum
    intro q _
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ q
    exact hK.continuous.measurable.mul measurable_const

lemma gridExpectedCost_measurable (s:ℕ→ℝ) (hs:∀k,0<s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridExpectedCost s τ z₀ lab Θ ν u k):=by
  unfold gridExpectedCost gridMixedCost
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · apply spatialMarginals_measurable
    intro l i j
    obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
    exact hK.continuous.measurable
  · apply (gridMixedRate_measurable (s k) (hs k) τ z₀ lab (Θ k) k i).add
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun j _=>(measurable_fderiv ℝ _).norm)

def gridSpatialWeight (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (x:X d):ℝ:=
  pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν u l x) (k+1)

lemma gridSpatialWeight_measurable (s:ℕ→ℝ) (hs:∀k,0<s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridSpatialWeight s τ z₀ lab Θ ν u k):=by
  unfold gridSpatialWeight
  simp_rw [pastDecay_sum_formula]
  exact Finset.measurable_sum _ (fun l _=>measurable_const.mul (gridExpectedCost_measurable s hs τ z₀ lab Θ ν u l))

lemma gridSpatialWeight_nonneg (s:ℕ→ℝ) (hs:∀k,0<s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤u i) (k:ℕ) (x:X d):
    0 ≤ gridSpatialWeight s τ z₀ lab Θ ν u k x:=
  pastDecay_nonneg _ (fun l=>gridExpectedCost_nonneg s hs hτ z₀ lab Θ ν u hu l x) _

lemma gridReceiverSup_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):
    0 ≤ gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|⟨y,hy,rfl⟩
    · unfold rowCap;positivity
    · exact min_le_left _ _
  · exact Set.mem_insert _ _

lemma spatialReceiverCharge_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):
    0 ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=
  pastDecay_nonneg _ (gridReceiverSup_nonneg s τ z₀ lab Θ ν u N k q) _

/-- The actual geometric derivative/start weight is controlled on each
valid mesh receiver simultaneously by the uniform cap and by each true
neighboring receiver sup, with the correct a.e. differentiability guard. -/
theorem gridSpatialWeight_local (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (N k:ℕ) (hk:k≤N) {B:ℝ} (hd:0<d) (hpad:B+4*s k<s k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (s k) B) (j:Subcell d):
    ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
      gridSpatialWeight s τ z₀ lab Θ ν u k x≤2*rowCap d ∧
        ∀q∈gridNeighborhood 5 p,gridSpatialWeight s τ z₀ lab Θ ν u k x ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=by
  have Hgood:=gridGoodPoint_ae s hs z₀ N
  filter_upwards [ae_restrict_of_ae Hgood,ae_restrict_mem measurableSet_closedBall] with x hdiff hx
  have hxin:∀l≤k,∀i,|x i| < s l*(M:ℝ):=by
    intro l hl i
    have h1:=meshBall_coordinate_near (hs k) hd p j hx i
    have hp':gridCenter (s k) p.1∈coordinateBox d (B+2*s k):=(mem_filter.mp hp).2
    have h2:=abs_sub_le (x i) (gridCenter (s k) p.1 i) 0
    rw [sub_zero,sub_zero] at h2
    have H:|x i|<s k*(M:ℝ):=by linarith only [h1,h2,hp' i,hpad]
    exact H.trans_le (mul_le_mul_of_nonneg_right (halvingScale_mono s hs hhalf hl) (Nat.cast_nonneg _))
  have hcap:∀l≤k,gridExpectedCost s τ z₀ lab Θ ν u l x ≤ rowCap d:=fun l hl=>
    gridExpectedCost_cap s hs hτ z₀ lab Θ ν u hu hum l x (hxin l hl) (hdiff l (hl.trans hk))
  constructor
  · let c:=fun l=>if l≤k then gridExpectedCost s τ z₀ lab Θ ν u l x else 0
    have hc:∀l,c l ≤ rowCap d:=by
      intro l
      unfold c
      split_ifs with h
      · exact hcap l h
      · unfold rowCap;positivity
    have H:=pastDecay_le c (by unfold rowCap;positivity) hc (k+1)
    unfold gridSpatialWeight
    rw [pastDecay_sum_formula] at H ⊢
    refine H.trans' (le_of_eq ?_)
    apply sum_congr rfl
    intro l hl
    have h:l≤k:=by have H:=mem_range.mp hl;omega
    simp [c,h]
  · intro q hq
    unfold gridSpatialWeight spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula]
    apply sum_le_sum
    intro l hl
    have hh:l≤k:=by have H:=mem_range.mp hl;omega
    exact mul_le_mul_of_nonneg_left
      (gridReceiverSup_ge s τ z₀ lab Θ ν u N k q l (validMesh_receiverCube (hs k) hd hq j hx) hdiff (hcap l hh))
      (by positivity)

end
end R17
