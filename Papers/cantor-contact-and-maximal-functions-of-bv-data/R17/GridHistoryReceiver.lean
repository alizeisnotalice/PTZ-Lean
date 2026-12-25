import R17.HistoryVariation
import R17.GridReceiverSup
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridHistoryRows (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (k:ℕ) (i j:I) (x:X d):ℝ:=
  gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k x i j

lemma labelProjection_mass {N:ℕ} (u:Fin (N+1)×I→ℝ):
    (∑n:I,labelProjection u n)=∑a,u a:=by
  unfold labelProjection
  rw [sum_comm,Fintype.sum_prod_type]

/-- Exact literal new-run mass equals expected replacement rate,
including the forced initial row. -/
theorem grid_history_start_eq_rate (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0<a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ} (hk:k≤N) (x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x=∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
      gridMixedRate (s k) τ z₀ lab (Θ k) k x i:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  change runStartRate N P u k x=_
  unfold runStartRate spatialRunMass
  cases k with
  | zero=>
    rw [runMass_start_zero N (fun l a b=>P l a b x) u hP hum hu0]
    simp only [marginals,gridMixedRate,if_pos rfl,if_true,mul_one]
    rw [labelProjection_mass,hum]
  | succ k=>
    rw [runMass_start_succ N (fun l a b=>P l a b x) u hP hu0 (by omega)]
    apply sum_congr rfl
    intro i _
    congr 1
    unfold P gridHistoryRows gridMixedRow gridMixedRate
    simp only [Nat.succ_ne_zero,if_false]
    unfold gridReplacementRow gridReplacementRate
    rw [replacementRow_diagonal hτ lab _ _ _ (hν (k+1)) (paddedHat_sum _ _ _) i]
    ring

lemma grid_history_label_eq_marginal (N:ℕ) (s:ℕ→ℝ) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (k:ℕ)(n:I)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runLabelRate N P u k n x = marginals (fun l a b=>P l a b x) (labelProjection u) (k+1) n:=by
  exact runMass_label N _ u k n

/-- Exact expected row cost includes the real new-run rate and true
weighted derivative norm of transition rows. -/
theorem grid_history_expected_cost_eq (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0<a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤N)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) k x=
      runStartRate N P u k x+s k*(∑n,marginals (fun l a b=>P l a b x) (labelProjection u) k n*
        ∑j,‖fderiv ℝ (P k n j) x‖):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  change _=runStartRate N P u k x+_
  rw [grid_history_start_eq_rate N s hτ z₀ lab Θ ν hν u hu0 hum hk x]
  unfold gridExpectedCost gridMixedCost
  change (∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
    (gridMixedRate (s k) τ z₀ lab (Θ k) k x i+s k*∑j,‖fderiv ℝ (P k i j) x‖))=_
  simp_rw [mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Full dyadic R/T receiver: start charge + physical-scale derivative
charge of genuine joint start/label histories is bounded by one causal
geometrically decayed convolution of the actual expected row costs. -/
theorem grid_history_RT_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a) (hu0:∀a,0<a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤N)(x:X d)
    (hd:∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x+s k*runDerivativeRate N P u k x≤
      pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x) (k+1):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let r:=fun l=>runStartRate N P u l x
  let D:=fun l=>∑n,marginals (fun j a b=>P j a b x) (labelProjection u) l n*∑j,‖fderiv ℝ (P l n j) x‖
  let c:=fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hu':∀n,0≤labelProjection u n:=fun n=>sum_nonneg (fun i _=>hu (i,n))
  have hD(l:ℕ):0≤D l:=sum_nonneg (fun n _=>mul_nonneg
    (marginals_nonneg _ _ hu' hP l n) (sum_nonneg (fun j _=>norm_nonneg _)))
  have hr(l:ℕ):0≤r l:=sum_nonneg (fun n _=>
    (spatialRunMass_bounds N P u hu hum (fun l y=>gridMixedRow_stochastic hτ z₀ lab _ _ _ y) l (timeTag N l) n x).1)
  have H:=runMass_spatial_gradient N P u hu hP hd k
  change runDerivativeRate N P u k x≤∑l∈range (k+1),D l at H
  change r k+s k*runDerivativeRate N P u k x≤pastDecay c (k+1)
  rw [pastDecay_sum_formula]
  have hA:r k≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*r l:=by
    have H:=single_le_sum (f:=fun l=>(1/2:ℝ)^(k-l)*r l) (fun l _=>mul_nonneg (by positivity) (hr l))
      (show k∈range (k+1) from mem_range.mpr (Nat.lt_succ_self k))
    simpa only [Nat.sub_self,pow_zero,one_mul] using H
  have hB:s k*runDerivativeRate N P u k x≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*(s l*D l):=by
    refine (mul_le_mul_of_nonneg_left H (hs k).le).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have hlk:l≤k:=Nat.le_of_lt_succ (mem_range.mp hl)
    rw [←halvingScale_ratio s hs hhalf hlk]
    field_simp [(hs l).ne'] <;> ring
  refine (add_le_add hA hB).trans_eq ?_
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have hlN:l≤N:=(Nat.le_of_lt_succ (mem_range.mp hl)).trans hk
  rw [←mul_add]
  congr 1
  exact (grid_history_expected_cost_eq N s hτ z₀ lab Θ ν hν u hu0 hum hlN x).symm

/-- The actual grid transition rows are differentiable simultaneously
at Lebesgue-a.e. point, by their genuine Lipschitz bounds and Rademacher.
The separate grid-good hat event can be intersected with this event. -/
theorem grid_history_rows_ae_diff (s:ℕ→ℝ)(hs:∀k,0<s k)(τ:ℝ)
    (z₀:LatticeIndex d M)(lab:I→X d)(Θ:ℕ→LatticeIndex d M→X d)(ν:ℕ→LatticeIndex d M→I):
    ∀ᵐ x ∂(volume:Measure (X d)),∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x:=by
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.ae_differentiableAt (μ:=volume)

end
end R17
