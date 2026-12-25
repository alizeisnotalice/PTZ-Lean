import R17.PrefixGlobalReceiver

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal receiver cube of the source, measured in coordinate norm. -/
def receiverCube (s:ℝ) (q:LatticeIndex d M):Set (X d):=
  {x|∀i,|x i-gridCenter s q.1 i|≤24*s}

def gridGoodPoint (s:ℕ→ℝ) (z₀:LatticeIndex d M) (N:ℕ) (x:X d):Prop:=
  ∀l≤N,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x

lemma gridGoodPoint_ae (s:ℕ→ℝ) (hs:∀k,0<s k) (z₀:LatticeIndex d M) (N:ℕ):
    ∀ᵐx∂(volume:Measure (X d)),gridGoodPoint s z₀ N x:=by
  have H:∀ᵐx∂(volume:Measure (X d)),∀l:ℕ,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x:=
    ae_all_iff.mpr (fun l=>paddedHat_differentiable_ae (hs l) z₀)
  filter_upwards [H] with x hx
  exact fun l _ z=>hx l z

def gridExpectedCost (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (j:ℕ) (x:X d):ℝ:=
  ∑i,marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u j i*
    gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i

lemma gridExpectedCost_nonneg (s:ℕ→ℝ) (hs:∀k,0<s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤u i) (j:ℕ) (x:X d):
    0≤gridExpectedCost s τ z₀ lab Θ ν u j x:=by
  unfold gridExpectedCost
  exact sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg _ u hu (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x) j i)
    (gridMixedCost_nonneg (hs j) z₀ lab _ _ j x i))

lemma gridExpectedCost_cap (s:ℕ→ℝ) (hs:∀k,0<s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1) (j:ℕ) (x:X d)
    (hx:∀i,|x i|<s j*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat (s j) z₀ z) x):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤rowCap d:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀l,RowStochastic (P l):=fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have H:∀i,gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i≤rowCap d:=
    gridMixedCost_cap (hs j) hτ z₀ lab _ _ _ hx hd
  change (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤_
  refine (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H i) (marginals_nonneg P u hu hP j i))).trans_eq ?_
  rw [←sum_mul,marginals_mass _ _ hP j,hum,one_mul]

/-- Supremum of actual costs on differentiability-good points in the
literal receiver cube. Capping outside the padded interior is harmless
there, and makes the sup globally finite even at zero-mass boundary cells. -/
def gridReceiverSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):ℝ:=
    sSup (insert 0 ((fun x=>min (rowCap d) (gridExpectedCost s τ z₀ lab Θ ν u j x)) ''
      (receiverCube (s k) q ∩ {x|gridGoodPoint s z₀ N x})))

lemma gridReceiverSup_bound (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {B:ℝ} (hB:0≤B)
    (h:∀x∈receiverCube (s k) q,gridGoodPoint s z₀ N x→ gridExpectedCost s τ z₀ lab Θ ν u j x≤B):
    gridReceiverSup s τ z₀ lab Θ ν u N k q j≤B:=by
  unfold gridReceiverSup
  apply csSup_le (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl|h'
  · exact hB
  · obtain ⟨x,hx,rfl⟩:=h'
    exact (min_le_right _ _).trans (h x hx.1 hx.2)

lemma gridReceiverSup_ge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {x:X d}
    (hx:x∈receiverCube (s k) q) (hd:gridGoodPoint s z₀ N x)
    (hcap:gridExpectedCost s τ z₀ lab Θ ν u j x≤rowCap d):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl|ht
    · unfold rowCap;positivity
    · obtain ⟨x,hx,rfl⟩:=ht
      exact min_le_left _ _
  · apply Set.mem_insert_of_mem
    exact ⟨x,⟨hx,hd⟩,min_eq_right hcap⟩

def spatialReceiverCharge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):ℝ:=
  pastDecay (gridReceiverSup s τ z₀ lab Θ ν u N k q) (k+1)

/-- Every actual positive terminal path pays the source double-weight
spatial receiver sup via the geometric pre-birth budget. Constants are
uniform in number of levels, number of grid cells and birth time. -/
theorem path_spatialReceiverCharge {N m:ℕ} (hm:m≤N)
    (s:ℕ→ℝ) (hs:∀k,0<s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d) (hθ:∀k q,‖θ k q‖=1)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s k*(M:ℝ))
    (hxin:∀k (hk:k≤N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤k,∀i,|x i|<s l*(M:ℝ)):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈Finset.Icc m N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩))≤
      K*(52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
  have hC:0≤C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hc0:∀k,0≤c k:=fun k=>sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg Q u hu hQ k i) (add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _) (spatialDefect_nonneg _ _ _)))
  have hc5:∀k,c k≤5:=by
    intro k
    unfold c
    calc
      _≤∑i,marginals Q u k i*5:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (by linarith [gridMixedRate_le_one (s:=s k) hτ z₀ lab (Θ k) k y i,spatialDefect_le_four (a k) (θ k) (hθ k) (p ⟨min k N,by omega⟩)])
        (marginals_nonneg Q u hu hQ k i)
      _=5:=by rw [←sum_mul,marginals_mass _ _ hQ,hum,one_mul]
  have Hlocal:∀k≤N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩)≤
    K*pastDecay (fun j=>pastDecay c (j+1)) (k+1):=by
    intro k hk
    unfold spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula,mul_sum]
    apply sum_le_sum
    intro j hj
    have hjk:j≤k:=by have H:=mem_range.mp hj;omega
    have he:(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hk
    have Hsup:gridReceiverSup s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩) j≤K*pastDecay c (j+1):=by
      apply gridReceiverSup_bound _ _ _ _ _ _ _ _ _ _ _ (mul_nonneg hK (pastDecay_nonneg c hc0 _))
      intro x hx hd
      rw [he] at hx
      exact pathNeighborhood_cost s hs hhalf hτ z₀ lab a θ ν u hu p hp hk x hx
        (hxin k hk x hx) (fun l hl=>hyin l (hl.trans hk)) (fun l hl=>hd l (hl.trans hk)) hjk
    have H:=mul_le_mul_of_nonneg_left Hsup (show 0≤(1/2:ℝ)^(k-j) by positivity)
    convert H using 1 <;> ring
  change _≤K*_
  refine (sum_le_sum (fun k hk=>Hlocal k (Finset.mem_Icc.mp hk).2)).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  have H:=double_pastDecay_suffix c hc0 (by norm_num:0≤(5:ℝ)) hc5 m (N+1-m)
  have heq:Finset.Icc m N=Finset.Ico m (N+1):=by ext k;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
  rw [←sum_Ico_eq_sum_range (fun k=>pastDecay (fun j=>pastDecay c (j+1)) (k+1)) m (N+1),
      ←sum_Ico_eq_sum_range c m (N+1),←heq] at H
  have HR:=actualTerminalPath_rates hm s hs hhalf hτ z₀ lab a θ ν hν u hu hum p hp hyin
  change (∑k∈Finset.Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+2*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k at HR
  change _≤52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k
  linarith only [H,HR]

end
end R17
