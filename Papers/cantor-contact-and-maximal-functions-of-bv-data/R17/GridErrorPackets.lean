import R17.ActualGradientGrid
import R17.DropBudget
import R17.TotalErrorCharge

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma tensorHat_radius_bound {s:ℝ} (hs:0<s) {p:Fin d→ℤ} {y:X d}
    (hy:y∈Function.support (tensorHat s p)):
    dist y (gridCenter s p)≤(d:ℝ)*s := by
  rw [dist_eq_norm]
  let v:=y-gridCenter s p
  change ‖v‖≤_
  have he:(∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v := by
    ext j
    change EuclideanSpace.proj j (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑ i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,EuclideanSpace.single_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · simp
  rw [←he]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,EuclideanSpace.norm_single,Real.norm_eq_abs,abs_one,mul_one]
  have H:∀i,|v i|≤s:=fun i=>(tensorHat_support_coordinate hs hy i).le
  refine (sum_le_sum (fun i _=>H i)).trans_eq ?_
  simp [nsmul_eq_mul]

abbrev GridPacketIndex (d M k:ℕ):=LatticeIndex d M⊕(LatticeIndex d M×Fin (k+1)×LatticeIndex d M)

/-- True finite local split into positive remainders and all remaining
error packets. Ordinary bad remainders have scale one, while the
finer packets inherit the original zero-mass cancellation and their
actual support radius. -/
def localPositiveDensity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (y:X d):ℝ :=
  ∑q∈S.filter (fun q=>good q), (cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y

def localErrorPacket {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k) (y:X d):ℝ :=
  match i with
  | Sum.inl q=> if q∈S ∧ good q=false then (cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities hf hI hs M) k q).val y else 0
  | Sum.inr t=> if t.1∈S then
      composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
      (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M)
        t.2.1.val t.2.2).val y else 0

lemma localPositive_integrable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool):
    Integrable (localPositiveDensity hf hI hs M k S good) volume :=
  integrable_finset_sum _ (fun q _=>(cancellationResidual volume _ _ k q).integrable_val)

lemma localPositive_nonneg {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool)
    (hg:∀q∈S,good q=true→ ∀y,0≤(cancellationResidual volume (actualGridWeight s₀ M)
      (gridFineDensities hf hI hs M) k q).val y):
    ∀y,0≤localPositiveDensity hf hI hs M k S good y:=by
  intro y
  apply sum_nonneg
  intro q hq
  exact hg q (mem_filter.mp hq).1 (mem_filter.mp hq).2 y

lemma localError_integrable {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k):
    Integrable (localErrorPacket hf hI hs M k S good i) volume:=by
  cases i with
  | inl q =>
    by_cases h:q∈S ∧ good q=false
    · change Integrable (fun y=>if q∈S ∧ good q=false then
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0) volume
      simp_rw [if_pos h]
      exact (cancellationResidual volume _ _ k q).integrable_val
    · change Integrable (fun y=>if q∈S ∧ good q=false then
        (cancellationResidual volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) k q).val y else 0) volume
      simp_rw [if_neg h]
      exact integrable_zero _ _ _
  | inr t =>
    by_cases h:t.1∈S
    · change Integrable (fun y=>if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0) volume
      simp_rw [if_pos h]
      exact (cancellationError volume _ _ t.2.1.val t.2.2).integrable_val.const_mul _
    · change Integrable (fun y=>if t.1∈S then composedCoeff (actualGridWeight s₀ M) k t.2.1.val t.1 t.2.2*
        (cancellationError volume (actualGridWeight s₀ M) (gridFineDensities hf hI hs M) t.2.1.val t.2.2).val y else 0) volume
      simp_rw [if_neg h]
      exact integrable_zero _ _ _

/-- The exact source local scalar decomposition when the chosen local
hat partition sums to one. The finite index is literally a disjoint
sum of bad residual cells and finer descendant cells. -/
theorem localGrid_packet_identity {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0<s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (hbox:∀y,f y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
    (y:X d) (hpart:∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1):
    f y=localPositiveDensity hf hI hs M k S good y+
      ∑i:GridPacketIndex d M k,localErrorPacket hf hI hs M k S good i y:=by
  let ρ:=fun q:LatticeIndex d M=>(cancellationResidual volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) k q).val y
  let β:=fun (l:ℕ) (q:LatticeIndex d M)=>(cancellationError volume (actualGridWeight s₀ M)
    (gridFineDensities hf hI hs M) l q).val y
  let C:=composedCoeff (@actualGridWeight d s₀ M)
  have H:∀q:LatticeIndex d M,tensorHat (physicalScale s₀ k) q.1 y*f y=
      ρ q+∑l∈range (k+1),∑z,C k l q z*β l z:=by
    intro q
    rw [←gridScalar_raw_identity hf hI hs M hbox k q y]
    exact full_cancellation_expansion volume _ _ k q y
  have Hsum: (∑q∈S,tensorHat (physicalScale s₀ k) q.1 y*f y)=
      (∑q∈S,ρ q)+∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z:=by
    simp_rw [H]
    rw [sum_add_distrib]
  rw [←sum_mul,hpart,one_mul] at Hsum
  rw [Hsum,Fintype.sum_sum_type]
  unfold localPositiveDensity localErrorPacket
  change (∑q∈S,ρ q)+∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z =
    (∑q∈S.filter (fun q=>good q),ρ q)+
      ((∑q,if q∈S ∧ good q=false then ρ q else 0)+
       ∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0)
  have Hρ:(∑q∈S,ρ q)=(∑q∈S.filter (fun q=>good q),ρ q)+
      ∑q,if q∈S ∧ good q=false then ρ q else 0:=by
    rw [sum_filter_add_sum_filter_not (s:=S) (p:=fun q=>good q) (f:=ρ) |>.symm]
    congr 1
    rw [sum_filter]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    cases h:good q <;> simp [h,hq]
  have Hβ:(∑q∈S,∑l∈range (k+1),∑z,C k l q z*β l z)=
      ∑t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M,if t.1∈S then C k t.2.1.val t.1 t.2.2*β t.2.1.val t.2.2 else 0:=by
    rw [Fintype.sum_prod_type]
    rw [←sum_subset (subset_univ S) (fun q hq hnot=>by simp [hnot])]
    apply sum_congr rfl
    intro q hq
    rw [Fintype.sum_prod_type]
    simp only [if_pos hq]
    exact (Fin.sum_univ_eq_sum_range (fun l:ℕ=>∑z,C k l q z*β l z) (n:=k+1)).symm
  rw [Hρ,Hβ]
  ring

end
end R17
