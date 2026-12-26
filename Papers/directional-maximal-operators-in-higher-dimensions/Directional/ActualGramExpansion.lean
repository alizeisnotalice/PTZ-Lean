import Directional.ActualPivotGeometry
namespace Directional
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V]

/-- The exact lower-triangular expansion of each Gram–Schmidt residual
in the original basis, diagonal coefficient 1. -/
def gramExpansion (f:Fin d→V)(i j:Fin d):ℝ:=
  (if i=j then 1 else 0)-∑ k:Finset.Iio i,gramCoeff f k.val i*gramExpansion f k.val j
termination_by i
decreasing_by exact (Finset.mem_Iio.mp k.property : k.val < i)
lemma gramExpansion_eq (f:Fin d→V)(i j:Fin d):
    gramExpansion f i j=(if i=j then 1 else 0)-∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j:=by
  rw [←Finset.sum_attach,Finset.attach_eq_univ,gramExpansion]

lemma gramExpansion_upper_zero (f:Fin d→V)(i j:Fin d)(hij:i < j):
    gramExpansion f i j=0:=by
  revert hij
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih hij
  rw [gramExpansion_eq,if_neg hij.ne]
  have H:∑k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    have hki:=Finset.mem_Iio.mp hk
    rw [ih k hki (hki.trans hij),mul_zero]
  rw [H,sub_zero]
lemma gramExpansion_diag (f:Fin d→V)(i:Fin d):gramExpansion f i i=1:=by
  rw [gramExpansion_eq,if_pos rfl]
  have h:∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k i=0:=by
    apply Finset.sum_eq_zero
    intro k hk
    rw [gramExpansion_upper_zero f k i (Finset.mem_Iio.mp hk),mul_zero]
  rw [h,sub_zero]

theorem gramExpansion_actual (f:Fin d→V)(i:Fin d):
    gramSchmidt ℝ f i=∑ j:Fin d,gramExpansion f i j•f j:=by
  classical
  apply (wellFounded_lt (α:=Fin d)).induction i
  intro i ih
  have H:gramSchmidt ℝ f i=f i-∑k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k:=by
    have HH:=gramSchmidt_def'' ℝ f i
    change f i=gramSchmidt ℝ f i+∑ k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k at HH
    exact eq_sub_of_add_eq HH.symm
  rw [H]
  have he:∑ k∈Finset.Iio i,gramCoeff f k i•gramSchmidt ℝ f k=
      ∑ j:Fin d,(∑ k∈Finset.Iio i,gramCoeff f k i*gramExpansion f k j)•f j:=by
    calc
      _=∑ k∈Finset.Iio i,gramCoeff f k i•(∑j:Fin d,gramExpansion f k j•f j):=by
        apply Finset.sum_congr rfl
        intro k hk;rw [ih k (Finset.mem_Iio.mp hk)]
      _=∑ k∈Finset.Iio i,∑ j:Fin d,(gramCoeff f k i*gramExpansion f k j)•f j:=by
        simp_rw [Finset.smul_sum,smul_smul]
      _=∑ j:Fin d,∑ k∈Finset.Iio i,(gramCoeff f k i*gramExpansion f k j)•f j:=Finset.sum_comm
      _=_:=by simp_rw [Finset.sum_smul]
  rw [he]
  have hsum:(∑ j:Fin d,(if i=j then (1:ℝ) else 0)•f j)=f i:=by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji;simp [Ne.symm hji]
    · simp
  rw [←hsum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←sub_smul,←gramExpansion_eq]
theorem gramExpansion_eval (f:Fin d→V)(i:Fin d)(u:V):
    ⟪gramSchmidt ℝ f i,u⟫_ℝ=∑ j:Fin d,gramExpansion f i j*⟪f j,u⟫_ℝ:=by
  rw [gramExpansion_actual,sum_inner]
  simp_rw [real_inner_smul_left]

/-- A cancellation of the residual below half its own original
coordinate forces two comparable nonzero summands in its exact
triangular expansion. -/
theorem gramCancellation_pair (hd:0 < d)(f:Fin d→V)(u:V)(j:Fin d)
    (hu:∀i,⟪f i,u⟫_ℝ≠0)
    (hBad:|⟪gramSchmidt ℝ f j,u⟫_ℝ| < |⟪f j,u⟫_ℝ| / 2):
    ∃ i l:Fin d,i≠l ∧ gramExpansion f j i≠0 ∧ gramExpansion f j l≠0 ∧
      |gramExpansion f j i| / (2*(d:ℝ) * |gramExpansion f j l|)≤
        |⟪f l,u⟫_ℝ/⟪f i,u⟫_ℝ| ∧
      |⟪f l,u⟫_ℝ/⟪f i,u⟫_ℝ|≤ |gramExpansion f j i| / |gramExpansion f j l|:=by
  classical
  let a:Fin d→ℝ:=gramExpansion f j
  let A:Fin d→ℝ:=fun i=>a i*⟪f i,u⟫_ℝ
  let M:ℝ:=2*(d:ℝ)
  have hM:0 < M:=by positivity
  let m:ℝ:=Finset.univ.sup' (show (Finset.univ:Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (fun i=>|A i|)
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_sup' (show (Finset.univ:Finset (Fin d)).Nonempty from ⟨⟨0,hd⟩,Finset.mem_univ _⟩) (fun i=>|A i|)
  have hI:m=|A i|:=hi
  have hMax:∀ k,|A k|≤m:=fun k=>Finset.le_sup' (fun i=>|A i|) (Finset.mem_univ k)
  have hAj:|A j|=|⟪f j,u⟫_ℝ|:=by dsimp [A,a];rw [gramExpansion_diag,one_mul]
  have hm:0 < m:=by
    have H:=hMax j
    rw [hAj] at H
    exact (abs_pos.mpr (hu j)).trans_le H
  have hi0:a i≠0:=by intro h;rw [hI,show A i=0 by simp [A,h],abs_zero] at hm;exact lt_irrefl _ hm
  by_cases hex:∃ l:Fin d,l≠i∧m/M≤ |A l|
  · obtain ⟨l,hli,hl⟩:=hex
    have hl0:a l≠0:=by
      intro he;rw [show A l=0 by simp [A,he],abs_zero] at hl
      exact (not_le_of_gt (div_pos hm hM)) hl
    refine ⟨i,l,hli.symm,hi0,hl0,?_ ,?_⟩
    · rw [abs_div,div_le_div_iff₀ (by positivity) (abs_pos.mpr (hu i))]
      have H:=hl
      rw [div_le_iff₀ hM,hI] at H
      change _≤ |A l| * M at H
      simp only [A,abs_mul] at H
      dsimp [M] at H
      nlinarith
    · rw [abs_div,div_le_div_iff₀ (abs_pos.mpr (hu i)) (abs_pos.mpr hl0)]
      have H:=hMax l
      rw [hI] at H
      simpa [A,abs_mul,mul_comm] using H
  · push_neg at hex
    let R:=∑ l∈Finset.univ.erase i,A l
    have hR:|R|≤m/2:=by
      calc
        _≤∑ l∈Finset.univ.erase i,|A l|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ l∈Finset.univ.erase i,m/M:=Finset.sum_le_sum (fun l hl=>(hex l (Finset.mem_erase.mp hl).1).le)
        _=((d-1:ℕ):ℝ)*(m/M):=by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        _ ≤ m/2:=by
          have hD:((d-1:ℕ):ℝ) ≤ d:=by exact_mod_cast Nat.sub_le d 1
          have H:=mul_le_mul_of_nonneg_right hD (div_nonneg hm.le hM.le)
          exact H.trans_eq (by dsimp [M];field_simp [show (d:ℝ)≠0 by positivity] <;> ring)
    have hSum:⟪gramSchmidt ℝ f j,u⟫_ℝ=A i+R:=by
      rw [gramExpansion_eval]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have H:=abs_sub (A i+R) R
    rw [add_sub_cancel_right,←hI,←hSum] at H
    have H0:=hMax j
    rw [hAj] at H0
    linarith
end
end Directional
