import R17.GridRefinement
import R17.CancellationExpansion

namespace R17
open Finset Set Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ}

def gridBox (d M:ℕ):Finset (Fin d→ℤ):=
  Fintype.piFinset (fun _=>Finset.Icc (-(M:ℤ)) (M:ℤ))

lemma gridBox_mem {M:ℕ} {p:Fin d→ℤ}:
    p∈gridBox d M↔∀i,-(M:ℤ)≤p i∧p i≤(M:ℤ) := by
  unfold gridBox
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

/-- Finite padded grid contains every nonzero tensor hat at each point
within its closed coordinate cube. This includes points on the box
boundary; only nonzero hats, not merely all neighboring indices, matter. -/
theorem omitted_grid_hat_zero {s:ℝ} (hs:0<s) {M:ℕ} {x:X d}
    (hx:∀i,|x i|≤s*(M:ℝ)) {q:Fin d→ℤ} (hq:q∉gridBox d M):
    tensorHat s q x=0:=by
  by_contra hh
  apply hq
  rw [gridBox_mem]
  intro i
  have H:=abs_lt.mp (tensorHat_support_coordinate hs hh i)
  have Hx:=abs_le.mp (hx i)
  have ht : (-(M:ℝ)-1)<(q i:ℝ)∧(q i:ℝ)<(M:ℝ)+1:=by
    constructor
    · apply (mul_lt_mul_left hs).mp
      nlinarith only [H.2,Hx.1]
    · apply (mul_lt_mul_left hs).mp
      nlinarith only [H.1,Hx.2]
  have ht1 : -(M:ℤ)-1<q i:=by exact_mod_cast ht.1
  have ht2 : q i<(M:ℤ)+1:=by exact_mod_cast ht.2
  omega

lemma gridCenter_bounded {s t:ℝ} (hs:0<s) (ht:0≤t) (h: t≤s)
    {M:ℕ} {p:Fin d→ℤ} (hp:p∈gridBox d M) :
    ∀i,|gridCenter t p i|≤s*(M:ℝ):=by
  intro i
  have H: |(p i:ℝ)|≤(M:ℝ):=abs_le.mpr
    ⟨by exact_mod_cast ((gridBox_mem.mp hp) i).1,by exact_mod_cast ((gridBox_mem.mp hp) i).2⟩
  unfold gridCenter
  rw [abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left H ht).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma gridBox_partition_interior {s:ℝ} (hs:0<s) {M:ℕ} {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)):
    (∑p∈gridBox d M,tensorHat s p x)=1:=by
  unfold gridBox
  apply tensorHat_partition_finite
  · intro i
    rw [Finset.mem_Icc]
    have H: |x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]; simpa only [mul_comm] using hx i
    have hh:=abs_lt.mp H
    constructor
    · rw [Int.le_floor]
      exact_mod_cast hh.1.le
    · apply le_of_lt
      rw [Int.floor_lt]
      exact_mod_cast hh.2
  · intro i
    rw [Finset.mem_Icc]
    have H: |x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs]; simpa only [mul_comm] using hx i
    have hh:=abs_lt.mp H
    have hf:-(M:ℤ)≤⌊x i/s⌋:=by rw [Int.le_floor];exact_mod_cast hh.1.le
    have hf':⌊x i/s⌋<(M:ℤ):=by rw [Int.floor_lt];exact_mod_cast hh.2
    omega

lemma interpolationBox_column {s:ℝ} (hs:0<s) {M:ℕ} (hM:0<M)
    (q:↥(gridBox d M)):
    (∑ p:↥(gridBox d M),interpolationCoeff s p.1 q.1)=1:=by
  change (∑p∈(gridBox d M).attach,interpolationCoeff s p.1 q.1)=1
  rw [sum_attach (gridBox d M) (fun p=>interpolationCoeff s p q.1)]
  unfold interpolationCoeff
  have H:∀i,|gridCenter (s/2) q.1 i|<s*(M:ℝ):=by
    intro i
    have Hn:=gridCenter_bounded (by positivity:0<s/2) (by positivity:0≤s/2) le_rfl q.2 i
    refine Hn.trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith) (show (0:ℝ)<(M:ℝ) by exact_mod_cast hM)
  exact gridBox_partition_interior hs H

lemma tensorHat_grid_exact {s:ℝ} (hs:s≠0) (p q:Fin d→ℤ):
    tensorHat s p (gridCenter s q)=if q=p then 1 else 0 := by
  unfold tensorHat
  have he : ∀i,gridCenter s q i/s-(p i:ℝ)=((q i-p i:ℤ):ℝ):=by
    intro i
    unfold gridCenter
    rw [mul_div_cancel_left₀ _ hs,Int.cast_sub]
  simp_rw [he]
  by_cases h:p=q
  · subst q
    simp [hat]
  · rw [if_neg (Ne.symm h)]
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    have habs:(1:ℝ)≤ |((q i-p i:ℤ):ℝ)|:=by
      have H:(1:ℤ)≤ |q i-p i|:=by
        by_cases hle:p i≤q i
        · rw [abs_of_nonneg (by omega)]
          omega
        · rw [abs_of_nonpos (by omega)]
          omega
      exact_mod_cast H
    apply prod_eq_zero (mem_univ i)
    exact hat_eq_zero_of_one_le_abs habs

def physicalScale (s₀:ℝ) (k:ℕ):ℝ:=s₀*(2:ℝ)^k

lemma physicalScale_pos {s₀:ℝ} (hs:0<s₀) (k:ℕ):0<physicalScale s₀ k:=by unfold physicalScale;positivity
lemma physicalScale_succ (s₀:ℝ) (k:ℕ):physicalScale s₀ (k+1)/2=physicalScale s₀ k:=by
  unfold physicalScale
  rw [pow_succ]
  ring
lemma physicalScale_mono {s₀:ℝ} (hs:0<s₀) {k l:ℕ} (h:l≤k):
    physicalScale s₀ l≤ physicalScale s₀ k:=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hs.le

def actualGridWeight (s₀:ℝ) (M:ℕ) (k:ℕ) (p q:↥(gridBox d M)):ℝ :=
    interpolationCoeff (physicalScale s₀ (k+1)) p.1 q.1

lemma actualGridWeight_columns {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M) (k:ℕ) (q:↥(gridBox d M)):
    (∑p,actualGridWeight s₀ M k p q)=1:=
  interpolationBox_column (physicalScale_pos hs _) hM q

/-- Matrix compositions of the actual finite adjacent-level weights are
exactly the parent hats evaluated at descendant centers. Every omitted
fine-grid term is zero by the proved closed-box support property. -/
theorem actualGrid_composedCoeff {s₀:ℝ} (hs:0<s₀) (M:ℕ):
    ∀k l,l≤k→ ∀p q:↥(gridBox d M),
      composedCoeff (actualGridWeight s₀ M) k l p q=
        tensorHat (physicalScale s₀ k) p.1 (gridCenter (physicalScale s₀ l) q.1):=by
  intro k
  induction k with
  | zero =>
    intro l hl p q
    have h:l=0:=by omega
    subst l
    rw [composedCoeff_same,tensorHat_grid_exact (physicalScale_pos hs _).ne']
    simp [pointMass,Subtype.ext_iff]
  | succ k ih =>
    intro l hl p q
    by_cases h:l=k+1
    · subst l
      rw [composedCoeff_same,tensorHat_grid_exact (physicalScale_pos hs _).ne']
      simp [pointMass,Subtype.ext_iff]
    have hle:l≤k:=by omega
    rw [composedCoeff_succ hle]
    simp_rw [ih l hle,actualGridWeight]
    change (∑t∈(gridBox d M).attach,interpolationCoeff (physicalScale s₀ (k+1)) p.1 t.1*
      tensorHat (physicalScale s₀ k) t.1 (gridCenter (physicalScale s₀ l) q.1))=_
    rw [sum_attach (gridBox d M) (fun t=>interpolationCoeff (physicalScale s₀ (k+1)) p.1 t*
      tensorHat (physicalScale s₀ k) t (gridCenter (physicalScale s₀ l) q.1))]
    have H:=actual_finite_refinement (physicalScale_pos hs (k+1)) p.1 (gridBox d M)
      (gridCenter (physicalScale s₀ l) q.1) (fun v hv=>omitted_grid_hat_zero (div_pos (physicalScale_pos hs (k+1)) (by norm_num))
        (gridCenter_bounded (div_pos (physicalScale_pos hs (k+1)) (by norm_num)) (physicalScale_pos hs l).le
          (by rw [physicalScale_succ]; exact physicalScale_mono hs hle) q.2) hv)
    rw [physicalScale_succ] at H
    exact H.symm

end
end R17
