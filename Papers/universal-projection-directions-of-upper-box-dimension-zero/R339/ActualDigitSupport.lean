import R339.ActualDigitCore
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000

lemma digitPrefix_eq_of_prefix {D b:ℕ}(n:ℕ→ℕ)(ω ξ:Paths D)(i:Fin D)(A:ℕ)(hEq:∀a<A,ω a i=ξ a i):
    digitPrefix b n ω i A=digitPrefix b n ξ i A:=by
  unfold digitPrefix digitTerm
  apply Finset.sum_congr rfl
  intro a ha
  rw [hEq a (Finset.mem_range.mp ha)]
lemma digitPrefix_succ {D b:ℕ}(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):
    digitPrefix b n ω i (A+1)=digitPrefix b n ω i A+digitTerm b n ω i A:=Finset.sum_range_succ _ _

lemma digitPoint_injective {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    Function.Injective (digitPoint (D:=D) b n):=by
  intro ω ξ hEq
  funext a i
  by_contra h
  have he:∃a:ℕ,ω a i≠ξ a i:=⟨a,h⟩
  let A:=Nat.find he
  have hA:ω A i≠ξ A i:=Nat.find_spec he
  have hPre:∀j<A,ω j i=ξ j i:=fun j hj=>by
    by_contra hh
    exact not_lt_of_ge (Nat.find_min' he hh) hj
  have hPrefix:=digitPrefix_eq_of_prefix n ω ξ i A hPre (b:=b)
  have h1:=digitPoint_split hb n hn ω i (A+1)
  have h2:=digitPoint_split hb n hn ξ i (A+1)
  rw [digitPrefix_succ] at h1 h2
  have ht1:=digitTail_pos hb n hn ω i (A+1)
  have ht2:=digitTail_pos hb n hn ξ i (A+1)
  have hd1:=digitTail_lt_depth hb n hn ω i (hn (Nat.lt_succ_self A))
  have hd2:=digitTail_lt_depth hb n hn ξ i (hn (Nat.lt_succ_self A))
  have hP:digitPoint b n ω i=digitPoint b n ξ i:=congrFun hEq i
  have hq:=pow_pos (baseInv_pos hb) (n A)
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  cases hω:ω A i <;> cases hξ:ξ A i
  · exact hA (hω.trans hξ.symm)
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤(b:ℝ)-3 by linarith) hq.le]
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    nlinarith [mul_le_mul_of_nonneg_right (show 1≤(b:ℝ)-3 by linarith) hq.le]
  · exact hA (hω.trans hξ.symm)

lemma digitLaw_singleton_zero {D b:ℕ}(hD:0<D)(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)
    (x:Param D):digitLaw b n {x}=0:=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable (measurableSet_singleton _)]
  by_cases h:x∈digitSupport (D:=D) b n
  · obtain ⟨ω,rfl⟩:=h
    have he:(digitPoint b n)⁻¹' {digitPoint b n ω}={ω}:=by
      ext ξ
      simp only [Set.mem_preimage,mem_singleton_iff]
      exact (digitPoint_injective hb n hn).eq_iff
    rw [he]
    have hBound:∀a:ℕ,pathMeasure D {ω}≤(((2:ℝ≥0∞)^D)⁻¹)^a:=fun a=>
      (measure_mono (show {ω}⊆prefixCylinder a ω from fun ξ hξ=>by
        rw [mem_singleton_iff] at hξ;subst ξ;exact fun _ _=>rfl)).trans_eq (prefixCylinder_mass a ω)
    have hlt:((2:ℝ≥0∞)^D)⁻¹<1:=by
      apply ENNReal.inv_lt_one.mpr
      exact one_lt_pow₀ (by norm_num) hD.ne'
    have ht:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall hBound)) (zero_le _)
  · have he:(digitPoint b n)⁻¹' {x}=∅:=by
      ext ω
      simp only [Set.mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      intro hω
      exact h ⟨ω,hω⟩
    rw [he,measure_empty]

lemma digitPoint_dist_prefix {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {A N:ℕ}(hN:N<n A)(hEq:ξ∈prefixCylinder A ω):
    dist (digitPoint b n ξ) (digitPoint b n ω)≤(baseInv b)^N:=by
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _) ).mpr
  intro i
  rw [Real.dist_eq,digitPoint_split hb n hn ξ i A,digitPoint_split hb n hn ω i A,
    digitPrefix_eq_of_prefix n ξ ω i A (fun j hj=>congrFun (hEq j hj) i) (b:=b),add_sub_add_left_eq_sub]
  have h1:=digitTail_pos hb n hn ξ i A
  have h2:=digitTail_pos hb n hn ω i A
  have h3:=digitTail_lt_depth hb n hn ξ i hN
  have h4:=digitTail_lt_depth hb n hn ω i hN
  exact (abs_le.mpr ⟨by linarith,by linarith⟩)

def lawSupport {D:ℕ}(μ:Measure (Param D)):Set (Param D):={x|∀r:ℝ,0<r→0<μ (ball x r)}
lemma actual_lawSupport_eq {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    lawSupport (digitLaw (D:=D) b n)=digitSupport b n:=by
  ext x
  constructor
  · intro hx
    by_contra h
    have hClosed: IsClosed (digitSupport (D:=D) b n):=(digitSupport_compact hb n hn).isClosed
    obtain ⟨r,hr,hrx⟩:=Metric.isOpen_iff.mp hClosed.isOpen_compl x h
    haveI:=digitLaw_probability (D:=D) hb n hn
    have hFull:=digitSupport_full (D:=D) hb n hn
    have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
      rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,hFull,tsub_self]
    exact (not_lt_of_ge (measure_mono_null hrx hNull).le) (hx r hr)
  · rintro ⟨ω,rfl⟩ r hr
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)
    obtain ⟨N,hN⟩:=(ht.eventually (Iio_mem_nhds hr)).exists
    let A:=N+1
    have hAN:N<n A:=lt_of_lt_of_le (Nat.lt_succ_self N) (hn.id_le A)
    have hSub:prefixCylinder A ω⊆(digitPoint b n)⁻¹' ball (digitPoint b n ω) r:=fun ξ hξ=>
      (digitPoint_dist_prefix hb n hn ω ξ hAN hξ).trans_lt hN
    have H:0<pathMeasure D (prefixCylinder A ω):=by
      rw [prefixCylinder_mass]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
    rw [digitLaw,Measure.map_apply (digitPoint_continuous hb n hn).measurable measurableSet_ball]
    exact H.trans_le (measure_mono hSub)

lemma digitPoint_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0)(ω:Paths D)(i:Fin D):
    0<digitPoint b n ω i∧digitPoint b n ω i<1:=by
  rw [digitPoint_split hb n hn ω i 0]
  have H:digitPrefix b n ω i 0=0:=by simp [digitPrefix]
  rw [H,zero_add]
  exact ⟨digitTail_pos hb n hn ω i 0,by simpa using digitTail_lt_depth hb n hn ω i hn0⟩
end
end R339.Actual
